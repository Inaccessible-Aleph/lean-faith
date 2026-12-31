"""Pure policy evaluation and single-exit Decision computation for AuditReportV2.

This module performs no I/O and depends only on :mod:`lean_faith.ir` and
:mod:`lean_faith.audit_result`. All completeness, alignment, threshold, and exit-code
arithmetic is shared with :mod:`lean_faith.audit_result` to prevent divergence.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import Literal

from lean_faith.audit_result import (
    AuditFacts,
    AuditReportV2,
    CheckLayer,
    ContractValidationError,
    ContractValidationIssue,
    Decision,
    Disposition,
    DispositionAction,
    EmptyReason,
    Evidence,
    ExternalDetail,
    FindingV2,
    ModelDetail,
    ObservationDetail,
    OnIncompletePolicy,
    Policy,
    ProofDetail,
    ProvenanceScope,
    Suppression,
    TargetRef,
    assert_valid_audit_facts,
    assert_valid_audit_report_v2,
    recompute_decision_from_dispositions,
)
from lean_faith.ir import NON_SUPPRESSIBLE_RULES, Severity

POLICY_VERSION = "1.0"
STATIC_ONLY_LABEL = "STATIC_ONLY"

_IGNORED_IN_STRICT_SOURCES = frozenset(
    {"repo", "inline", "config", "file", "lean-faith.toml"}
)


def parse_fail_on(value: str | Severity | None) -> Severity | Literal["none"]:
    """Parse a CLI or API ``fail_on`` threshold into ``Severity`` or ``"none"``."""
    if value is None:
        return "none"
    if isinstance(value, Severity):
        return value
    low = value.strip().lower()
    if low in ("none", "off", "never", ""):
        return "none"
    return Severity(low)


def resolve_effective_policy(
    command: str = "audit",
    fail_on: str | Severity | None = None,
    fail_on_incomplete: bool | None = None,
    *,
    strict: bool = False,
    allow_empty: bool = False,
    suppressions: Sequence[Suppression] = (),
    version: str = POLICY_VERSION,
) -> Policy:
    """Resolve CLI/command defaults into an explicit :class:`Policy`.

    Defaults match the v2 contract:
    - ``audit`` defaults to ``fail_on="none"`` (incomplete exits 0 under ``auto``).
    - ``diff`` defaults to ``fail_on=Severity.CRITICAL`` (incomplete exits 3 under ``auto``).
    - ``fail_on_incomplete=None`` maps to ``auto``, ``True`` to ``fail``, ``False`` to ``allow``.
    """
    cmd = command.strip().lower()
    if fail_on is None:
        resolved_fail_on: Severity | Literal["none"] = (
            Severity.CRITICAL if cmd == "diff" else "none"
        )
    else:
        resolved_fail_on = parse_fail_on(fail_on)

    if fail_on_incomplete is None:
        on_inc = OnIncompletePolicy.AUTO
    elif fail_on_incomplete:
        on_inc = OnIncompletePolicy.FAIL
    else:
        on_inc = OnIncompletePolicy.ALLOW

    return Policy(
        fail_on=resolved_fail_on,
        on_incomplete=on_inc,
        strict=strict,
        allow_empty=allow_empty,
        suppressions=list(suppressions),
        version=version,
    )


def scope_display_label(facts: AuditFacts) -> str | None:
    """Return ``STATIC_ONLY`` when audit provenance scope is purely static."""
    if facts.provenance.scope == ProvenanceScope.STATIC_ONLY:
        return STATIC_ONLY_LABEL
    return None


def _norm_ws(text: str) -> str:
    return " ".join(text.split())


def _evidence_semantic_key(ev: Evidence) -> tuple[object, ...]:
    stmt = _norm_ws(ev.claim.statement)
    base: tuple[object, ...] = (
        ev.claim.kind.value,
        ev.claim.direction.value,
        ev.claim.goal_digest,
        stmt,
    )
    detail = ev.detail
    if isinstance(detail, ObservationDetail):
        return (*base, "obs", detail.predicate)
    if isinstance(detail, ExternalDetail):
        return (*base, "ext", detail.tool)
    if isinstance(detail, ModelDetail):
        return (*base, "model", detail.stage.value, detail.verdict.value if detail.verdict else None)
    if isinstance(detail, ProofDetail):
        return (*base, "proof", detail.obligation, detail.failure_code)
    return (*base, "other")


def dedup_key(
    finding: FindingV2,
    evidence_by_id: Mapping[str, Evidence] | None = None,
) -> tuple[tuple[str, ...], str, str, str, tuple[str, int, int] | None, tuple[tuple[object, ...], ...]]:
    """Compute canonical deduplication key preserving distinct locations and evidence semantics.

    Deduplicates on ``(targets, check_id, rule_id, claim_kind, location, evidence_semantics)``
    without relying on temporary IDs or arbitrary line numbers. Findings with distinct
    evidence claims, external failure reasons, targets, checks, or locations are never merged.
    """
    loc_key = (
        (finding.location.path, finding.location.line, finding.location.column)
        if finding.location is not None
        else None
    )
    if evidence_by_id is not None:
        ev_sigs = tuple(
            sorted(
                _evidence_semantic_key(ev)
                for eid in finding.evidence_ids
                if (ev := evidence_by_id.get(eid)) is not None
            )
        )
    else:
        ev_sigs = ()
    return (
        tuple(sorted(finding.target_ids)),
        finding.check_id,
        finding.rule_id.upper(),
        finding.claim_kind.value,
        loc_key,
        ev_sigs,
    )


def _is_repo_or_inline_source(source: str) -> bool:
    low = source.strip().lower()
    return low in _IGNORED_IN_STRICT_SOURCES or low.startswith(("repo:", "inline:", "config:", "file:"))


def _is_inline_source(source: str) -> bool:
    low = source.strip().lower()
    return low == "inline" or low.startswith("inline:")


def _target_matches_suppression(
    sup_target_id: str,
    finding: FindingV2,
    targets_by_id: dict[str, TargetRef],
) -> bool:
    if sup_target_id == "*" or sup_target_id in finding.target_ids:
        return True
    if "::" in sup_target_id:
        sup_path, sup_decl = sup_target_id.split("::", 1)
        for tid in finding.target_ids:
            target = targets_by_id.get(tid)
            if target is not None and target.path == sup_path and target.full_name == sup_decl:
                return True
        return False
    for tid in finding.target_ids:
        target = targets_by_id.get(tid)
        if target is None:
            continue
        if target.full_name is not None and target.full_name == sup_target_id:
            return True
        if target.path is not None and target.path == sup_target_id:
            return True
    return False


def _matching_suppressions(
    finding: FindingV2,
    targets_by_id: dict[str, TargetRef],
    suppressions: Sequence[Suppression],
) -> list[Suppression]:
    rid = finding.rule_id.upper()
    hits: list[Suppression] = []
    for sup in suppressions:
        if _is_inline_source(sup.source) and finding.layer == CheckLayer.EXTERNAL:
            continue
        if sup.rule_id != "*" and sup.rule_id.upper() != rid:
            continue
        if not _target_matches_suppression(sup.target_id, finding, targets_by_id):
            continue
        if sup.location is not None and finding.location != sup.location:
            continue
        hits.append(sup)
    return hits


def _evaluate_canonical_disposition(
    finding: FindingV2,
    targets_by_id: dict[str, TargetRef],
    policy: Policy,
) -> Disposition:
    rid = finding.rule_id.upper()
    matches = _matching_suppressions(finding, targets_by_id, policy.suppressions)
    if not matches:
        return Disposition(
            finding_id=finding.finding_id,
            action=DispositionAction.KEEP,
            reason=None,
            canonical_id=None,
            effective_severity=finding.severity,
        )

    if rid in NON_SUPPRESSIBLE_RULES:
        sup = matches[0]
        return Disposition(
            finding_id=finding.finding_id,
            action=DispositionAction.DENY_SUPPRESSION,
            reason=f"rule {rid} is non-suppressible (attempted by {sup.source}: {sup.reason})",
            canonical_id=None,
            effective_severity=finding.severity,
        )

    applicable: list[Suppression] = []
    strict_denied: list[Suppression] = []
    for sup in matches:
        if policy.strict and _is_repo_or_inline_source(sup.source):
            strict_denied.append(sup)
        else:
            applicable.append(sup)

    if applicable:
        sup = applicable[0]
        return Disposition(
            finding_id=finding.finding_id,
            action=DispositionAction.SUPPRESS,
            reason=f"{sup.source}: {sup.reason}",
            canonical_id=None,
            effective_severity=None,
        )

    sup = strict_denied[0]
    return Disposition(
        finding_id=finding.finding_id,
        action=DispositionAction.DENY_SUPPRESSION,
        reason=f"suppression from {sup.source} denied under strict mode: {sup.reason}",
        canonical_id=None,
        effective_severity=finding.severity,
    )


def decide(facts: AuditFacts, policy: Policy) -> Decision:
    """Compute the unique, order-independent :class:`Decision` for ``facts`` under ``policy``.

    Raw findings, evidence, checks, and diagnostics are never mutated or deleted.
    """
    if facts.empty_reason == EmptyReason.ALLOWED_EMPTY and not policy.allow_empty:
        raise ContractValidationError(
            [
                ContractValidationIssue(
                    field="empty_reason",
                    code="invalid_empty_reason",
                    message="empty_reason 'allowed_empty' requires policy.allow_empty=True",
                )
            ]
        )

    targets_by_id = {t.target_id: t for t in facts.targets}
    evidence_by_id = {ev.id: ev for ev in facts.evidence}

    # Group findings by canonical dedup key independent of input ordering.
    groups: dict[tuple[object, ...], list[FindingV2]] = {}
    for finding in facts.findings:
        groups.setdefault(dedup_key(finding, evidence_by_id=evidence_by_id), []).append(finding)

    canonical_by_id: dict[str, str] = {}
    for members in groups.values():
        # Pick highest original severity first, breaking ties deterministically by finding_id.
        ordered = sorted(members, key=lambda f: (-f.severity.rank(), f.finding_id))
        canon = ordered[0]
        for item in ordered:
            canonical_by_id[item.finding_id] = canon.finding_id

    dispositions: list[Disposition] = []
    for finding in sorted(facts.findings, key=lambda f: f.finding_id):
        canon_id = canonical_by_id[finding.finding_id]
        if finding.finding_id != canon_id:
            dispositions.append(
                Disposition(
                    finding_id=finding.finding_id,
                    action=DispositionAction.DUPLICATE,
                    reason=f"duplicate of {canon_id}",
                    canonical_id=canon_id,
                    effective_severity=None,
                )
            )
        else:
            dispositions.append(_evaluate_canonical_disposition(finding, targets_by_id, policy))

    return recompute_decision_from_dispositions(facts, policy, dispositions)


def decide_report(
    facts: AuditFacts,
    policy: Policy,
    *,
    trust_mode: Literal["live_verifier", "imported"] = "live_verifier",
) -> AuditReportV2:
    """Validate ``facts``, compute a single :class:`Decision`, and return a validated v2 report."""
    assert_valid_audit_facts(facts, trust_mode=trust_mode)
    decision = decide(facts, policy)
    report = AuditReportV2(**facts.model_dump(), policy=policy, decision=decision)
    assert_valid_audit_report_v2(report, trust_mode=trust_mode)
    return report
