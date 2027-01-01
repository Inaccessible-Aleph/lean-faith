"""Strict read-only compatibility adapter and multi-format renderer for AuditReportV2.

This module performs no I/O, never re-executes Lean/LLM/external checks, never mutates
its input :class:`AuditReportV2`, and never re-computes :class:`Decision`. All output
channels (v1 JSON, v2 JSON, terminal, Markdown, SARIF, HTML, Blueprint, MCP, coverage)
consume the same sealed :class:`AuditReportV2` and its single :class:`Decision`.
"""

from __future__ import annotations

import json
import re
from collections.abc import Mapping
from collections.abc import Set as AbstractSet
from pathlib import Path
from typing import Any, Literal

from pydantic import ValidationError

from lean_faith import __version__
from lean_faith.audit_result import (
    ALLOWED_FOUNDATIONAL_AXIOMS,
    AlignmentStatus,
    AuditReportV2,
    CheckLayer,
    CheckRun,
    CheckStatus,
    ClaimDirection,
    ClaimKind,
    CompletenessStatus,
    ContractValidationError,
    ContractValidationIssue,
    Diagnostic,
    DiagnosticImpact,
    DispositionAction,
    Evidence,
    EvidenceKind,
    FindingV2,
    ModelDetail,
    ObservationDetail,
    ProvenanceScope,
    TargetKind,
    TargetRef,
    TargetResult,
    VerificationStatus,
    _check_wire_required_keys,
    assert_valid_audit_report_v2,
    dump_audit_report_v2,
    parse_json_no_duplicates,
    recompute_decision_from_dispositions,
    strip_live_certifications,
)
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DivergingWitness,
    DynamicProbeSummary,
    EquivalenceResult,
    Finding,
    LLMVerdict,
    SCIDimension,
)
from lean_faith.spec_resolver import BlueprintNode

ReportFormat = Literal[
    "v1",
    "v2",
    "terminal",
    "markdown",
    "json",
    "sarif",
    "html",
    "blueprint",
]

LEGACY_UNVERIFIED_CODE = "legacy_unverified"
STATIC_ONLY_SCOPE = "STATIC_ONLY"
_V1_FORMATS = frozenset({"v1", "json"})
_ALL_FORMATS = frozenset(
    {"v1", "v2", "terminal", "markdown", "json", "sarif", "html", "blueprint"}
)
_RELATION_VALUES = frozenset(
    {"EQUIVALENT", "STRONGER", "WEAKER", "SEPARATED", "INCOMPARABLE", "ERROR"}
)


def parse_output_format(value: str | None) -> Literal["v1", "v2"]:
    """Validate CLI/MCP ``--format`` selector (defaults to ``'v1'``)."""
    if value is None:
        return "v1"
    norm = value.strip().lower()
    if norm in ("v1", "v2"):
        return norm  # type: ignore[return-value]
    raise ValueError(f"Unsupported output format {value!r}; expected 'v1' or 'v2'.")


_UNATTRIBUTED_EXT_RE = re.compile(r"\[unattributed external name:\s*([^\]]+)\]")
_EXT_UNATTRIBUTED_CODES = frozenset({"external_ambiguous_target", "external_unmatched_target"})


def _is_legacy_unverified(report_v2: AuditReportV2) -> bool:
    return any(d.code == LEGACY_UNVERIFIED_CODE for d in report_v2.errors)


def _ensure_legacy_unverified_diagnostic(report_v2: AuditReportV2) -> AuditReportV2:
    """Ensure an imported v2 report always records a ``legacy_unverified`` provenance note."""
    if _is_legacy_unverified(report_v2):
        return report_v2
    notice = Diagnostic(
        code=LEGACY_UNVERIFIED_CODE,
        message="Imported historical v2 report loaded read-only; live proof certifications are not granted.",
        impact=DiagnosticImpact.NOTICE,
    )
    intermediate = report_v2.model_copy(update={"errors": [*report_v2.errors, notice]})
    decision = recompute_decision_from_dispositions(
        intermediate, report_v2.policy, list(report_v2.decision.dispositions)
    )
    projected = intermediate.model_copy(update={"decision": decision})
    assert_valid_audit_report_v2(projected, trust_mode="imported")
    return projected


def _match_scope_unattributed(
    finding: FindingV2,
    checks_by_id: Mapping[str, CheckRun],
    diags_by_check: Mapping[str, list[Diagnostic]],
) -> tuple[bool, str | None, str | None, str | None]:
    """Return ``(is_scope_level, scope_label, reason_code, diag_message)`` for a finding."""
    chk = checks_by_id.get(finding.check_id)
    default_scope = (
        chk.check_kind
        if (chk is not None and chk.check_kind)
        else (finding.layer.value if finding.layer is not None else "global")
    )
    m = _UNATTRIBUTED_EXT_RE.search(finding.detail)
    ext_name = m.group(1).strip() if m else None
    is_unattr_ext = ext_name is not None or (
        finding.layer == CheckLayer.EXTERNAL
        and (len(finding.target_ids) != 1 or finding.rule_id == "EXT-COMPARATOR")
    )
    is_unscoped = len(finding.target_ids) != 1
    if not is_unattr_ext and not is_unscoped:
        return False, None, None, None

    reason_code: str | None = None
    diag_msg: str | None = None
    check_diags = diags_by_check.get(finding.check_id, [])
    if ext_name:
        for d in check_diags:
            if d.code in _EXT_UNATTRIBUTED_CODES and (
                f"'{ext_name}'" in d.message or f'"{ext_name}"' in d.message or ext_name in d.message
            ):
                reason_code = d.code
                diag_msg = d.message
                break
    if reason_code is None:
        for d in check_diags:
            if d.code in _EXT_UNATTRIBUTED_CODES:
                reason_code = d.code
                diag_msg = d.message
                break
    if reason_code is None:
        if ext_name is not None or finding.layer == CheckLayer.EXTERNAL:
            reason_code = "external_ambiguous_target" if len(finding.target_ids) > 1 else "external_unmatched_target"
        elif len(finding.target_ids) > 1:
            reason_code = "ambiguous_multi_target"
        else:
            reason_code = "unscoped_finding"
    return True, default_scope, reason_code, diag_msg


def _norm_rel(path_str: str) -> str:
    return path_str.replace("\\", "/").lstrip("./")


def _extract_incomplete_reasons(report_v2: AuditReportV2) -> list[str]:
    """Collect deduplicated human-readable incomplete/error reasons from sealed facts."""
    reasons: list[str] = []
    seen: set[str] = set()
    reported: set[tuple[str | None, str]] = set()

    def _add(msg: str) -> None:
        clean = msg.strip()
        if clean and clean not in seen:
            seen.add(clean)
            reasons.append(clean)

    for diag in report_v2.errors:
        if (
            diag.impact in {DiagnosticImpact.FATAL, DiagnosticImpact.INCOMPLETE}
            or diag.code == LEGACY_UNVERIFIED_CODE
        ):
            _add(f"[{diag.code}] {diag.message}")
            reported.add((diag.check_id, diag.message))

    for chk in report_v2.checks:
        if chk.status in {CheckStatus.INCOMPLETE, CheckStatus.ERROR}:
            if chk.layer == CheckLayer.EXTERNAL and (chk.check_id, "; ".join(chk.reasons)) in reported:
                continue
            detail_parts = list(chk.reasons)
            if chk.reason_code and not any(chk.reason_code in part for part in detail_parts):
                detail_parts.insert(0, chk.reason_code)
            detail = "; ".join(detail_parts) if detail_parts else chk.status.value
            if chk.check_kind == "diff.equiv":
                _add(f"[diff:{chk.status.value}] {chk.check_id}: {detail}")
            else:
                _add(f"[{chk.layer.value}:{chk.status.value}] {chk.check_kind} ({chk.check_id}): {detail}")

    return reasons


def extract_display_status(report_v2: AuditReportV2) -> dict[str, Any]:
    """Extract orthogonal request, completeness, risk, alignment, and exit status from v2."""
    decision = report_v2.decision
    scope = (
        STATIC_ONLY_SCOPE
        if report_v2.provenance.scope == ProvenanceScope.STATIC_ONLY
        else report_v2.provenance.scope.value
    )
    disp_counts = {
        "keep": 0,
        "suppress": 0,
        "deny_suppression": 0,
        "duplicate": 0,
    }
    for d in decision.dispositions:
        disp_counts[d.action.value] = disp_counts.get(d.action.value, 0) + 1

    return {
        "schema_version": report_v2.schema_version,
        "run_id": report_v2.run_id,
        "request_ok": decision.completeness != CompletenessStatus.FATAL,
        "completeness": decision.completeness.value,
        "scope": scope,
        "max_severity": decision.max_severity.value if decision.max_severity else None,
        "alignment": decision.alignment.value,
        "threshold_hit": decision.threshold_hit,
        "exit_code": decision.exit_code,
        "empty_reason": report_v2.empty_reason.value if report_v2.empty_reason else None,
        "legacy_unverified": _is_legacy_unverified(report_v2),
        "incomplete_reasons": _extract_incomplete_reasons(report_v2),
        "effective_finding_ids": list(decision.effective_findings),
        "dispositions": disp_counts,
    }


def _is_qualified_verified_evidence(
    ev: Evidence,
    checks_by_id: Mapping[str, CheckRun],
    *,
    allow_live_cert: bool,
) -> bool:
    if not allow_live_cert:
        return False
    if ev.verification != VerificationStatus.VERIFIED:
        return False
    if ev.kind not in {EvidenceKind.KERNEL, EvidenceKind.RELATION}:
        return False
    chk = checks_by_id.get(ev.check_id)
    if chk is None or chk.status != CheckStatus.COMPLETED:
        return False
    if ev.proof is None:
        return False
    return len(ev.proof.check_qualified(ALLOWED_FOUNDATIONAL_AXIOMS)) == 0


def _is_finding_machine_verified(
    finding: FindingV2,
    evidence_by_id: Mapping[str, Evidence],
    checks_by_id: Mapping[str, CheckRun],
    *,
    allow_live_cert: bool,
) -> bool:
    """Map v2 evidence semantics onto legacy v1 ``machine_verified`` conservatively.

    Returns ``True`` ONLY for:
    - Exact verifiable program facts (``OBSERVED_FACT`` backed by ``OBSERVED`` evidence), OR
    - Formally proved propositions verified in THIS live run with a qualified receipt
      from a completed check.
    """
    supports = [evidence_by_id[eid] for eid in finding.evidence_ids if eid in evidence_by_id]
    if not supports:
        return False

    if finding.rule_id.upper() == "LSG301":
        return any(
            ev.kind == EvidenceKind.KERNEL
            and ev.claim.kind == ClaimKind.NEGATION
            and _is_qualified_verified_evidence(ev, checks_by_id, allow_live_cert=allow_live_cert)
            for ev in supports
        )

    if finding.claim_kind == ClaimKind.SEPARATION:
        return any(
            ev.kind == EvidenceKind.RELATION
            and ev.claim.kind == ClaimKind.SEPARATION
            and _is_qualified_verified_evidence(ev, checks_by_id, allow_live_cert=allow_live_cert)
            for ev in supports
        )

    if finding.claim_kind in {
        ClaimKind.RISK,
        ClaimKind.ALIGNMENT,
        ClaimKind.NUMERIC_CANDIDATE,
    }:
        return False

    if finding.claim_kind == ClaimKind.OBSERVED_FACT:
        return any(
            ev.claim.kind == ClaimKind.OBSERVED_FACT
            and ev.verification == VerificationStatus.OBSERVED
            for ev in supports
        )

    # Other formal claim kinds (contradiction, negation, triviality, redundant, reachable, implication)
    return any(
        ev.claim.kind == finding.claim_kind
        and _is_qualified_verified_evidence(ev, checks_by_id, allow_live_cert=allow_live_cert)
        for ev in supports
    )


def _v1_layer_for(layer: CheckLayer) -> Literal["L1-static", "L2-probe", "L3-llm", "L3-witness"]:
    if layer == CheckLayer.L2_PROBE:
        return "L2-probe"
    if layer == CheckLayer.L3_LLM:
        return "L3-llm"
    if layer == CheckLayer.L3_WITNESS:
        return "L3-witness"
    return "L1-static"


def _neutralize_certified_title(rule_id: str, title: str) -> str:
    """Rewrite certified-style wording into neutral legacy phrasing."""
    upper = rule_id.upper()
    low = title.lower()
    if upper == "LSG301" and any(
        tok in low for tok in ("verified", "kernel-certified", "certified", "machine-verified", "proved")
    ):
        return "Historical negation candidate (legacy_unverified)"
    if upper == "LSG207" and any(
        tok in low for tok in ("strictly", "verified", "certified", "machine-verified")
    ):
        return "Historical modified theorem statement (structural change; legacy_unverified)"
    cleaned = title
    for pat, repl in (
        (r"\bkernel[-\s]+certified\b", "legacy (not re-checked)"),
        (r"\bmachine[-\s]+verified\b", "legacy (not re-checked)"),
        (r"\bverified\b", "legacy (not re-checked)"),
        (r"\bcertified\b", "legacy (not re-checked)"),
    ):
        cleaned = re.sub(pat, repl, cleaned, flags=re.IGNORECASE)
    return cleaned


def _finding_v2_to_v1(
    finding: FindingV2,
    evidence_by_id: Mapping[str, Evidence],
    checks_by_id: Mapping[str, CheckRun],
    *,
    allow_live_cert: bool,
    member_label: str | None = None,
    scope_unattributed: bool = False,
    scope_label: str | None = None,
    unattributed_reason: str | None = None,
    diag_message: str | None = None,
    revoke_cert: bool = False,
) -> Finding:
    mv = (
        False
        if (scope_unattributed or revoke_cert)
        else _is_finding_machine_verified(
            finding,
            evidence_by_id,
            checks_by_id,
            allow_live_cert=allow_live_cert,
        )
    )
    ev_parts: list[str] = []
    if scope_unattributed:
        if scope_label:
            ev_parts.append(f"scope={scope_label}")
        if unattributed_reason:
            ev_parts.append(f"unattributed_reason={unattributed_reason}")
    if member_label and f"member={member_label}" not in finding.detail and member_label not in finding.detail:
        ev_parts.append(f"member={member_label}")
    for eid in finding.evidence_ids:
        ev = evidence_by_id.get(eid)
        if ev is not None and ev.artifact_ref:
            ev_parts.append(f"artifact={ev.artifact_ref}")
    if finding.evidence_ids:
        ev_parts.append(f"evidence_ids={','.join(finding.evidence_ids)}")
    evidence_str = "; ".join(ev_parts) if ev_parts else None

    detail = finding.detail
    if scope_unattributed:
        notes: list[str] = []
        if scope_label and f"scope={scope_label}" not in detail:
            notes.append(f"scope={scope_label}")
        if unattributed_reason and unattributed_reason not in detail:
            notes.append(f"reason={unattributed_reason}")
        if diag_message and diag_message not in detail:
            notes.append(diag_message)
        if notes:
            detail = f"{detail} [{'; '.join(notes)}]"

    title = finding.title
    # Guard against stale strict/certified wording if verification was stripped/unverified.
    if not mv:
        if finding.rule_id.upper() == "LSG207" and re.search(
            r"\b(?:strictly|verified|certified|machine-verified|kernel-certified|proved)\b",
            title,
            re.IGNORECASE,
        ):
            title = "Modified theorem statement has unverified structural change (LSG207)"
        elif finding.rule_id.upper() == "LSG301" and any(
            tok in title.lower() for tok in ("verified", "certified", "proved")
        ):
            title = _neutralize_certified_title(finding.rule_id, title)

    return Finding(
        rule_id=finding.rule_id,
        layer=_v1_layer_for(finding.layer),
        severity=finding.severity,
        sci_dimension=SCIDimension(finding.sci_dimension.value),
        sci_category=finding.sci_category,
        title=title,
        detail=detail,
        evidence=evidence_str,
        machine_verified=mv,
    )


def _derive_diff_equivalence_from_v2(
    pair_ref: TargetRef,
    checks_for_pair: list[CheckRun],
    evidence_by_id: Mapping[str, Evidence],
    checks_by_id: Mapping[str, CheckRun],
    findings_for_pair: list[FindingV2],
    *,
    base_equiv: EquivalenceResult | None = None,
    allow_live_cert: bool = True,
) -> EquivalenceResult:
    """Conservatively project a ``diff_pair``'s relation proofs into v1 ``EquivalenceResult``."""
    diff_checks = [c for c in checks_for_pair if c.check_kind == "diff.equiv"]
    primary_chk = diff_checks[0] if diff_checks else None
    all_evs = [
        evidence_by_id[eid]
        for chk in diff_checks
        for eid in chk.evidence_ids
        if eid in evidence_by_id
    ]
    if not all_evs:
        all_evs = [ev for ev in evidence_by_id.values() if pair_ref.target_id in ev.target_ids]

    direction_receipts: dict[str, list[str]] = {}
    direction_proof_receipts: dict[str, dict[str, Any]] = {}
    qualified_rel_evs: list[tuple[str, Evidence]] = []
    qualified_env_digests: set[str] = set()
    qualified_ctx_digests: set[str] = set()
    structural_obs = False

    for ev in all_evs:
        if ev.kind == EvidenceKind.OBSERVATION and ev.claim.kind == ClaimKind.OBSERVED_FACT:
            if isinstance(ev.detail, ObservationDetail) and ev.detail.predicate == "diff.structural_change":
                structural_obs = True
            continue
        if ev.kind != EvidenceKind.RELATION:
            continue
        # Only relation proofs targeting this exact single diff_pair may participate.
        if ev.target_ids != [pair_ref.target_id]:
            continue
        dir_key: str | None = None
        if ev.claim.kind == ClaimKind.IMPLICATION and ev.claim.direction == ClaimDirection.HEAD_TO_BASE:
            dir_key = "HEAD_TO_BASE"
        elif ev.claim.kind == ClaimKind.IMPLICATION and ev.claim.direction == ClaimDirection.BASE_TO_HEAD:
            dir_key = "BASE_TO_HEAD"
        elif ev.claim.kind == ClaimKind.SEPARATION:
            dir_key = "SEPARATION"
        if dir_key is None:
            continue
        if ev.proof is not None:
            direction_receipts[dir_key] = list(ev.proof.axioms)
            direction_proof_receipts[dir_key] = ev.proof.model_dump(mode="json")
        if _is_qualified_verified_evidence(ev, checks_by_id, allow_live_cert=allow_live_cert):
            qualified_rel_evs.append((dir_key, ev))
            qualified_env_digests.add(ev.proof.environment_digest if ev.proof is not None else "")
            qualified_ctx_digests.add(ev.context_digest or "")

    cross_env_mismatch = len(qualified_env_digests) > 1 or (
        bool(qualified_env_digests) and any(not d for d in qualified_env_digests)
    )
    cross_ctx_mismatch = len(qualified_ctx_digests) > 1 or (
        bool(qualified_ctx_digests) and any(not d for d in qualified_ctx_digests)
    )
    single_env: str | None = (
        next(iter(qualified_env_digests))
        if (len(qualified_env_digests) == 1 and not cross_env_mismatch and not cross_ctx_mismatch)
        else None
    )

    forward_ev: Evidence | None = None
    backward_ev: Evidence | None = None
    sep_ev: Evidence | None = None
    if (
        not cross_env_mismatch
        and not cross_ctx_mismatch
        and len(qualified_env_digests) == 1
        and len(qualified_ctx_digests) == 1
    ):
        for dir_key, ev in qualified_rel_evs:
            if dir_key == "HEAD_TO_BASE":
                forward_ev = ev
            elif dir_key == "BASE_TO_HEAD":
                backward_ev = ev
            elif dir_key == "SEPARATION":
                sep_ev = ev

    structural_risk = bool(
        structural_obs
        or any(
            f.rule_id.upper() == "LSG207" and f.claim_kind == ClaimKind.RISK
            for f in findings_for_pair
        )
    )
    conflict = bool(
        any(c.reason_code == "evidence_conflict" for c in diff_checks)
        or (forward_ev is not None and backward_ev is not None and sep_ev is not None)
    )

    incomplete_reasons: list[str] = []
    has_incomplete = False
    has_error = False
    for chk in diff_checks:
        if chk.status == CheckStatus.INCOMPLETE:
            has_incomplete = True
            incomplete_reasons.extend(chk.reasons or ([chk.reason_code] if chk.reason_code else ["incomplete"]))
        elif chk.status == CheckStatus.ERROR:
            has_error = True
            incomplete_reasons.extend(chk.reasons or ([chk.reason_code] if chk.reason_code else ["error"]))
    if cross_env_mismatch:
        incomplete_reasons.append("cross_env_mismatch")
    if cross_ctx_mismatch:
        incomplete_reasons.append("cross_ctx_mismatch")

    if not allow_live_cert and (base_equiv is not None and base_equiv.relation in {"EQUIVALENT", "STRONGER", "WEAKER", "SEPARATED"}):
        incomplete_reasons.append(LEGACY_UNVERIFIED_CODE)

    withhold_cert = (
        conflict
        or cross_env_mismatch
        or cross_ctx_mismatch
        or not allow_live_cert
    )
    if withhold_cert or has_error or has_incomplete:
        fwd = False
        bwd = False
        sep = False
    else:
        fwd = forward_ev is not None
        bwd = backward_ev is not None
        sep = sep_ev is not None

    if withhold_cert:
        direction_receipts = {}
        direction_proof_receipts = {}
        single_env = None

    if conflict:
        relation: str = "INCOMPARABLE"
        note = "evidence_conflict: contradictory bidirectional implication and separation evidence; certification withheld."
    elif cross_env_mismatch or cross_ctx_mismatch:
        relation = "INCOMPARABLE"
        mismatch_codes = [
            code
            for flag, code in (
                (cross_env_mismatch, "cross_env_mismatch"),
                (cross_ctx_mismatch, "cross_ctx_mismatch"),
            )
            if flag
        ]
        note = (
            f"{', '.join(mismatch_codes)}: relation proofs come from different "
            "environments or contexts; certification withheld."
        )
    elif has_error:
        relation = "ERROR"
        note = "; ".join(incomplete_reasons) or "diff.equiv check failed with error."
    elif has_incomplete:
        relation = "INCOMPARABLE"
        detail_msg = "; ".join(incomplete_reasons) or "incomplete"
        note = f"Incomplete diff equivalence verification ({detail_msg}); downgraded conservatively to INCOMPARABLE."
    elif not allow_live_cert:
        relation = "INCOMPARABLE"
        note = "legacy_unverified: imported report cannot carry live relation proof certification."
    elif fwd and bwd:
        relation = "EQUIVALENT"
        note = (
            base_equiv.note
            if (base_equiv and base_equiv.relation == "EQUIVALENT" and base_equiv.note)
            else "Both HEAD→BASE and BASE→HEAD implications verified in Lean 4."
        )
    elif bwd and sep:
        relation = "WEAKER"
        note = (
            base_equiv.note
            if (base_equiv and base_equiv.relation == "WEAKER" and base_equiv.note)
            else "Verified BASE→HEAD implication and ¬(HEAD↔BASE) separation."
        )
    elif fwd and sep:
        relation = "STRONGER"
        note = (
            base_equiv.note
            if (base_equiv and base_equiv.relation == "STRONGER" and base_equiv.note)
            else "Verified HEAD→BASE implication and ¬(HEAD↔BASE) separation."
        )
    elif sep:
        relation = "SEPARATED"
        note = (
            base_equiv.note
            if (base_equiv and base_equiv.relation == "SEPARATED" and base_equiv.note)
            else "Verified ¬(HEAD↔BASE) separation."
        )
    else:
        relation = "INCOMPARABLE"
        notes_parts: list[str] = []
        if fwd:
            notes_parts.append("only forward implication (HEAD→BASE) verified; reverse unknown")
        if bwd:
            notes_parts.append("only backward implication (BASE→HEAD) verified; reverse unknown")
        if structural_risk:
            notes_parts.append("structural signature change risk retained (separation not proved)")
        if base_equiv and base_equiv.relation == "INCOMPARABLE" and base_equiv.note:
            notes_parts.append(base_equiv.note)
        note = "; ".join(dict.fromkeys(notes_parts)) or "No complete bidirectional or separation proof verified."

    if relation not in _RELATION_VALUES:
        relation = "INCOMPARABLE"

    return EquivalenceResult(
        relation=relation,  # type: ignore[arg-type]
        forward_proved=fwd,
        backward_proved=bwd,
        separated_proved=sep,
        sa_pass=None,
        sa_pass_soft=None,
        shadow_results=[],
        elapsed_ms=primary_chk.elapsed_ms if primary_chk else (base_equiv.elapsed_ms if base_equiv else 0),
        note=note,
        structural_risk=structural_risk,
        evidence_conflict=conflict,
        direction_receipts=direction_receipts,
        forward_axioms=list(forward_ev.proof.axioms) if (fwd and forward_ev and forward_ev.proof) else None,
        backward_axioms=list(backward_ev.proof.axioms) if (bwd and backward_ev and backward_ev.proof) else None,
        separation_axioms=list(sep_ev.proof.axioms) if (sep and sep_ev and sep_ev.proof) else None,
        forward_qualified=fwd,
        backward_qualified=bwd,
        separation_qualified=sep,
        direction_proof_receipts=direction_proof_receipts if not withhold_cert else {},
        environment_digest=single_env,
        receipt_incomplete_reason=(
            base_equiv.receipt_incomplete_reason
            if (base_equiv is not None and base_equiv.receipt_incomplete_reason)
            else (
                "; ".join(dict.fromkeys(incomplete_reasons))
                if ((has_incomplete or cross_env_mismatch or cross_ctx_mismatch) and incomplete_reasons)
                else None
            )
        ),
    )


def _derive_l2_probe_status(
    checks_for_l2: list[CheckRun],
    base_summary: DynamicProbeSummary | None = None,
) -> tuple[Literal["complete", "incomplete", "skipped"], list[str], DynamicProbeSummary]:
    """Derive legacy ``probe_status`` strictly from ``CheckLayer.L2_PROBE`` checks."""
    l2_checks = [c for c in checks_for_l2 if c.layer == CheckLayer.L2_PROBE]
    if not l2_checks:
        if base_summary is not None and base_summary.ran:
            # Never fabricate L2 completion when v2 has no L2 check.
            return "skipped", [], base_summary.model_copy(
                update={
                    "probe_status": "skipped",
                    "incomplete_probes": [],
                    "incomplete_reasons": [],
                }
            )
        return "skipped", [], (base_summary or DynamicProbeSummary(ran=False, probe_status="skipped"))

    incomplete_names: list[str] = []
    incomplete_reasons: list[str] = []
    any_incomplete = False
    any_completed = False
    total_ms = 0
    for chk in l2_checks:
        total_ms += chk.elapsed_ms
        if chk.status in {CheckStatus.INCOMPLETE, CheckStatus.ERROR}:
            any_incomplete = True
            if chk.check_kind == "diff.equiv":
                incomplete_names.append("diff.equiv")
            elif base_summary and base_summary.incomplete_probes:
                incomplete_names.extend(base_summary.incomplete_probes)
            else:
                incomplete_names.append(chk.check_kind)
            if chk.reasons:
                incomplete_reasons.extend(chk.reasons)
            elif chk.reason_code:
                incomplete_reasons.append(chk.reason_code)
            else:
                incomplete_reasons.append(chk.status.value)
        elif chk.status == CheckStatus.COMPLETED:
            any_completed = True

    dedup_names = list(dict.fromkeys(incomplete_names))
    dedup_reasons = list(dict.fromkeys(incomplete_reasons))
    if any_incomplete:
        status: Literal["complete", "incomplete", "skipped"] = "incomplete"
    elif any_completed:
        status = "complete"
    else:
        status = "skipped"

    if base_summary is not None:
        summary = base_summary.model_copy(
            update={
                "ran": status != "skipped" or base_summary.ran,
                "probe_status": status,
                "incomplete_probes": dedup_names if status == "incomplete" else [],
                "incomplete_reasons": dedup_reasons if status == "incomplete" else [],
                "elapsed_ms": total_ms or base_summary.elapsed_ms,
            }
        )
    else:
        summary = DynamicProbeSummary(
            ran=status != "skipped",
            probe_status=status,
            incomplete_probes=dedup_names if status == "incomplete" else [],
            incomplete_reasons=dedup_reasons if status == "incomplete" else [],
            elapsed_ms=total_ms,
        )
    return status, summary.incomplete_probes, summary


def _has_verified_negation_for_targets(
    target_ids: set[str],
    evidence_by_id: Mapping[str, Evidence],
    checks_by_id: Mapping[str, CheckRun],
    *,
    allow_live_cert: bool,
) -> tuple[bool, str | None]:
    for ev in evidence_by_id.values():
        if (
            ev.kind == EvidenceKind.KERNEL
            and ev.claim.kind == ClaimKind.NEGATION
            and len(ev.target_ids) == 1
            and ev.target_ids[0] in target_ids
            and _is_qualified_verified_evidence(ev, checks_by_id, allow_live_cert=allow_live_cert)
        ):
            return True, ev.target_ids[0]
    return False, None


def _select_primary_model_evidence(
    primary_llm: CheckRun,
    evidence_by_id: Mapping[str, Evidence],
    finding_evidence_ids: AbstractSet[str],
    target_result: TargetResult | None,
) -> Evidence | None:
    """Select the single authoritative model-verdict evidence for ``primary_llm``.

    Order-invariant and ignores per-finding ``ModelDetail`` entries emitted for
    ``LSG302`` / ``LSG303`` / ``LSG304`` findings.
    """
    model_evs = [
        ev
        for eid in primary_llm.evidence_ids
        if (ev := evidence_by_id.get(eid)) is not None
        and ev.kind == EvidenceKind.MODEL
        and isinstance(ev.detail, ModelDetail)
    ]
    if not model_evs:
        return None

    canonical_id = f"ev_{primary_llm.check_id}_verdict"
    non_finding = [ev for ev in model_evs if ev.id not in finding_evidence_ids]
    # 1. Canonical non-finding verdict evidence
    for ev in non_finding:
        if ev.id == canonical_id:
            return ev
    # 2. Non-finding ALIGNMENT ModelDetail
    for ev in non_finding:
        if ev.claim.kind == ClaimKind.ALIGNMENT:
            return ev
    # 3. Any non-finding ModelDetail
    if non_finding:
        return non_finding[0]
    # 4. Fallback only when zero non-finding ModelDetail exist and alignment wasn't explicitly set
    if target_result is None or target_result.alignment == AlignmentStatus.NOT_REQUESTED:
        for ev in model_evs:
            if ev.id == canonical_id:
                return ev
        for ev in model_evs:
            if ev.claim.kind == ClaimKind.ALIGNMENT:
                return ev
        return model_evs[0]
    return None


def _derive_llm_verdict_from_v2(
    target_ref: TargetRef,
    target_result: TargetResult | None,
    checks_for_llm: list[CheckRun],
    evidence_by_id: Mapping[str, Evidence],
    checks_by_id: Mapping[str, CheckRun],
    targets_by_id: Mapping[str, TargetRef],
    *,
    base_verdict: LLMVerdict | None = None,
    allow_live_cert: bool = True,
    member_ids: list[str] | None = None,
    finding_evidence_ids: AbstractSet[str] = frozenset(),
) -> LLMVerdict:
    # Deduplicate by unique check_id and include both judgement and numeric.falsify checks.
    unique_llm_by_id: dict[str, CheckRun] = {}
    for chk in checks_for_llm:
        if chk.layer == CheckLayer.L3_LLM or chk.check_kind == "numeric.falsify":
            unique_llm_by_id.setdefault(chk.check_id, chk)
    llm_checks = list(unique_llm_by_id.values())
    judgement_checks = [c for c in llm_checks if c.check_kind != "numeric.falsify"]
    primary_llm = judgement_checks[0] if judgement_checks else (llm_checks[0] if llm_checks else None)
    active_llm_checks = [
        c
        for c in llm_checks
        if c.status != CheckStatus.DISABLED and c.execution_source.value != "none"
    ]

    if primary_llm is None and (base_verdict is None or not base_verdict.ran):
        return LLMVerdict(ran=False, verdict="SKIPPED", stage_status="skipped")

    cert_scope = set(member_ids) if member_ids else {target_ref.target_id}
    has_cert_neg, cert_tid = _has_verified_negation_for_targets(
        cert_scope,
        evidence_by_id,
        checks_by_id,
        allow_live_cert=allow_live_cert,
    )
    cert_member_name: str | None = None
    if cert_tid is not None:
        ct = targets_by_id.get(cert_tid)
        cert_member_name = ct.full_name if (ct and ct.full_name) else cert_tid

    # Pull verdict & request metadata from the single authoritative primary evidence.
    model_verdict_str: str | None = None
    request_digest: str | None = None
    candidate_ids: list[str] = []
    if primary_llm is not None:
        primary_ev = _select_primary_model_evidence(
            primary_llm,
            evidence_by_id,
            finding_evidence_ids,
            target_result,
        )
        if primary_ev is not None and isinstance(primary_ev.detail, ModelDetail):
            request_digest = primary_ev.detail.request_digest
            candidate_ids = list(primary_ev.detail.candidate_ids)
            if primary_ev.detail.verdict is not None:
                model_verdict_str = primary_ev.detail.verdict.value

    if model_verdict_str is None and target_result is not None:
        al = target_result.alignment.value
        if al == "aligned":
            model_verdict_str = "ALIGNED"
        elif al == "suspicious":
            model_verdict_str = "SUSPICIOUS"
        elif al == "misformalized":
            model_verdict_str = "MISFORMALIZED"
        elif al == "abstained":
            model_verdict_str = "UNDECIDABLE"
        elif base_verdict is not None:
            model_verdict_str = base_verdict.verdict
    elif model_verdict_str is None:
        model_verdict_str = base_verdict.verdict if base_verdict is not None else "SKIPPED"

    stage_status: Literal["completed", "abstained", "error", "skipped"] = "skipped"
    error_reason = base_verdict.error_reason if base_verdict else None
    abstain_reason = base_verdict.abstain_reason if base_verdict else None
    cached = base_verdict.cached if base_verdict else False
    if llm_checks:
        cached = bool(active_llm_checks) and all(
            c.execution_source.value == "cache" for c in active_llm_checks
        )
    if primary_llm is not None:
        if primary_llm.status in {CheckStatus.ERROR, CheckStatus.INCOMPLETE}:
            stage_status = "error"
            if not error_reason:
                error_reason = "; ".join(primary_llm.reasons) or primary_llm.reason_code
        elif primary_llm.status == CheckStatus.DISABLED:
            stage_status = "skipped"
        elif model_verdict_str == "UNDECIDABLE":
            stage_status = "abstained"
            if not abstain_reason and primary_llm.reason_code:
                abstain_reason = primary_llm.reason_code
        elif primary_llm.status == CheckStatus.COMPLETED:
            stage_status = "completed"
    elif base_verdict is not None:
        stage_status = base_verdict.stage_status

    dw: DivergingWitness | None = None
    if base_verdict is not None and base_verdict.diverging_witness is not None:
        note = base_verdict.diverging_witness.kernel_check_note
        if not has_cert_neg and base_verdict.diverging_witness.kernel_verified:
            note = (
                f"{note}; certification revoked/unverified"
                if note
                else "No live qualified target negation proof in sealed v2 report."
            )
        dw = base_verdict.diverging_witness.model_copy(
            update={"kernel_verified": has_cert_neg, "kernel_check_note": note}
        )
    elif has_cert_neg:
        dw = DivergingWitness(
            object_description=f"Certified negation of target {cert_member_name or target_ref.target_id}",
            kernel_verified=True,
            kernel_check_note="Verified from sealed ProofReceipt in current run.",
        )

    # base_v1 is descriptive only: never copy fix_equivalence relation/proof booleans
    # without backing live proof evidence in the sealed v2 report.
    fix_eq: EquivalenceResult | None = None

    if llm_checks:
        model_calls = sum(max(0, int(c.attempts or 0)) for c in active_llm_checks)
        prompt_tokens = sum(
            max(0, int(c.usage.new_input))
            for c in active_llm_checks
            if c.usage is not None and c.usage.new_input is not None
        )
        completion_tokens = sum(
            max(0, int(c.usage.new_output))
            for c in active_llm_checks
            if c.usage is not None and c.usage.new_output is not None
        )
        any_unknown_hist_in = any(
            c.execution_source.value == "cache"
            and (c.usage is None or c.usage.historical_input is None)
            for c in active_llm_checks
        )
        any_unknown_hist_out = any(
            c.execution_source.value == "cache"
            and (c.usage is None or c.usage.historical_output is None)
            for c in active_llm_checks
        )
        hist_ins = [
            max(0, int(c.usage.historical_input))
            for c in active_llm_checks
            if c.usage is not None and c.usage.historical_input is not None
        ]
        hist_outs = [
            max(0, int(c.usage.historical_output))
            for c in active_llm_checks
            if c.usage is not None and c.usage.historical_output is not None
        ]
        hist_in = None if (any_unknown_hist_in or not hist_ins) else sum(hist_ins)
        hist_out = None if (any_unknown_hist_out or not hist_outs) else sum(hist_outs)
        ran = bool(active_llm_checks)
    else:
        model_calls = base_verdict.model_calls if base_verdict else 0
        prompt_tokens = base_verdict.prompt_tokens if base_verdict else 0
        completion_tokens = base_verdict.completion_tokens if base_verdict else 0
        hist_in = base_verdict.historical_prompt_tokens if base_verdict else None
        hist_out = base_verdict.historical_completion_tokens if base_verdict else None
        ran = base_verdict.ran if base_verdict else False

    allowed_verdicts = {
        "ALIGNED",
        "SUSPICIOUS",
        "MISFORMALIZED",
        "UNDECIDABLE",
        "UNSPECIFIED",
        "SKIPPED",
    }
    safe_verdict = model_verdict_str if model_verdict_str in allowed_verdicts else "UNSPECIFIED"

    if base_verdict is not None:
        return base_verdict.model_copy(
            update={
                "ran": ran,
                "cached": cached,
                "verdict": safe_verdict,
                "diverging_witness": dw,
                "fix_equivalence": fix_eq,
                "prompt_tokens": prompt_tokens,
                "completion_tokens": completion_tokens,
                "historical_prompt_tokens": hist_in,
                "historical_completion_tokens": hist_out,
                "model_calls": model_calls,
                "request_digest": request_digest or base_verdict.request_digest,
                "stage_status": stage_status,
                "error_reason": error_reason,
                "abstain_reason": abstain_reason,
                "candidate_member": cert_member_name or base_verdict.candidate_member,
                "candidate_ids": candidate_ids or list(base_verdict.candidate_ids),
            }
        )

    return LLMVerdict(
        ran=ran,
        cached=cached,
        verdict=safe_verdict,  # type: ignore[arg-type]
        diverging_witness=dw,
        fix_equivalence=fix_eq,
        prompt_tokens=prompt_tokens,
        completion_tokens=completion_tokens,
        historical_prompt_tokens=hist_in,
        historical_completion_tokens=hist_out,
        request_digest=request_digest,
        stage_status=stage_status,
        error_reason=error_reason,
        abstain_reason=abstain_reason,
        model_calls=model_calls,
        candidate_member=cert_member_name,
        candidate_ids=candidate_ids,
    )


def _strip_equiv_cert(eq: EquivalenceResult) -> EquivalenceResult:
    rel = eq.relation
    if rel in {"EQUIVALENT", "STRONGER", "WEAKER", "SEPARATED"}:
        rel = "INCOMPARABLE"
    note = eq.note
    if LEGACY_UNVERIFIED_CODE not in note:
        note = f"{LEGACY_UNVERIFIED_CODE}: {note}" if note else f"{LEGACY_UNVERIFIED_CODE}: historical proof not re-verified"
    return eq.model_copy(
        update={
            "relation": rel,
            "forward_proved": False,
            "backward_proved": False,
            "separated_proved": False,
            "forward_qualified": False,
            "backward_qualified": False,
            "separation_qualified": False,
            "sa_pass": None,
            "sa_pass_soft": None,
            "shadow_results": [],
            "direction_receipts": {},
            "direction_proof_receipts": {},
            "forward_axioms": None,
            "backward_axioms": None,
            "separation_axioms": None,
            "environment_digest": None,
            "note": note,
        }
    )


def _match_base_result(
    tref: TargetRef,
    base_results: list[DeclAuditResult],
    used_indices: set[int],
    targets_by_id: Mapping[str, TargetRef],
) -> DeclAuditResult | None:
    if tref.kind == TargetKind.JOINT:
        member_names = [
            targets_by_id[mid].full_name
            for mid in tref.member_ids
            if mid in targets_by_id and targets_by_id[mid].full_name
        ]
        for idx, r in enumerate(base_results):
            if idx in used_indices:
                continue
            if r.joint_roots and (not member_names or set(member_names).issubset(set(r.joint_roots))):
                used_indices.add(idx)
                return r
        for idx, r in enumerate(base_results):
            if idx not in used_indices and r.joint_roots:
                used_indices.add(idx)
                return r
        return None

    target_name = tref.full_name or (tref.path or tref.target_id)
    target_path = _norm_rel(tref.path) if tref.path else ""
    # Prefer exact (name, path) match first.
    for idx, r in enumerate(base_results):
        if idx in used_indices or r.joint_roots:
            continue
        r_path = _norm_rel(r.file_path)
        if r.decl_name == target_name and (not target_path or r_path == target_path or r_path.endswith("/" + target_path)):
            used_indices.add(idx)
            return r
    # Fallback to unique exact decl_name match (never suffix/short-name guessing).
    name_matches = [
        idx
        for idx, r in enumerate(base_results)
        if idx not in used_indices and not r.joint_roots and r.decl_name == target_name
    ]
    if len(name_matches) == 1:
        used_indices.add(name_matches[0])
        return base_results[name_matches[0]]
    return None


def project_v1(
    report: AuditReportV2,
    *,
    base_v1: AuditReport | None = None,
    imported: bool = False,
) -> AuditReport:
    """Project a sealed :class:`AuditReportV2` into a compatible v1 :class:`AuditReport`.

    Consumes only ``report`` (and optional descriptive metadata from ``base_v1``).
    Never mutates ``report``, never re-runs checks, and never re-computes ``Decision``.

    Guarantees:
    - ``probe_status`` strictly reflects ``L2-probe`` checks; non-L2 required failures
      are surfaced in ``errors``.
    - ``machine_verified`` is ``True`` only for exact ``OBSERVED`` program facts or
      live qualified ``VERIFIED`` formal proofs from completed checks.
    - ``kernel_verified`` is ``True`` only for certified target negations.
    - Imported / ``legacy_unverified`` reports never receive live certification.
    - Diff relations lacking complete qualified proof receipts degrade to ``INCOMPARABLE``.
    """
    if imported:
        report = _ensure_legacy_unverified_diagnostic(strip_live_certifications(report))
    allow_live_cert = not imported and not _is_legacy_unverified(report)
    targets_by_id = {t.target_id: t for t in report.targets}
    checks_by_id = {c.check_id: c for c in report.checks}
    evidence_by_id = {ev.id: ev for ev in report.evidence}
    results_by_tid = {tr.target_id: tr for tr in report.results}
    disp_by_fid = {d.finding_id: d for d in report.decision.dispositions}
    effective_set = set(report.decision.effective_findings)
    diags_by_check: dict[str, list[Diagnostic]] = {}
    for diag in report.errors:
        if diag.check_id:
            diags_by_check.setdefault(diag.check_id, []).append(diag)

    checks_by_tid: dict[str, list[CheckRun]] = {}
    for chk in report.checks:
        for tid in chk.target_ids:
            checks_by_tid.setdefault(tid, []).append(chk)

    findings_by_tid: dict[str, list[FindingV2]] = {}
    for fnd in report.findings:
        for tid in fnd.target_ids:
            findings_by_tid.setdefault(tid, []).append(fnd)

    diff_pairs_by_head: dict[str, list[TargetRef]] = {}
    diff_pairs_by_name_path: dict[tuple[str | None, str | None], list[TargetRef]] = {}
    member_to_joint: dict[str, str] = {}
    for t in report.targets:
        if t.kind == TargetKind.DIFF_PAIR:
            if t.head_id:
                diff_pairs_by_head.setdefault(t.head_id, []).append(t)
            diff_pairs_by_name_path.setdefault((t.full_name, t.path), []).append(t)
        elif t.kind == TargetKind.JOINT:
            for mid in t.member_ids:
                member_to_joint[mid] = t.target_id

    # If the sealed report is FATAL with no TargetResults (e.g. contract error report),
    # never leak stale unvalidated base_v1 results.
    if report.decision.completeness == CompletenessStatus.FATAL and not report.results:
        return AuditReport(
            tool="lean-faith",
            version=report.provenance.tool_version or __version__,
            lean_version=report.provenance.lean_version or (base_v1.lean_version if base_v1 else ""),
            target=(base_v1.target if base_v1 else (report.provenance.git_base or "")),
            results=[],
            excluded_constants=list(report.excluded_constants),
            skipped_unchanged_decls=report.skipped_unchanged_decls,
            external_gate_notes=list(report.external_gate_notes),
            errors=_extract_incomplete_reasons(report),
        )

    # Determine which TargetRef items become v1 DeclAuditResult rows.
    primary_targets: list[TargetRef] = []
    seen_primary: set[str] = set()
    joint_target_ids = {t.target_id for t in report.targets if t.kind == TargetKind.JOINT}
    head_ids_with_pair = {t.head_id for t in report.targets if t.kind == TargetKind.DIFF_PAIR and t.head_id}
    covered_pair_ids: set[str] = set()

    for tr in report.results:
        tref = targets_by_id.get(tr.target_id)
        if tref is None or tref.target_id in seen_primary:
            continue
        # Member declarations owned by a joint root are folded into the joint root row
        # when base_v1 uses the unified joint row representation.
        if tref.target_id in member_to_joint and member_to_joint[tref.target_id] in results_by_tid:
            continue
        # Avoid duplicate row for a diff_pair when its head declaration already owns a row.
        if tref.kind == TargetKind.DIFF_PAIR and tref.head_id and tref.head_id in results_by_tid:
            covered_pair_ids.add(tref.target_id)
            continue
        # Also skip duplicate decl rows when a diff_pair matches via (full_name, path) and head exists.
        if tref.kind == TargetKind.DIFF_PAIR and (tref.full_name, tref.path):
            matching_decl_in_results = any(
                (dt := targets_by_id.get(other_tr.target_id)) is not None
                and dt.kind == TargetKind.DECLARATION
                and dt.full_name == tref.full_name
                and dt.path == tref.path
                for other_tr in report.results
            )
            if matching_decl_in_results:
                covered_pair_ids.add(tref.target_id)
                continue
        primary_targets.append(tref)
        seen_primary.add(tref.target_id)

    # Include any diff_pair with findings/checks that wasn't already merged into a head decl row.
    for t in report.targets:
        if t.kind == TargetKind.DIFF_PAIR and t.target_id not in covered_pair_ids and t.target_id not in seen_primary:
            if t.head_id and t.head_id in seen_primary:
                continue
            if checks_by_tid.get(t.target_id) or findings_by_tid.get(t.target_id):
                primary_targets.append(t)
                seen_primary.add(t.target_id)

    base_results = list(base_v1.results) if base_v1 else []
    used_base_indices: set[int] = set()
    projected_results: list[DeclAuditResult] = []
    emitted_finding_ids: set[str] = set()

    for tref in primary_targets:
        base_r = _match_base_result(tref, base_results, used_base_indices, targets_by_id)
        tr = results_by_tid.get(tref.target_id)

        scope_tids: list[str] = [tref.target_id]
        member_ids: list[str] | None = None
        joint_roots: list[str] = []
        if tref.kind == TargetKind.JOINT and tref.target_id in joint_target_ids:
            member_ids = list(tref.member_ids)
            scope_tids.extend(member_ids)
            joint_roots = [
                targets_by_id[mid].full_name
                for mid in member_ids
                if mid in targets_by_id and targets_by_id[mid].full_name
            ]
            if not joint_roots and base_r and base_r.joint_roots:
                joint_roots = list(base_r.joint_roots)

        # Attach associated diff_pair targets (same head or same full_name + path).
        attached_pairs: list[TargetRef] = []
        if tref.kind == TargetKind.DIFF_PAIR:
            attached_pairs.append(tref)
        else:
            if tref.target_id in head_ids_with_pair:
                attached_pairs.extend(diff_pairs_by_head.get(tref.target_id, []))
            for cand in diff_pairs_by_name_path.get((tref.full_name, tref.path), []):
                if cand.target_id not in {p.target_id for p in attached_pairs}:
                    attached_pairs.append(cand)
        for pair in attached_pairs:
            if pair.target_id not in scope_tids:
                scope_tids.append(pair.target_id)

        scope_checks: list[CheckRun] = []
        seen_cids: set[str] = set()
        for tid in scope_tids:
            for chk in checks_by_tid.get(tid, []):
                if chk.check_id not in seen_cids:
                    seen_cids.add(chk.check_id)
                    scope_checks.append(chk)

        probe_status, inc_probes, dyn_summary = _derive_l2_probe_status(
            scope_checks,
            base_summary=base_r.dynamic_probes if base_r else None,
        )

        # Derive diff_equivalence conservatively from sealed relation evidence BEFORE
        # projecting findings so withheld separation certs also revoke LSG207 claims.
        diff_eq: EquivalenceResult | None = None
        attached_pair_ids = {p.target_id for p in attached_pairs}
        if attached_pairs:
            pair = attached_pairs[0]
            pair_checks = checks_by_tid.get(pair.target_id, [])
            pair_findings = findings_by_tid.get(pair.target_id, [])
            diff_eq = _derive_diff_equivalence_from_v2(
                pair,
                pair_checks,
                evidence_by_id,
                checks_by_id,
                pair_findings,
                base_equiv=base_r.diff_equivalence if base_r else None,
                allow_live_cert=allow_live_cert,
            )
        # base_v1 is descriptive only: never copy diff_equivalence relation/proof booleans
        # when sealed v2 report has no corresponding diff_pair evidence.
        diff_cert_withheld = bool(
            diff_eq is not None
            and (
                diff_eq.evidence_conflict
                or (
                    diff_eq.relation == "INCOMPARABLE"
                    and not (
                        diff_eq.forward_proved
                        or diff_eq.backward_proved
                        or diff_eq.separated_proved
                    )
                )
            )
        )

        # Gather findings belonging to this row, deduplicating & respecting Decision.dispositions.
        row_findings: list[Finding] = []
        suppressed_rules: list[str] = list(base_r.suppressed_rules) if base_r else []
        seen_sup: set[str] = set(suppressed_rules)
        row_v2_findings: list[FindingV2] = []
        scope_finding_eids: set[str] = {
            eid
            for tid in scope_tids
            for f2 in findings_by_tid.get(tid, [])
            for eid in f2.evidence_ids
        }
        for tid in scope_tids:
            for f2 in findings_by_tid.get(tid, []):
                if f2.finding_id in emitted_finding_ids:
                    continue
                is_scope, _, _, _ = _match_scope_unattributed(f2, checks_by_id, diags_by_check)
                if is_scope:
                    # Keep scope-level / unattributed findings out of concrete declaration rows.
                    continue
                emitted_finding_ids.add(f2.finding_id)
                row_v2_findings.append(f2)
                disp = disp_by_fid.get(f2.finding_id)
                if disp is not None and disp.action == DispositionAction.SUPPRESS:
                    if f2.rule_id not in seen_sup:
                        seen_sup.add(f2.rule_id)
                        suppressed_rules.append(f2.rule_id)
                    continue
                if disp is not None and disp.action == DispositionAction.DUPLICATE:
                    continue
                if f2.finding_id not in effective_set:
                    continue
                member_label: str | None = None
                if tref.kind == TargetKind.JOINT and len(f2.target_ids) == 1 and f2.target_ids[0] in (member_ids or []):
                    mt = targets_by_id.get(f2.target_ids[0])
                    member_label = mt.full_name if (mt and mt.full_name) else f2.target_ids[0]
                revoke_sep_cert = (
                    diff_cert_withheld
                    and f2.claim_kind == ClaimKind.SEPARATION
                    and any(t in attached_pair_ids for t in f2.target_ids)
                )
                row_findings.append(
                    _finding_v2_to_v1(
                        f2,
                        evidence_by_id,
                        checks_by_id,
                        allow_live_cert=allow_live_cert,
                        member_label=member_label,
                        revoke_cert=revoke_sep_cert,
                    )
                )

        llm_verdict = _derive_llm_verdict_from_v2(
            tref,
            tr,
            scope_checks,
            evidence_by_id,
            checks_by_id,
            targets_by_id,
            base_verdict=base_r.llm_verdict if base_r else None,
            allow_live_cert=allow_live_cert,
            member_ids=member_ids,
            finding_evidence_ids=scope_finding_eids,
        )

        decl_name = (
            base_r.decl_name
            if base_r is not None
            else (
                f"joint({', '.join(joint_roots)})"
                if tref.kind == TargetKind.JOINT and joint_roots
                else (tref.full_name or tref.path or tref.target_id)
            )
        )
        file_path = base_r.file_path if base_r is not None else (tref.path or "")
        lifecycle_stage: Literal["pre-proof", "post-proof"] = (
            base_r.lifecycle_stage if base_r is not None else "post-proof"
        )
        pretty_type = base_r.pretty_type if base_r is not None else (tref.full_name or decl_name)
        fingerprint = base_r.fingerprint if base_r is not None else tref.snapshot

        projected_results.append(
            DeclAuditResult(
                decl_name=decl_name,
                file_path=file_path,
                lifecycle_stage=lifecycle_stage,
                fingerprint=fingerprint,
                pretty_type=pretty_type,
                joint_roots=joint_roots,
                spec_source=(tr.spec_source if (tr and tr.spec_source is not None) else (base_r.spec_source if base_r else None)),
                spec_text=base_r.spec_text if base_r else None,
                blueprint_node_id=(
                    tr.blueprint_node_id
                    if (tr and tr.blueprint_node_id is not None)
                    else (base_r.blueprint_node_id if base_r else None)
                ),
                local_defs=list(base_r.local_defs) if base_r else [],
                review_cone=base_r.review_cone if base_r else None,
                probe_status=probe_status,
                incomplete_probes=inc_probes,
                dynamic_probes=dyn_summary,
                diff_equivalence=diff_eq,
                llm_verdict=llm_verdict,
                findings=row_findings,
                suppressed_rules=suppressed_rules,
            )
        )

    errors_out = _extract_incomplete_reasons(report)
    seen_errs = set(errors_out)
    # Preserve any descriptive errors from base_v1 without dropping v2 diagnostics.
    if base_v1 is not None:
        for e in base_v1.errors:
            clean = e.strip()
            if clean and clean not in seen_errs:
                seen_errs.add(clean)
                errors_out.append(clean)

    # Route scope-level / unattributed / orphan effective findings into dedicated scope rows
    # instead of borrowing the first declaration or a wrong file location.
    scope_buckets: dict[str, tuple[list[Finding], list[str]]] = {}
    for f in report.findings:
        if f.finding_id in emitted_finding_ids:
            continue
        disp = disp_by_fid.get(f.finding_id)
        if disp is not None and disp.action in {
            DispositionAction.SUPPRESS,
            DispositionAction.DUPLICATE,
        }:
            continue
        if f.finding_id not in effective_set:
            continue
        emitted_finding_ids.add(f.finding_id)
        _, scope_label, reason_code, diag_msg = _match_scope_unattributed(
            f, checks_by_id, diags_by_check
        )
        eff_scope = scope_label or (
            checks_by_id[f.check_id].check_kind
            if f.check_id in checks_by_id and checks_by_id[f.check_id].check_kind
            else f.layer.value
        )
        eff_reason = reason_code or "unscoped_finding"
        v1_f = _finding_v2_to_v1(
            f,
            evidence_by_id,
            checks_by_id,
            allow_live_cert=allow_live_cert,
            scope_unattributed=True,
            scope_label=eff_scope,
            unattributed_reason=eff_reason,
            diag_message=diag_msg,
        )
        bucket_findings, bucket_reasons = scope_buckets.setdefault(eff_scope, ([], []))
        bucket_findings.append(v1_f)
        if eff_reason not in bucket_reasons:
            bucket_reasons.append(eff_reason)

    for eff_scope in sorted(scope_buckets):
        bucket_findings, bucket_reasons = scope_buckets[eff_scope]
        reason_suffix = f" ({', '.join(bucket_reasons)})" if bucket_reasons else ""
        projected_results.append(
            DeclAuditResult(
                decl_name=f"<scope:{eff_scope}>",
                file_path="",
                lifecycle_stage="post-proof",
                fingerprint=report.run_id,
                pretty_type=f"scope:{eff_scope}{reason_suffix}",
                probe_status="skipped",
                findings=bucket_findings,
            )
        )

    target_label = (
        base_v1.target
        if base_v1 is not None
        else (
            f"git-diff:{report.provenance.git_base}"
            if report.provenance.git_base
            else (
                primary_targets[0].path
                if (primary_targets and primary_targets[0].path)
                else report.run_id
            )
        )
    )

    return AuditReport(
        tool="lean-faith",
        version=report.provenance.tool_version or __version__,
        lean_version=report.provenance.lean_version or (base_v1.lean_version if base_v1 else ""),
        target=target_label,
        results=projected_results,
        excluded_constants=list(report.excluded_constants),
        skipped_unchanged_decls=report.skipped_unchanged_decls,
        external_gate_notes=list(report.external_gate_notes),
        errors=errors_out,
    )


def project_legacy_v1_readonly(
    raw: AuditReport | dict[str, Any] | str | Path,
) -> AuditReport:
    """Load an old v1 report read-only, stripping certifications and marking ``legacy_unverified``.

    Never mutates the input object or file on disk and never re-grants proof verification.
    """
    if isinstance(raw, Path):
        data = json.loads(raw.read_text(encoding="utf-8"))
        rep = AuditReport.model_validate(data)
    elif isinstance(raw, str):
        rep = AuditReport.model_validate(json.loads(raw))
    elif isinstance(raw, dict):
        rep = AuditReport.model_validate(raw)
    else:
        rep = raw.model_copy(deep=True)

    new_results: list[DeclAuditResult] = []
    for r in rep.results:
        new_findings = [
            f.model_copy(
                update={
                    "machine_verified": False,
                    "title": _neutralize_certified_title(f.rule_id, f.title),
                }
            )
            for f in r.findings
        ]
        new_dw = (
            r.llm_verdict.diverging_witness.model_copy(
                update={
                    "kernel_verified": False,
                    "kernel_check_note": (
                        f"{LEGACY_UNVERIFIED_CODE}: historical witness not re-verified"
                    ),
                }
            )
            if r.llm_verdict.diverging_witness is not None
            else None
        )
        new_fix_eq = (
            _strip_equiv_cert(r.llm_verdict.fix_equivalence)
            if r.llm_verdict.fix_equivalence is not None
            else None
        )
        new_llm = r.llm_verdict.model_copy(
            update={"diverging_witness": new_dw, "fix_equivalence": new_fix_eq}
        )
        new_diff_eq = (
            _strip_equiv_cert(r.diff_equivalence)
            if r.diff_equivalence is not None
            else None
        )
        new_results.append(
            r.model_copy(
                update={
                    "findings": new_findings,
                    "llm_verdict": new_llm,
                    "diff_equivalence": new_diff_eq,
                }
            )
        )

    errors = list(rep.errors)
    tag = f"[{LEGACY_UNVERIFIED_CODE}] Historical v1 report loaded read-only; live proof certifications stripped."
    if not any(LEGACY_UNVERIFIED_CODE in e for e in errors):
        errors.append(tag)
    return rep.model_copy(update={"results": new_results, "errors": errors})


def import_v2_readonly(raw: str | bytes | Mapping[str, Any] | Path | AuditReportV2) -> AuditReportV2:
    """Strictly parse an external v2 report and strip all live ``verified`` certifications.

    Reuses A1's wire-key, duplicate-key, non-finite-number, version, and contract-error
    boundaries, downgrades every ``verified`` evidence record to ``unknown`` with a
    ``legacy_unverified`` diagnostic, drops unbacked ``LSG301``/``separation`` findings,
    always records ``legacy_unverified`` provenance even when zero ``verified`` items
    existed, recomputes ``Decision``, and validates under ``trust_mode="imported"``.
    """
    if isinstance(raw, AuditReportV2):
        parsed = raw.model_copy(deep=True)
    else:
        if isinstance(raw, Path):
            data = parse_json_no_duplicates(raw.read_text(encoding="utf-8"))
        elif isinstance(raw, (str, bytes)):
            data = parse_json_no_duplicates(raw)
        elif isinstance(raw, Mapping):
            try:
                serialized = json.dumps(dict(raw), ensure_ascii=False, allow_nan=False)
            except (TypeError, ValueError) as exc:
                raise ContractValidationError(
                    [
                        ContractValidationIssue(
                            field="$",
                            code="invalid_json",
                            message=f"AuditReportV2 mapping cannot be serialized as strict JSON: {exc}",
                        )
                    ]
                ) from exc
            data = parse_json_no_duplicates(serialized)
        else:
            raise ContractValidationError(
                [
                    ContractValidationIssue(
                        field="$",
                        code="invalid_type",
                        message=f"AuditReportV2 must be a JSON object or model, got {type(raw).__name__}",
                    )
                ]
            )

        if not isinstance(data, Mapping):
            raise ContractValidationError(
                [
                    ContractValidationIssue(
                        field="$",
                        code="invalid_type",
                        message=f"AuditReportV2 must be a JSON object, got {type(data).__name__}",
                    )
                ]
            )

        wire_issues = _check_wire_required_keys(data)
        if wire_issues:
            raise ContractValidationError(wire_issues)

        try:
            parsed = AuditReportV2.model_validate(data)
        except ValidationError as exc:
            issues = [
                ContractValidationIssue(
                    field=".".join(str(part) for part in err["loc"]) if err["loc"] else "$",
                    code=err["type"],
                    message=err["msg"],
                )
                for err in exc.errors()
            ]
            raise ContractValidationError(issues) from exc
        except ContractValidationError:
            raise
        except Exception as exc:
            raise ContractValidationError(
                [
                    ContractValidationIssue(
                        field="$",
                        code="schema_validation_failed",
                        message=str(exc),
                    )
                ]
            ) from exc

    stripped = strip_live_certifications(parsed)
    return _ensure_legacy_unverified_diagnostic(stripped)


def render(
    report: AuditReportV2,
    fmt: str = "v1",
    *,
    base_v1: AuditReport | None = None,
    blueprint_nodes: list[BlueprintNode] | None = None,
    imported: bool = False,
) -> str:
    """Render a sealed :class:`AuditReportV2` into the requested output format.

    Accepts ``v1``, ``json``, ``v2``, ``terminal``, ``markdown``, ``sarif``, ``html``,
    or ``blueprint``. Never mutates ``report`` or re-computes ``Decision``.
    """
    from io import StringIO

    from rich.console import Console

    from lean_faith.report import (
        render_blueprint_summary,
        render_html,
        render_markdown,
        render_sarif,
        render_terminal,
    )

    norm = fmt.strip().lower()
    if norm not in _ALL_FORMATS:
        raise ValueError(
            f"Unsupported render format {fmt!r}; expected one of {sorted(_ALL_FORMATS)}."
        )

    effective_v2 = (
        _ensure_legacy_unverified_diagnostic(strip_live_certifications(report))
        if imported
        else report
    )
    if norm == "v2":
        return dump_audit_report_v2(effective_v2)

    v1 = project_v1(effective_v2, base_v1=base_v1, imported=imported)
    if norm in _V1_FORMATS:
        return v1.model_dump_json(indent=2)
    if norm == "markdown":
        return render_markdown(v1, report_v2=effective_v2)
    if norm == "sarif":
        return render_sarif(v1, report_v2=effective_v2)
    if norm == "html":
        return render_html(v1, report_v2=effective_v2)
    if norm == "blueprint":
        return render_blueprint_summary(
            v1, blueprint_nodes=blueprint_nodes, report_v2=effective_v2
        )
    # terminal
    buf = StringIO()
    con = Console(file=buf, force_terminal=False, width=120)
    render_terminal(v1, console=con, report_v2=effective_v2)
    return buf.getvalue()
