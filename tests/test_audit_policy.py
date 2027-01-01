"""Comprehensive tests for A2: unified execution records, policy decision, external gates, and CLI exit."""

from __future__ import annotations

import json
import random
import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest
from test_result_contract import (
    _d,
    _make_provenance,
    build_bad_external_check_fixture,
    build_diff_pair_samples,
    build_fatal_failure_report,
    build_joint_second_member_candidate_fixture,
    build_minimal_complete_report,
    build_missing_required_check_fixture,
)
from typer.testing import CliRunner

from lean_faith import cli
from lean_faith.audit_policy import (
    STATIC_ONLY_LABEL,
    decide,
    decide_report,
    dedup_key,
    resolve_effective_policy,
    scope_display_label,
)
from lean_faith.audit_result import (
    AlignmentStatus,
    AuditFacts,
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckSpec,
    CheckStatus,
    Claim,
    ClaimKind,
    CompletenessStatus,
    ContractValidationError,
    Diagnostic,
    DiagnosticImpact,
    DispositionAction,
    EmptyReason,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    FindingV2,
    Location,
    ModelDetail,
    ModelStage,
    ModelVerdict,
    ObservationDetail,
    OnIncompletePolicy,
    Policy,
    ProofDetail,
    ProvenanceScope,
    Suppression,
    TargetResolution,
    TargetResolutionStatus,
    TargetResult,
    VerificationStatus,
    assert_valid_audit_report_v2,
    make_declaration_ref,
    make_joint_ref,
    strip_live_certifications,
    validate_and_freeze,
)
from lean_faith.config import ProjectConfig
from lean_faith.ecosystem import GateExecResult, GateScope, parse_gate
from lean_faith.ir import (
    NON_SUPPRESSIBLE_RULES,
    AstSignals,
    DeclIR,
    DynamicProbeSummary,
    Finding,
    LLMVerdict,
    ProbeOutput,
    SCIDimension,
    Severity,
)
from lean_faith.pipeline import AuditConfig, AuditRequest, audit_v2, audit_v2_with_v1, build_plan

# ---------------------------------------------------------------------------
# 1. Exact 13 contract scenarios × 5 thresholds × 3 incomplete policies = 195
# ---------------------------------------------------------------------------

THRESHOLDS: tuple[Severity | str, ...] = (
    "none",
    Severity.INFO,
    Severity.WARN,
    Severity.HIGH,
    Severity.CRITICAL,
)

INCOMPLETE_POLICIES: tuple[OnIncompletePolicy, ...] = (
    OnIncompletePolicy.AUTO,
    OnIncompletePolicy.FAIL,
    OnIncompletePolicy.ALLOW,
)

_SEV_RANK = {
    "info": 0,
    "warn": 1,
    "high": 2,
    "critical": 3,
}


def _expected_exit(
    state: str,
    max_sev: str | None,
    threshold: Severity | str,
    inc: OnIncompletePolicy,
) -> tuple[bool, int]:
    t_str = "none" if threshold == "none" else threshold.value
    hit = t_str != "none" and max_sev is not None and _SEV_RANK[max_sev] >= _SEV_RANK[t_str]
    block = inc == OnIncompletePolicy.FAIL or (inc == OnIncompletePolicy.AUTO and t_str != "none")
    if state == "fatal":
        return hit, 2
    if hit:
        return hit, 1
    if state == "incomplete" and block:
        return hit, 3
    return hit, 0


def _facts_from_report(rep: object) -> AuditFacts:
    payload = {k: getattr(rep, k) for k in AuditFacts.model_fields}
    return AuditFacts.model_validate(payload)


def _scene_01_02_verified_joint(*, cached: bool) -> AuditFacts:
    rep, _ = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.COMPLETED)
    facts = _facts_from_report(rep)
    if not cached:
        new_checks = [
            c.model_copy(
                update={
                    "execution_source": ExecutionSource.LIVE,
                    "attempts": 1,
                    "usage": None,
                }
            )
            if c.check_id == "chk_judge"
            else c
            for c in facts.checks
        ]
        return facts.model_copy(update={"checks": new_checks})
    return facts


def _scene_04_rejected_proof() -> AuditFacts:
    rep, cand = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.COMPLETED)
    facts = _facts_from_report(rep)
    member_b = next(t for t in facts.targets if t.full_name == "Joint.B")
    ev_rej = Evidence(
        id="ev_verify_b",
        check_id="chk_verify_b",
        target_ids=[member_b.target_id],
        kind=EvidenceKind.KERNEL,
        claim=Claim(
            kind=ClaimKind.NEGATION,
            statement="Candidate proof 1 = 1 rejected for ¬ Joint.B",
            subject_ids=[member_b.target_id],
        ),
        context_digest=_d("ctx_verify_b"),
        verification=VerificationStatus.REJECTED,
        detail=ProofDetail(
            candidate_digest=_d(f"cand_digest:{cand.candidate_id}"),
            obligation="¬ Joint.B",
            failure_code="defeq_mismatch",
        ),
    )
    new_evidence = [ev_rej if e.id == "ev_verify_b" else e for e in facts.evidence]
    new_findings = [f for f in facts.findings if f.rule_id != "LSG301"]
    new_results = [
        r.model_copy(update={"finding_ids": []}) if r.target_id == member_b.target_id else r
        for r in facts.results
    ]
    return facts.model_copy(
        update={
            "evidence": new_evidence,
            "findings": new_findings,
            "results": new_results,
            "errors": [],
        }
    )


def _scene_05_critical_plus_timeout() -> AuditFacts:
    facts = _scene_01_02_verified_joint(cached=False)
    member_a = next(t for t in facts.targets if t.full_name == "Joint.A")
    chk_to = CheckRun(
        check_id="chk_probe_timeout_a",
        check_kind="probe.dynamic",
        target_ids=[member_a.target_id],
        layer=CheckLayer.L2_PROBE,
        required=True,
        status=CheckStatus.INCOMPLETE,
        execution_source=ExecutionSource.LIVE,
        reason_code="timeout",
        reasons=["independent probe timed out"],
        attempts=1,
    )
    new_results = [
        r.model_copy(update={"check_ids": [*r.check_ids, chk_to.check_id]})
        if r.target_id == member_a.target_id
        else r
        for r in facts.results
    ]
    diag = Diagnostic(
        code="timeout",
        message="probe timed out",
        impact=DiagnosticImpact.INCOMPLETE,
        target_id=member_a.target_id,
        check_id=chk_to.check_id,
    )
    return facts.model_copy(
        update={
            "checks": [*facts.checks, chk_to],
            "results": new_results,
            "errors": [*facts.errors, diag],
        }
    )


def _scene_06_llm_empty_object() -> AuditFacts:
    tgt = make_declaration_ref(
        project="proj_s6",
        path="src/S6.lean",
        full_name="S6.thm",
        snapshot=_d("snap_s6"),
        type_digest=_d("type_s6"),
    )
    chk = CheckRun(
        check_id="chk_llm_s6",
        check_kind="llm.audit",
        target_ids=[tgt.target_id],
        layer=CheckLayer.L3_LLM,
        required=True,
        status=CheckStatus.ERROR,
        execution_source=ExecutionSource.LIVE,
        reason_code="empty_json_object",
        reasons=["model returned {} after retries exhausted"],
        attempts=3,
    )
    return AuditFacts(
        run_id="run_scene_06",
        provenance=_make_provenance(scope=ProvenanceScope.CONFIGURED),
        targets=[tgt],
        requested_targets=[
            TargetResolution(
                request_id="req_s6",
                requested_name="S6.thm",
                status=TargetResolutionStatus.RESOLVED,
                matched_ids=[tgt.target_id],
            )
        ],
        checks=[chk],
        results=[
            TargetResult(
                target_id=tgt.target_id,
                check_ids=[chk.check_id],
                alignment=AlignmentStatus.UNKNOWN,
            )
        ],
        errors=[
            Diagnostic(
                code="empty_json_object",
                message="model returned {} after retries exhausted",
                impact=DiagnosticImpact.INCOMPLETE,
                target_id=tgt.target_id,
                check_id=chk.check_id,
            )
        ],
    )


def _scene_07_joint_missing_member() -> AuditFacts:
    member_a = make_declaration_ref(
        project="proj_s7",
        path="src/S7.lean",
        full_name="S7.A",
        snapshot=_d("snap_s7a"),
        type_digest=_d("type_s7a"),
    )
    joint = make_joint_ref(
        project="proj_s7",
        request_ids=["req_a", "req_b"],
        members=[member_a],
        path="src/S7.lean",
        snapshot_complete=False,
    )
    chk = CheckRun(
        check_id="chk_static_s7a",
        check_kind="static.rules",
        target_ids=[member_a.target_id],
        layer=CheckLayer.L1_STATIC,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
    )
    return AuditFacts(
        run_id="run_scene_07",
        provenance=_make_provenance(scope=ProvenanceScope.CONFIGURED),
        targets=[member_a, joint],
        requested_targets=[
            TargetResolution(
                request_id="req_a",
                requested_name="S7.A",
                status=TargetResolutionStatus.RESOLVED,
                matched_ids=[member_a.target_id],
            ),
            TargetResolution(
                request_id="req_b",
                requested_name="S7.B",
                status=TargetResolutionStatus.MISSING,
                reason="Root declaration 'S7.B' not found",
            ),
        ],
        checks=[chk],
        results=[
            TargetResult(target_id=member_a.target_id, check_ids=[chk.check_id], alignment=AlignmentStatus.NOT_REQUESTED),
            TargetResult(target_id=joint.target_id, alignment=AlignmentStatus.NOT_REQUESTED),
        ],
        errors=[
            Diagnostic(
                code="missing_joint_root",
                message="Joint root missing member S7.B",
                impact=DiagnosticImpact.INCOMPLETE,
                target_id=joint.target_id,
            )
        ],
    )


def _scene_09_diff_no_changes() -> AuditFacts:
    return AuditFacts(
        run_id="run_scene_09",
        provenance=_make_provenance(
            scope=ProvenanceScope.CONFIGURED,
            git_base="origin/main",
            merge_base="abc123",
            head="abc123",
        ),
        empty_reason=EmptyReason.NO_CHANGES,
    )


def _scene_11_abstained() -> AuditFacts:
    tgt = make_declaration_ref(
        project="proj_s11",
        path="src/S11.lean",
        full_name="S11.thm",
        snapshot=_d("snap_s11"),
        type_digest=_d("type_s11"),
    )
    ev = Evidence(
        id="ev_s11_abs",
        check_id="chk_llm_s11",
        target_ids=[tgt.target_id],
        kind=EvidenceKind.MODEL,
        claim=Claim(
            kind=ClaimKind.ALIGNMENT,
            statement="Ambiguous informal spec; model abstained",
            subject_ids=[tgt.target_id],
        ),
        context_digest=_d("ctx_s11"),
        verification=VerificationStatus.UNVERIFIED,
        detail=ModelDetail(
            stage=ModelStage.JUDGE,
            verdict=ModelVerdict.UNDECIDABLE,
            request_digest=_d("req_s11"),
            candidate_ids=[],
        ),
    )
    f_304 = FindingV2(
        finding_id="f_lsg304_s11",
        check_id="chk_llm_s11",
        target_ids=[tgt.target_id],
        rule_id="LSG304",
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-Undecidable",
        layer=CheckLayer.L3_LLM,
        claim_kind=ClaimKind.ALIGNMENT,
        evidence_ids=[ev.id],
        severity=Severity.INFO,
        title="Model abstained",
        detail="Insufficient informal spec clarity.",
    )
    chk = CheckRun(
        check_id="chk_llm_s11",
        check_kind="llm.audit",
        target_ids=[tgt.target_id],
        layer=CheckLayer.L3_LLM,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
        evidence_ids=[ev.id],
    )
    return AuditFacts(
        run_id="run_scene_11",
        provenance=_make_provenance(scope=ProvenanceScope.CONFIGURED),
        targets=[tgt],
        requested_targets=[
            TargetResolution(
                request_id="req_s11",
                requested_name="S11.thm",
                status=TargetResolutionStatus.RESOLVED,
                matched_ids=[tgt.target_id],
            )
        ],
        checks=[chk],
        evidence=[ev],
        findings=[f_304],
        results=[
            TargetResult(
                target_id=tgt.target_id,
                check_ids=[chk.check_id],
                finding_ids=[f_304.finding_id],
                alignment=AlignmentStatus.ABSTAINED,
            )
        ],
    )


def _build_13_contract_scenarios() -> list[tuple[str, AuditFacts, str, str | None, str | None]]:
    """Return (label, facts, expected_completeness, expected_max_severity, expected_scope_label)."""
    s1 = _scene_01_02_verified_joint(cached=False)
    s2 = _scene_01_02_verified_joint(cached=True)
    s3_rep, _ = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.INCOMPLETE)
    s4 = _scene_04_rejected_proof()
    s5 = _scene_05_critical_plus_timeout()
    s6 = _scene_06_llm_empty_object()
    s7 = _scene_07_joint_missing_member()
    s8_raw = _facts_from_report(build_fatal_failure_report())
    s8_clean = s8_raw.model_copy(
        update={
            "findings": [],
            "evidence": [],
            "checks": [c.model_copy(update={"evidence_ids": []}) for c in s8_raw.checks],
            "results": [r.model_copy(update={"finding_ids": []}) for r in s8_raw.results],
        }
    )
    s9 = _scene_09_diff_no_changes()
    s10_raw = _facts_from_report(build_minimal_complete_report())
    s10_static = s10_raw.model_copy(
        update={"provenance": s10_raw.provenance.model_copy(update={"scope": ProvenanceScope.STATIC_ONLY})}
    )
    s11 = _scene_11_abstained()
    s12_struct, _ = build_diff_pair_samples()
    s12_raw = _facts_from_report(s12_struct)
    s12_crit = s12_raw.model_copy(
        update={
            "findings": [
                f.model_copy(update={"severity": Severity.CRITICAL})
                for f in s12_raw.findings
            ]
        }
    )
    s13_rep = build_bad_external_check_fixture()

    return [
        ("01_first_run_member_b_verified", s1, "complete", "critical", None),
        ("02_cache_hit_member_b_reverified", s2, "complete", "critical", None),
        ("03_cache_hit_member_b_timeout", _facts_from_report(s3_rep), "incomplete", "high", None),
        ("04_unrelated_proof_rejected", s4, "complete", "high", None),
        ("05_critical_and_timeout_coexist", s5, "incomplete", "critical", None),
        ("06_model_empty_object_error", s6, "incomplete", None, None),
        ("07_joint_missing_member", s7, "incomplete", None, None),
        ("08_git_base_invalid_fatal", s8_clean, "fatal", None, None),
        ("09_git_diff_no_changes", s9, "no_changes", None, None),
        ("10_static_only_clean", s10_static, "complete", None, STATIC_ONLY_LABEL),
        ("11_model_abstained_lsg304", s11, "complete", "info", None),
        ("12_diff_structural_lsg207_observed", s12_crit, "complete", "critical", None),
        ("13_external_corrupt_json", _facts_from_report(s13_rep), "incomplete", None, None),
    ]


@pytest.mark.parametrize("scene", _build_13_contract_scenarios(), ids=lambda s: s[0])
@pytest.mark.parametrize("threshold", THRESHOLDS, ids=lambda t: "none" if t == "none" else t.value)
@pytest.mark.parametrize("inc_policy", INCOMPLETE_POLICIES, ids=lambda p: p.value)
def test_195_matrix_contract_scenarios(
    scene: tuple[str, AuditFacts, str, str | None, str | None],
    threshold: Severity | str,
    inc_policy: OnIncompletePolicy,
) -> None:
    label, facts, exp_state, exp_max, exp_scope = scene
    policy = Policy(fail_on=threshold, on_incomplete=inc_policy, strict=False, allow_empty=False, version="1.0")
    rep = decide_report(facts, policy)
    assert_valid_audit_report_v2(rep)

    exp_hit, exp_exit = _expected_exit(exp_state, exp_max, threshold, inc_policy)
    assert rep.decision.completeness.value == exp_state, label
    assert (rep.decision.max_severity.value if rep.decision.max_severity else None) == exp_max, label
    assert rep.decision.threshold_hit is exp_hit, label
    assert rep.decision.exit_code == exp_exit, label
    assert scope_display_label(facts) == exp_scope, label
    assert len(rep.findings) == len(facts.findings)
    if label == "11_model_abstained_lsg304":
        assert rep.results[0].alignment == AlignmentStatus.ABSTAINED
    if label == "02_cache_hit_member_b_reverified":
        llm_chk = next(c for c in rep.checks if c.check_id == "chk_judge")
        assert llm_chk.execution_source == ExecutionSource.CACHE
        assert llm_chk.attempts == 0


# ---------------------------------------------------------------------------
# 2. Policy defaults, precedence, suppressions, dedup, and invariance
# ---------------------------------------------------------------------------


def test_policy_defaults_and_allowed_empty_guard() -> None:
    p_audit = resolve_effective_policy(command="audit")
    assert p_audit.fail_on == "none"
    assert p_audit.on_incomplete == OnIncompletePolicy.AUTO

    p_diff = resolve_effective_policy(command="diff")
    assert p_diff.fail_on == Severity.CRITICAL
    assert p_diff.on_incomplete == OnIncompletePolicy.AUTO

    inc_facts = _scene_06_llm_empty_object()
    assert decide(inc_facts, p_audit).exit_code == 0
    assert decide(inc_facts, p_diff).exit_code == 3
    assert decide(
        inc_facts,
        resolve_effective_policy(command="audit", fail_on="none", fail_on_incomplete=True),
    ).exit_code == 3

    empty_facts = AuditFacts(
        run_id="run_allow_empty",
        provenance=_make_provenance(),
        empty_reason=EmptyReason.ALLOWED_EMPTY,
    )
    with pytest.raises(ContractValidationError):
        decide(empty_facts, Policy(fail_on="none", on_incomplete=OnIncompletePolicy.AUTO, strict=False, allow_empty=False, version="1.0"))
    dec_ok = decide(empty_facts, Policy(fail_on="none", on_incomplete=OnIncompletePolicy.AUTO, strict=False, allow_empty=True, version="1.0"))
    assert dec_ok.completeness == CompletenessStatus.COMPLETE
    assert dec_ok.exit_code == 0


def test_disabled_not_applicable_and_optional_gate_failure() -> None:
    tgt = make_declaration_ref(
        project="proj_opt",
        path="src/Opt.lean",
        full_name="Opt.thm",
        snapshot=_d("snap_opt"),
        type_digest=_d("type_opt"),
    )
    chk_ids = ["c_static", "c_dis", "c_na", "c_ext_opt"]
    facts = AuditFacts(
        run_id="run_opt",
        provenance=_make_provenance(scope=ProvenanceScope.CONFIGURED),
        targets=[tgt],
        requested_targets=[
            TargetResolution(
                request_id="req_opt",
                requested_name="Opt.thm",
                status=TargetResolutionStatus.RESOLVED,
                matched_ids=[tgt.target_id],
            )
        ],
        checks=[
            CheckRun(check_id="c_static", check_kind="static.rules", target_ids=[tgt.target_id], layer=CheckLayer.L1_STATIC, required=True, status=CheckStatus.COMPLETED, execution_source=ExecutionSource.LIVE, attempts=1),
            CheckRun(check_id="c_dis", check_kind="llm.audit", target_ids=[tgt.target_id], layer=CheckLayer.L3_LLM, required=False, status=CheckStatus.DISABLED, execution_source=ExecutionSource.NONE, reason_code="disabled", reasons=["disabled"]),
            CheckRun(check_id="c_na", check_kind="diff.equiv", target_ids=[tgt.target_id], layer=CheckLayer.L2_PROBE, required=False, status=CheckStatus.NOT_APPLICABLE, execution_source=ExecutionSource.NONE, reason_code="not_applicable", reasons=["not diff mode"]),
            CheckRun(check_id="c_ext_opt", check_kind="external.axiom_audit", target_ids=[tgt.target_id], layer=CheckLayer.EXTERNAL, required=False, status=CheckStatus.ERROR, execution_source=ExecutionSource.LIVE, reason_code="corrupt_json", reasons=["bad json"], attempts=1),
        ],
        results=[TargetResult(target_id=tgt.target_id, check_ids=chk_ids, alignment=AlignmentStatus.NOT_REQUESTED)],
    )
    dec = decide(facts, Policy(fail_on=Severity.HIGH, on_incomplete=OnIncompletePolicy.FAIL, strict=False, allow_empty=False, version="1.0"))
    assert dec.completeness == CompletenessStatus.COMPLETE
    assert dec.exit_code == 0


def test_non_suppressible_rules_and_strict_suppression_denial() -> None:
    tgt = make_declaration_ref(
        project="proj_sup",
        path="src/Sup.lean",
        full_name="Sup.thm",
        snapshot=_d("snap_sup"),
        type_digest=_d("type_sup"),
    )
    ev_list: list[Evidence] = []
    fnd_list: list[FindingV2] = []
    sups: list[Suppression] = []
    for rid in sorted(NON_SUPPRESSIBLE_RULES):
        eid = f"ev_{rid}"
        ev_list.append(
            Evidence(
                id=eid,
                check_id="c_st",
                target_ids=[tgt.target_id],
                kind=EvidenceKind.RULE,
                claim=Claim(kind=ClaimKind.OBSERVED_FACT, statement=f"triggered {rid}", subject_ids=[tgt.target_id]),
                context_digest=_d("ctx_sup"),
                verification=VerificationStatus.OBSERVED,
                detail=ObservationDetail(predicate=rid, version="1.0", location=None, input_digest=_d(f"in_{rid}")),
            )
        )
        fnd_list.append(
            FindingV2(
                finding_id=f"f_{rid}",
                check_id="c_st",
                target_ids=[tgt.target_id],
                rule_id=rid,
                sci_dimension=SCIDimension.HYGIENE,
                sci_category="H-NonSuppressible",
                layer=CheckLayer.L1_STATIC,
                claim_kind=ClaimKind.OBSERVED_FACT,
                evidence_ids=[eid],
                severity=Severity.CRITICAL,
                title=rid,
                detail=rid,
            )
        )
        sups.append(Suppression(target_id=tgt.target_id, rule_id=rid, source="repo", reason="attempt ignore"))

    ev_list.append(
        Evidence(
            id="ev_LSG001",
            check_id="c_st",
            target_ids=[tgt.target_id],
            kind=EvidenceKind.RULE,
            claim=Claim(kind=ClaimKind.RISK, statement="LSG001", subject_ids=[tgt.target_id]),
            context_digest=_d("ctx_sup"),
            verification=VerificationStatus.UNVERIFIED,
            detail=ObservationDetail(predicate="LSG001", version="1.0", location=None, input_digest=_d("in_001")),
        )
    )
    fnd_list.append(
        FindingV2(
            finding_id="f_LSG001",
            check_id="c_st",
            target_ids=[tgt.target_id],
            rule_id="LSG001",
            sci_dimension=SCIDimension.SEMANTIC,
            sci_category="S-Risk",
            layer=CheckLayer.L1_STATIC,
            claim_kind=ClaimKind.RISK,
            evidence_ids=["ev_LSG001"],
            severity=Severity.WARN,
            title="LSG001",
            detail="LSG001",
        )
    )
    sups.append(Suppression(target_id=tgt.target_id, rule_id="LSG001", source="inline", reason="ok when not strict"))

    facts = AuditFacts(
        run_id="run_sup",
        provenance=_make_provenance(),
        targets=[tgt],
        requested_targets=[TargetResolution(request_id="req_sup", requested_name="Sup.thm", status=TargetResolutionStatus.RESOLVED, matched_ids=[tgt.target_id])],
        checks=[CheckRun(check_id="c_st", check_kind="static.rules", target_ids=[tgt.target_id], layer=CheckLayer.L1_STATIC, required=True, status=CheckStatus.COMPLETED, execution_source=ExecutionSource.LIVE, attempts=1, evidence_ids=[e.id for e in ev_list])],
        evidence=ev_list,
        findings=fnd_list,
        results=[TargetResult(target_id=tgt.target_id, check_ids=["c_st"], finding_ids=[f.finding_id for f in fnd_list], alignment=AlignmentStatus.NOT_REQUESTED)],
    )

    rep_norm = decide_report(facts, Policy(fail_on=Severity.WARN, on_incomplete=OnIncompletePolicy.AUTO, strict=False, allow_empty=False, suppressions=sups, version="1.0"))
    disp_norm = {d.finding_id: d.action for d in rep_norm.decision.dispositions}
    for rid in NON_SUPPRESSIBLE_RULES:
        assert disp_norm[f"f_{rid}"] == DispositionAction.DENY_SUPPRESSION
    assert disp_norm["f_LSG001"] == DispositionAction.SUPPRESS
    assert len(rep_norm.findings) == len(fnd_list)

    rep_strict = decide_report(facts, Policy(fail_on=Severity.WARN, on_incomplete=OnIncompletePolicy.AUTO, strict=True, allow_empty=False, suppressions=sups, version="1.0"))
    disp_strict = {d.finding_id: d.action for d in rep_strict.decision.dispositions}
    assert disp_strict["f_LSG001"] == DispositionAction.DENY_SUPPRESSION
    assert all(f.severity == Severity.CRITICAL for f in rep_strict.findings if f.rule_id in NON_SUPPRESSIBLE_RULES)


def test_dedup_distinct_locations_and_input_order_invariance() -> None:
    tgt = make_declaration_ref(
        project="proj_dedup",
        path="src/D.lean",
        full_name="D.thm",
        snapshot=_d("snap_d"),
        type_digest=_d("type_d"),
    )
    ev1 = Evidence(id="ev_1", check_id="c1", target_ids=[tgt.target_id], kind=EvidenceKind.RULE, claim=Claim(kind=ClaimKind.RISK, statement="a", subject_ids=[tgt.target_id]), context_digest=_d("c"), verification=VerificationStatus.UNVERIFIED, detail=ObservationDetail(predicate="LSG001", version="1.0", location=Location(path="src/D.lean", line=10, column=1), input_digest=_d("i1")))
    ev2 = Evidence(id="ev_2", check_id="c1", target_ids=[tgt.target_id], kind=EvidenceKind.RULE, claim=Claim(kind=ClaimKind.RISK, statement="b", subject_ids=[tgt.target_id]), context_digest=_d("c"), verification=VerificationStatus.UNVERIFIED, detail=ObservationDetail(predicate="LSG001", version="1.0", location=Location(path="src/D.lean", line=20, column=1), input_digest=_d("i2")))
    f_dup_lo = FindingV2(finding_id="f_b", check_id="c1", target_ids=[tgt.target_id], rule_id="LSG001", sci_dimension=SCIDimension.SEMANTIC, sci_category="S", layer=CheckLayer.L1_STATIC, claim_kind=ClaimKind.RISK, evidence_ids=["ev_1"], severity=Severity.WARN, title="lo", detail="lo", location=Location(path="src/D.lean", line=10, column=1))
    f_dup_hi = FindingV2(finding_id="f_a", check_id="c1", target_ids=[tgt.target_id], rule_id="LSG001", sci_dimension=SCIDimension.SEMANTIC, sci_category="S", layer=CheckLayer.L1_STATIC, claim_kind=ClaimKind.RISK, evidence_ids=["ev_1"], severity=Severity.HIGH, title="hi", detail="hi", location=Location(path="src/D.lean", line=10, column=1))
    f_other_loc = FindingV2(finding_id="f_c", check_id="c1", target_ids=[tgt.target_id], rule_id="LSG001", sci_dimension=SCIDimension.SEMANTIC, sci_category="S", layer=CheckLayer.L1_STATIC, claim_kind=ClaimKind.RISK, evidence_ids=["ev_2"], severity=Severity.WARN, title="loc2", detail="loc2", location=Location(path="src/D.lean", line=20, column=1))

    assert dedup_key(f_dup_lo) == dedup_key(f_dup_hi)
    assert dedup_key(f_dup_lo) != dedup_key(f_other_loc)

    base_facts = AuditFacts(
        run_id="run_dd",
        provenance=_make_provenance(),
        targets=[tgt],
        requested_targets=[TargetResolution(request_id="r", requested_name="D.thm", status=TargetResolutionStatus.RESOLVED, matched_ids=[tgt.target_id])],
        checks=[CheckRun(check_id="c1", check_kind="static.rules", target_ids=[tgt.target_id], layer=CheckLayer.L1_STATIC, required=True, status=CheckStatus.COMPLETED, execution_source=ExecutionSource.LIVE, attempts=1, evidence_ids=["ev_1", "ev_2"])],
        evidence=[ev1, ev2],
        findings=[f_dup_lo, f_dup_hi, f_other_loc],
        results=[TargetResult(target_id=tgt.target_id, check_ids=["c1"], finding_ids=["f_b", "f_a", "f_c"], alignment=AlignmentStatus.NOT_REQUESTED)],
    )
    pol = Policy(fail_on=Severity.WARN, on_incomplete=OnIncompletePolicy.AUTO, strict=False, allow_empty=False, version="1.0")
    ref_dec = decide(base_facts, pol)
    by_id = {d.finding_id: d.action for d in ref_dec.dispositions}
    assert by_id["f_a"] == DispositionAction.KEEP
    assert by_id["f_b"] == DispositionAction.DUPLICATE
    assert by_id["f_c"] == DispositionAction.KEEP
    assert ref_dec.max_severity == Severity.HIGH

    rng = random.Random(42)
    for _ in range(10):
        f_perm = list(base_facts.findings)
        e_perm = list(base_facts.evidence)
        rng.shuffle(f_perm)
        rng.shuffle(e_perm)
        perm_facts = base_facts.model_copy(update={"findings": f_perm, "evidence": e_perm})
        assert decide(perm_facts, pol) == ref_dec


def test_validate_and_freeze_missing_and_unplanned_checks() -> None:
    spec, empty_batch, _ = build_missing_required_check_fixture()
    tgt = make_declaration_ref(
        project="proj_vf",
        path="src/VF.lean",
        full_name="VF.thm",
        snapshot=_d("snap_vf"),
        type_digest=_d("type_vf"),
    )
    spec_local = spec.model_copy(update={"target_ids": [tgt.target_id]})
    frozen = validate_and_freeze(
        [spec_local],
        [empty_batch],
        [TargetResolution(request_id="r", requested_name="VF.thm", status=TargetResolutionStatus.RESOLVED, matched_ids=[tgt.target_id])],
        run_id="run_vf",
        provenance=_make_provenance(scope=ProvenanceScope.CONFIGURED),
        targets=[tgt],
        results=[TargetResult(target_id=tgt.target_id, alignment=AlignmentStatus.NOT_REQUESTED)],
    )
    assert len(frozen.checks) == 1
    assert frozen.checks[0].status == CheckStatus.INCOMPLETE
    assert frozen.checks[0].reason_code == "missing_result"

    opt_spec = spec_local.model_copy(update={"required": False})
    frozen_opt = validate_and_freeze(
        [opt_spec],
        [empty_batch],
        [TargetResolution(request_id="r", requested_name="VF.thm", status=TargetResolutionStatus.RESOLVED, matched_ids=[tgt.target_id])],
        run_id="run_vf_opt",
        provenance=_make_provenance(scope=ProvenanceScope.CONFIGURED),
        targets=[tgt],
        results=[TargetResult(target_id=tgt.target_id, alignment=AlignmentStatus.NOT_REQUESTED)],
    )
    assert decide(frozen_opt, Policy(fail_on=Severity.HIGH, on_incomplete=OnIncompletePolicy.AUTO, strict=False, allow_empty=False, version="1.0")).completeness == CompletenessStatus.COMPLETE

    unplanned = CheckBatch(
        checks=[
            CheckRun(check_id="chk_unplanned", check_kind="static.rules", target_ids=[tgt.target_id], layer=CheckLayer.L1_STATIC, required=True, status=CheckStatus.COMPLETED, execution_source=ExecutionSource.LIVE, attempts=1)
        ]
    )
    with pytest.raises(ContractValidationError) as exc_info:
        validate_and_freeze(
            [spec_local],
            [unplanned],
            [],
            run_id="run_bad",
            provenance=_make_provenance(),
            targets=[tgt],
        )
    assert any(i.code == "unplanned_check" for i in exc_info.value.issues)


# ---------------------------------------------------------------------------
# 3. External gate parser matrix
# ---------------------------------------------------------------------------


def test_parse_gate_matrix_and_ambiguous_attribution() -> None:
    t1 = make_declaration_ref(project="p", path="src/A.lean", full_name="Ns1.foo", snapshot=_d("s1"), type_digest=_d("t1"))
    t2 = make_declaration_ref(project="p", path="src/B.lean", full_name="Ns2.foo", snapshot=_d("s2"), type_digest=_d("t2"))

    def _scope(**kw: object) -> GateScope:
        base = {
            "check_id": "chk_ext",
            "check_kind": "external.axiom_audit",
            "tool": "axiom-audit",
            "target_ids": [t1.target_id, t2.target_id],
            "required": True,
            "targets": [t1, t2],
        }
        base.update(kw)
        return GateScope(**base)  # type: ignore[arg-type]

    assert parse_gate(0, "[]", _scope()).checks[0].status == CheckStatus.COMPLETED
    assert parse_gate(1, "[]", _scope()).checks[0].status == CheckStatus.ERROR
    assert parse_gate(0, "", _scope()).checks[0].status == CheckStatus.INCOMPLETE
    assert parse_gate(0, "{broken", _scope()).checks[0].status in (CheckStatus.ERROR, CheckStatus.INCOMPLETE)
    assert parse_gate(0, '{"results": [], "results": []}', _scope()).checks[0].status in (CheckStatus.ERROR, CheckStatus.INCOMPLETE)
    assert parse_gate(0, '{"unexpected": 123}', _scope()).checks[0].status in (CheckStatus.ERROR, CheckStatus.INCOMPLETE)

    partial_payload = json.dumps([
        {"declaration": "Ns1.foo", "disallowed_axioms": ["badAx"]},
        {"declaration": 999, "disallowed_axioms": "bad"},
    ])
    b_partial = parse_gate(0, partial_payload, _scope())
    assert b_partial.checks[0].status == CheckStatus.INCOMPLETE
    assert len(b_partial.findings) == 1
    assert b_partial.findings[0].target_ids == [t1.target_id]

    assert parse_gate(None, None, _scope(tool_missing=True)).checks[0].status == CheckStatus.INCOMPLETE
    assert parse_gate(None, None, _scope(timed_out=True)).checks[0].status == CheckStatus.INCOMPLETE
    assert parse_gate(None, None, _scope(run_error="boom")).checks[0].status == CheckStatus.ERROR

    assert parse_gate(0, "ok", _scope(check_kind="external.comparator", tool="comparator")).checks[0].status == CheckStatus.COMPLETED
    assert len(parse_gate(1, "mismatch", _scope(check_kind="external.comparator", tool="comparator")).findings) == 1

    b_amb = parse_gate(0, json.dumps([{"declaration": "foo", "disallowed_axioms": ["badAx"]}]), _scope())
    assert b_amb.findings[0].target_ids == [t1.target_id, t2.target_id]
    assert any(d.code == "external_ambiguous_target" for d in b_amb.errors)

    b_unm = parse_gate(0, json.dumps([{"declaration": "Ghost.bar", "disallowed_axioms": ["badAx"]}]), _scope())
    assert b_unm.findings[0].target_ids == [t1.target_id, t2.target_id]
    assert any(d.code == "external_unmatched_target" for d in b_unm.errors)


# ---------------------------------------------------------------------------
# 4. Real entrypoints (`audit_v2`, `build_plan`, strip projection, CLI order)
# ---------------------------------------------------------------------------


def _mk_decl(name: str, *, uses_sorry: bool = False) -> DeclIR:
    return DeclIR(
        declName=name,
        kind="theorem",
        prettyType="∀ n : Nat, n = n",
        probeType="∀ n : Nat, n = n",
        explicitTypeExcerpt="∀ n : Nat, n = n",
        usesSorry=uses_sorry,
        astSignals=AstSignals(),
    )


@pytest.mark.slow
def test_real_audit_v2_single_file_joint_dir_diff_and_lsg301_guard(tmp_path: Path) -> None:
    lean_file = tmp_path / "Sample.lean"
    lean_file.write_text("theorem t1 : True := trivial\n", encoding="utf-8")

    probe_ok = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("t1")])
    with patch("lean_faith.pipeline.extract_file_ir", return_value=probe_ok):
        rep_static = audit_v2(
            AuditRequest(target=lean_file, config=AuditConfig(run_probes=False, run_llm=False)),
            resolve_effective_policy(command="audit", fail_on=Severity.HIGH),
        )
    assert_valid_audit_report_v2(rep_static)
    assert scope_display_label(_facts_from_report(rep_static)) == STATIC_ONLY_LABEL
    assert rep_static.decision.exit_code == 0

    probe_empty = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[])
    with patch("lean_faith.pipeline.extract_file_ir", return_value=probe_empty):
        rep_missing_decl = audit_v2(
            AuditRequest(target=lean_file, config=AuditConfig(decl_name="NoSuch", run_probes=False)),
            resolve_effective_policy(command="audit"),
        )
    assert rep_missing_decl.decision.exit_code == 2

    fake_301 = Finding(
        rule_id="LSG301",
        layer="L3-llm",
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-CounterexampleVerified",
        title="legacy 301",
        detail="no live receipt",
        evidence="witness",
        machine_verified=True,
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe_ok),
        patch(
            "lean_faith.pipeline.run_llm_audit",
            return_value=(LLMVerdict(ran=True, verdict="MISFORMALIZED", summary="bad"), [fake_301]),
        ),
    ):
        rep_301 = audit_v2(
            AuditRequest(target=lean_file, config=AuditConfig(run_probes=False, run_llm=True, use_cache=False)),
            resolve_effective_policy(command="audit", fail_on=Severity.HIGH),
        )
    assert_valid_audit_report_v2(rep_301)
    assert all(f.rule_id != "LSG301" for f in rep_301.findings)
    assert any(f.rule_id == "LSG302" for f in rep_301.findings)
    assert any(d.code == "unverified_lsg301_downgraded" for d in rep_301.errors)
    assert all(ev.verification != VerificationStatus.VERIFIED for ev in rep_301.evidence)

    with patch("lean_faith.pipeline.extract_file_ir", return_value=probe_ok):
        rep_joint_auto = audit_v2(
            AuditRequest(target=lean_file, config=AuditConfig(roots=["t1", "missing_t2"], run_probes=False)),
            resolve_effective_policy(command="audit"),
        )
        rep_joint_strict = audit_v2(
            AuditRequest(target=lean_file, config=AuditConfig(roots=["t1", "missing_t2"], run_probes=False)),
            resolve_effective_policy(command="diff"),
        )
    assert rep_joint_auto.decision.completeness == CompletenessStatus.INCOMPLETE
    assert rep_joint_auto.decision.exit_code == 0
    assert rep_joint_strict.decision.exit_code == 3

    corrupt_gate = GateExecResult(
        tool="axiom-audit",
        exit_code=0,
        payload="{corrupt",
        note="corrupt",
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe_ok),
        patch("lean_faith.pipeline.run_axiom_audit_gate_result", return_value=corrupt_gate),
    ):
        rep_ext = audit_v2(
            AuditRequest(target=lean_file, config=AuditConfig(run_probes=False, with_axiom_audit=True)),
            resolve_effective_policy(command="diff"),
        )
    assert rep_ext.decision.completeness == CompletenessStatus.INCOMPLETE
    assert rep_ext.decision.exit_code == 3

    empty_dir = tmp_path / "empty_dir"
    empty_dir.mkdir()
    assert audit_v2(AuditRequest(target=empty_dir), resolve_effective_policy(allow_empty=False)).decision.exit_code == 2
    rep_allowed = audit_v2(
        AuditRequest(target=empty_dir, config=AuditConfig(allow_empty=True)),
        resolve_effective_policy(allow_empty=True),
    )
    assert rep_allowed.decision.completeness == CompletenessStatus.COMPLETE
    assert rep_allowed.empty_reason == EmptyReason.ALLOWED_EMPTY
    assert rep_allowed.decision.exit_code == 0

    excl_dir = tmp_path / "excl_dir"
    excl_dir.mkdir()
    (excl_dir / "Only.lean").write_text("theorem x : True := trivial\n", encoding="utf-8")
    (excl_dir / "lean-faith.toml").write_text('[paths]\nexclude = ["*.lean"]\n', encoding="utf-8")
    rep_excl = audit_v2(AuditRequest(target=excl_dir), resolve_effective_policy(allow_empty=True))
    assert rep_excl.decision.exit_code == 2

    tgt = make_declaration_ref(project="p", path="Sample.lean", full_name="t1", snapshot=_d("s"), type_digest=_d("t"))
    plan = build_plan(
        AuditConfig(run_probes=True, run_llm=True, with_axiom_audit=True),
        [tgt],
        external_scope_ids=[tgt.target_id],
    )
    assert {sp.check_kind for sp in plan} == {"static.rules", "probe.dynamic", "llm.audit", "external.axiom_audit"}


@pytest.mark.slow
def test_real_audit_v2_git_diff_invalid_base_and_no_changes(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init"], cwd=str(repo), check=True, capture_output=True)
    subprocess.run(["git", "config", "user.email", "t@example.com"], cwd=str(repo), check=True, capture_output=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=str(repo), check=True, capture_output=True)
    (repo / "A.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
    subprocess.run(["git", "add", "."], cwd=str(repo), check=True, capture_output=True)
    subprocess.run(["git", "commit", "-m", "init"], cwd=str(repo), check=True, capture_output=True)

    rep_bad = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="refs/heads/does-not-exist", repo_dir=repo),
        resolve_effective_policy(command="diff"),
    )
    assert rep_bad.decision.completeness == CompletenessStatus.FATAL
    assert rep_bad.decision.exit_code == 2

    rep_nc = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="HEAD", repo_dir=repo),
        resolve_effective_policy(command="diff"),
    )
    assert rep_nc.decision.completeness == CompletenessStatus.NO_CHANGES
    assert rep_nc.decision.exit_code == 0


def test_strip_live_certifications_consistency() -> None:
    facts = _scene_01_02_verified_joint(cached=False)
    rep = decide_report(facts, Policy(fail_on=Severity.CRITICAL, on_incomplete=OnIncompletePolicy.AUTO, strict=False, allow_empty=False, version="1.0"))
    stripped = strip_live_certifications(rep)
    assert_valid_audit_report_v2(stripped)
    assert stripped.decision.completeness == CompletenessStatus.INCOMPLETE


def test_cli_computes_decision_before_write_outputs_and_exits_with_it(tmp_path: Path) -> None:
    lean_file = tmp_path / "Cli.lean"
    lean_file.write_text("theorem t1 : True := trivial\n", encoding="utf-8")
    probe_ok = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("t1")])
    probe_inc = (
        DynamicProbeSummary(
            ran=True,
            probe_status="incomplete",
            incomplete_probes=["vacuity"],
            incomplete_reasons=["timed out"],
        ),
        [],
    )

    events: list[str] = []
    real_audit_v2_with_v1 = cli.audit_v2_with_v1

    def _spy_audit_v2_with_v1(req: AuditRequest, policy: Policy | None = None):
        rep_v2, rep_v1 = real_audit_v2_with_v1(req, policy)
        events.append(f"decided:{rep_v2.decision.exit_code}")
        return rep_v2, rep_v1

    def _spy_write_outputs(*args, **kwargs):
        events.append("wrote_outputs")

    runner = CliRunner()
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe_ok),
        patch("lean_faith.pipeline.run_dynamic_probes_batch", return_value={"t1": probe_inc}),
        patch.object(cli, "audit_v2_with_v1", side_effect=_spy_audit_v2_with_v1),
        patch.object(cli, "_write_outputs", side_effect=_spy_write_outputs),
    ):
        res = runner.invoke(cli.app, ["audit", str(lean_file), "--fail-on", "critical", "--quiet"])
    assert res.exit_code == 3
    assert events == ["decided:3", "wrote_outputs"]

    res_bad = runner.invoke(cli.app, ["audit", str(lean_file), "--fail-on", "bogus", "--quiet"])
    assert res_bad.exit_code == 2


def test_fatal_plus_high_exits_2() -> None:
    fatal_facts = _facts_from_report(build_fatal_failure_report())
    dec = decide(fatal_facts, resolve_effective_policy(command="audit", fail_on=Severity.HIGH))
    assert dec.completeness == CompletenessStatus.FATAL
    assert dec.max_severity == Severity.HIGH
    assert dec.threshold_hit is True
    assert dec.exit_code == 2


# ---------------------------------------------------------------------------
# 5. Acceptance-fix & supplemental regressions (rework items 1-5 + ?-?)
# ---------------------------------------------------------------------------


def test_rework1_joint_roots_single_l3_and_non_joint_two_l3(tmp_path: Path) -> None:
    lean_file = tmp_path / "Joint.lean"
    lean_file.write_text("theorem t1 : True := trivial\ntheorem t2 : True := trivial\n", encoding="utf-8")
    probe = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("t1"), _mk_decl("t2")])

    events: list[str] = []
    llm_calls: list[str] = []
    from lean_faith import pipeline as _pl

    real_build_plan = _pl.build_plan

    def _spy_build_plan(*args, **kwargs):
        events.append("build_plan")
        return real_build_plan(*args, **kwargs)

    def _spy_llm(*, decl, **kwargs):
        events.append(f"llm:{decl.declName}")
        llm_calls.append(decl.declName)
        return LLMVerdict(ran=True, verdict="ALIGNED", summary="ok", model="stub", samples=1), []

    cfg_joint = AuditConfig(
        roots=["t1", "t2"],
        run_probes=False,
        run_llm=True,
        use_cache=False,
        inline_spec="Both theorems state True.",
    )
    policy = resolve_effective_policy(command="audit", fail_on=Severity.CRITICAL)
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.pipeline.build_plan", side_effect=_spy_build_plan),
        patch("lean_faith.pipeline.run_llm_audit", side_effect=_spy_llm),
    ):
        rep_joint, v1_joint = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg_joint), policy)

    assert len(llm_calls) == 1
    assert events.index("build_plan") < events.index(f"llm:{llm_calls[0]}")
    assert rep_joint.decision.completeness == CompletenessStatus.COMPLETE
    assert rep_joint.decision.exit_code == 0
    assert not any(c.reason_code == "missing_result" for c in rep_joint.checks)
    assert sum(1 for c in rep_joint.checks if c.layer == CheckLayer.L3_LLM) == 1
    assert sum(1 for c in rep_joint.checks if c.layer == CheckLayer.L1_STATIC) == 2
    assert sum(1 for c in rep_joint.checks if c.layer == CheckLayer.L2_PROBE) == 2
    assert len(v1_joint.results) == 1

    # CLI entrypoint with --roots
    events.clear()
    llm_calls.clear()
    runner = CliRunner()
    spec_file = tmp_path / "spec.md"
    spec_file.write_text("Both theorems state True.\n", encoding="utf-8")
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.pipeline.build_plan", side_effect=_spy_build_plan),
        patch("lean_faith.pipeline.run_llm_audit", side_effect=_spy_llm),
    ):
        cli_res = runner.invoke(
            cli.app,
            [
                "audit", str(lean_file), "--roots", "t1,t2", "--no-probes",
                "--llm", "--no-cache", "--spec", str(spec_file),
                "--fail-on", "critical", "--quiet",
            ],
        )
    assert cli_res.exit_code == 0, cli_res.output
    assert len(llm_calls) == 1
    assert events.index("build_plan") < events.index(f"llm:{llm_calls[0]}")

    # Non-joint file MUST still execute L3 twice (once per declaration)
    events.clear()
    llm_calls.clear()
    cfg_single = AuditConfig(
        run_probes=False,
        run_llm=True,
        use_cache=False,
        inline_spec="Each theorem states True.",
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.pipeline.build_plan", side_effect=_spy_build_plan),
        patch("lean_faith.pipeline.run_llm_audit", side_effect=_spy_llm),
    ):
        rep_single = audit_v2(AuditRequest(target=lean_file, config=cfg_single), policy)
    assert sorted(llm_calls) == ["t1", "t2"]
    assert events.index("build_plan") < events.index(f"llm:{llm_calls[0]}")
    assert rep_single.decision.completeness == CompletenessStatus.COMPLETE
    assert rep_single.decision.exit_code == 0


def test_rework2_build_plan_runs_strictly_before_execution_all_paths(tmp_path: Path) -> None:
    from lean_faith import pipeline as _pl
    from lean_faith.ecosystem import GateExecResult
    from lean_faith.git_diff import GitDiffStatus

    real_build_plan = _pl.build_plan
    probe_ok = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("t1")])
    probe_pass = (DynamicProbeSummary(ran=True, probe_status="complete"), [])
    ext_ok = GateExecResult(tool="axiom-audit", exit_code=0, payload="[]", note="axiom-audit: PASS (0 disallowed axioms).")
    policy = resolve_effective_policy(command="audit", fail_on=Severity.CRITICAL)

    def _run_and_check(label: str, fn, expected_after: list[str]) -> None:
        events: list[str] = []
        planned_ids: list[str] = []

        def _spy_plan(*args, **kwargs):
            specs = real_build_plan(*args, **kwargs)
            planned_ids.extend(s.check_id for s in specs)
            events.append("build_plan")
            return specs

        def _spy_static(*args, **kwargs):
            events.append("static")
            return []

        def _spy_probe(*args, **kwargs):
            events.append("probe")
            return {"t1": probe_pass}

        def _spy_llm(*, decl, **kwargs):
            events.append("llm")
            return LLMVerdict(ran=True, verdict="ALIGNED", model="stub", samples=1), []

        def _spy_ext(*args, **kwargs):
            events.append("ext")
            return ext_ok

        def _spy_defs(*args, **kwargs):
            events.append("defs")
            return []

        with (
            patch("lean_faith.pipeline.build_plan", side_effect=_spy_plan),
            patch("lean_faith.pipeline.evaluate_static_rules", side_effect=_spy_static),
            patch("lean_faith.joint_roots.evaluate_static_rules", side_effect=_spy_static),
            patch("lean_faith.pipeline.run_dynamic_probes_batch", side_effect=_spy_probe),
            patch("lean_faith.joint_roots.run_dynamic_probes_batch", side_effect=_spy_probe),
            patch("lean_faith.pipeline.run_llm_audit", side_effect=_spy_llm),
            patch("lean_faith.pipeline.run_axiom_audit_gate_result", side_effect=_spy_ext),
            patch("lean_faith.pipeline.check_diff_def_preservation", side_effect=_spy_defs),
        ):
            rep = fn()

        assert "build_plan" in events, f"{label}: build_plan not called"
        bp_idx = events.index("build_plan")
        for ev_name in expected_after:
            assert ev_name in events, f"{label}: missing event {ev_name} in {events}"
            assert bp_idx < events.index(ev_name), f"{label}: build_plan ran after {ev_name}: {events}"
        assert sorted(c.check_id for c in rep.checks) == sorted(planned_ids), f"{label}: check_id mismatch"
        assert rep.decision.completeness == CompletenessStatus.COMPLETE
        assert rep.decision.exit_code == 0

    sf = tmp_path / "Single.lean"
    sf.write_text("theorem t1 : True := trivial\n", encoding="utf-8")
    with patch("lean_faith.pipeline.extract_file_ir", return_value=probe_ok):
        _run_and_check(
            "single",
            lambda: audit_v2(AuditRequest(target=sf, config=AuditConfig(run_probes=True, run_llm=True, use_cache=False, inline_spec="s", with_axiom_audit=True)), policy),
            ["static", "probe", "llm", "ext"],
        )

    jf = tmp_path / "JointOrd.lean"
    jf.write_text("theorem t1 : True := trivial\n", encoding="utf-8")
    with patch("lean_faith.pipeline.extract_file_ir", return_value=probe_ok):
        _run_and_check(
            "joint",
            lambda: audit_v2(AuditRequest(target=jf, config=AuditConfig(roots=["t1"], run_probes=True, run_llm=True, use_cache=False, inline_spec="s", with_axiom_audit=True)), policy),
            ["static", "probe", "llm", "ext"],
        )

    dd = tmp_path / "dir_ord"
    dd.mkdir()
    df = dd / "D.lean"
    df.write_text("theorem t1 : True := trivial\n", encoding="utf-8")
    with patch("lean_faith.pipeline.extract_files_batch", return_value={df.resolve(): probe_ok}):
        _run_and_check(
            "directory",
            lambda: audit_v2(AuditRequest(target=dd, config=AuditConfig(run_probes=True, with_axiom_audit=True)), policy),
            ["static", "probe", "ext"],
        )

    repo = tmp_path / "repo_ord"
    repo.mkdir()
    rf = repo / "R.lean"
    rf.write_text("theorem t1 : True := trivial\n", encoding="utf-8")
    diff_status = GitDiffStatus(ok=True, base_ref="origin/main", files=[rf.resolve()], merge_base="aaa", head="bbb")
    with (
        patch("lean_faith.git_diff.inspect_git_diff_status", return_value=diff_status),
        patch("lean_faith.git_diff.extract_files_batch", return_value={rf.resolve(): probe_ok}),
        patch("lean_faith.git_diff._extract_base_snapshots", return_value=({}, {}, {rf.resolve(): {}}, {rf.resolve(): []}, {rf.resolve(): ""}, {})),
    ):
        _run_and_check(
            "diff",
            lambda: audit_v2(
                AuditRequest(target=repo, mode="diff", git_base="origin/main", repo_dir=repo, config=AuditConfig(run_probes=True, with_axiom_audit=True)),
                resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
            ),
            ["defs", "static", "probe", "ext"],
        )


def test_rework3_missing_probe_and_extract_results_no_keyerror(tmp_path: Path) -> None:
    lean_file = tmp_path / "PartialProbe.lean"
    lean_file.write_text("theorem t1 : True := trivial\ntheorem t2 : True := trivial\n", encoding="utf-8")
    probe = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("t1"), _mk_decl("t2")])
    policy = resolve_effective_policy(command="audit", fail_on=Severity.CRITICAL)

    # 3a. Single file, t2 missing from probes, no risk -> exit 3
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch(
            "lean_faith.pipeline.run_dynamic_probes_batch",
            return_value={"t1": (DynamicProbeSummary(ran=True, probe_status="complete"), [])},
        ),
    ):
        rep_miss = audit_v2(AuditRequest(target=lean_file, config=AuditConfig(run_probes=True)), policy)
    assert rep_miss.decision.completeness == CompletenessStatus.INCOMPLETE
    assert rep_miss.decision.exit_code == 3
    t_by_name = {t.full_name: t.target_id for t in rep_miss.targets if t.full_name}
    probe_chks = {c.target_ids[0]: c for c in rep_miss.checks if c.layer == CheckLayer.L2_PROBE}
    assert probe_chks[t_by_name["t1"]].status == CheckStatus.COMPLETED
    assert probe_chks[t_by_name["t2"]].status == CheckStatus.INCOMPLETE
    assert probe_chks[t_by_name["t2"]].reason_code == "missing_result"

    # 3b. Single file, t2 missing from probes, t1 has CRITICAL risk -> exit 1
    crit_f = Finding(
        rule_id="LSG201",
        layer="L2-probe",
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-Vacuous",
        title="Vacuous theorem",
        detail="contradictory hyps",
        evidence="h1, h2 -> False",
        machine_verified=True,
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch(
            "lean_faith.pipeline.run_dynamic_probes_batch",
            return_value={"t1": (DynamicProbeSummary(ran=True, probe_status="complete"), [crit_f])},
        ),
    ):
        rep_hit = audit_v2(AuditRequest(target=lean_file, config=AuditConfig(run_probes=True)), policy)
    assert rep_hit.decision.completeness == CompletenessStatus.INCOMPLETE
    assert rep_hit.decision.threshold_hit is True
    assert rep_hit.decision.exit_code == 1
    assert any(f.rule_id == "LSG201" for f in rep_hit.findings)

    # 3c. Directory batch missing B.lean from extract_files_batch
    dd = tmp_path / "dir_missing"
    dd.mkdir()
    fa = dd / "A.lean"
    fb = dd / "B.lean"
    fa.write_text("theorem a1 : True := trivial\n", encoding="utf-8")
    fb.write_text("theorem b1 : True := trivial\n", encoding="utf-8")
    probe_a = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("a1")])
    with patch("lean_faith.pipeline.extract_files_batch", return_value={fa.resolve(): probe_a}):
        rep_dir = audit_v2(AuditRequest(target=dd, config=AuditConfig(run_probes=False)), policy)
    assert rep_dir.decision.completeness == CompletenessStatus.INCOMPLETE
    assert rep_dir.decision.exit_code == 3
    assert any(t.full_name == "a1" for t in rep_dir.targets)
    assert any(c.check_kind == "extract.file" and c.status == CheckStatus.INCOMPLETE and c.reason_code == "missing_result" for c in rep_dir.checks)
    assert any(d.code == "missing_extract_result" for d in rep_dir.errors)

    # 3d. Joint roots with partial probe result missing t2
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch(
            "lean_faith.joint_roots.run_dynamic_probes_batch",
            return_value={"t1": (DynamicProbeSummary(ran=True, probe_status="complete"), [])},
        ),
    ):
        rep_jr = audit_v2(AuditRequest(target=lean_file, config=AuditConfig(roots=["t1", "t2"], run_probes=True)), policy)
    assert rep_jr.decision.completeness == CompletenessStatus.INCOMPLETE
    assert rep_jr.decision.exit_code == 3
    jt_by_name = {t.full_name: t.target_id for t in rep_jr.targets if t.full_name}
    jr_probes = {c.target_ids[0]: c for c in rep_jr.checks if c.layer == CheckLayer.L2_PROBE}
    assert jr_probes[jt_by_name["t1"]].status == CheckStatus.COMPLETED
    assert jr_probes[jt_by_name["t2"]].status == CheckStatus.INCOMPLETE
    assert jr_probes[jt_by_name["t2"]].reason_code == "missing_result"


def test_rework4_validate_and_freeze_rejects_target_id_mismatch() -> None:
    ta = make_declaration_ref(project="p", path="A.lean", full_name="A", snapshot=_d("sa"), type_digest=_d("ta"))
    tb = make_declaration_ref(project="p", path="B.lean", full_name="B", snapshot=_d("sb"), type_digest=_d("tb"))
    prov = _make_provenance()
    res_ab = [
        TargetResult(target_id=ta.target_id, alignment=AlignmentStatus.NOT_REQUESTED),
        TargetResult(target_id=tb.target_id, alignment=AlignmentStatus.NOT_REQUESTED),
    ]
    req_ab = [
        TargetResolution(request_id="rA", requested_name="A", status=TargetResolutionStatus.RESOLVED, matched_ids=[ta.target_id]),
        TargetResolution(request_id="rB", requested_name="B", status=TargetResolutionStatus.RESOLVED, matched_ids=[tb.target_id]),
    ]
    spec_a = CheckSpec(check_id="chk_probe_1", check_kind="probe.dynamic", target_ids=[ta.target_id], layer=CheckLayer.L2_PROBE, required=True, config_digest=_d("cfg"))
    spec_ab = CheckSpec(check_id="chk_probe_ab", check_kind="probe.dynamic", target_ids=[ta.target_id, tb.target_id], layer=CheckLayer.L2_PROBE, required=True, config_digest=_d("cfg"))

    def _run_chk(cid: str, tids: list[str]) -> CheckBatch:
        return CheckBatch(checks=[CheckRun(check_id=cid, check_kind="probe.dynamic", target_ids=tids, layer=CheckLayer.L2_PROBE, required=True, status=CheckStatus.COMPLETED, execution_source=ExecutionSource.LIVE, attempts=1)])

    with pytest.raises(ContractValidationError) as exc_mis:
        validate_and_freeze([spec_a], [_run_chk("chk_probe_1", [tb.target_id])], req_ab, run_id="r1", provenance=prov, targets=[ta, tb], results=res_ab)
    assert any("target_ids" in i.field and i.id == "chk_probe_1" for i in exc_mis.value.issues)

    with pytest.raises(ContractValidationError) as exc_exp:
        validate_and_freeze([spec_a], [_run_chk("chk_probe_1", [ta.target_id, tb.target_id])], req_ab, run_id="r2", provenance=prov, targets=[ta, tb], results=res_ab)
    assert any("target_ids" in i.field and i.id == "chk_probe_1" for i in exc_exp.value.issues)

    with pytest.raises(ContractValidationError) as exc_shr:
        validate_and_freeze([spec_ab], [_run_chk("chk_probe_ab", [ta.target_id])], req_ab, run_id="r3", provenance=prov, targets=[ta, tb], results=res_ab)
    assert any("target_ids" in i.field and i.id == "chk_probe_ab" for i in exc_shr.value.issues)

    with pytest.raises(ContractValidationError) as exc_dup:
        validate_and_freeze([spec_a], [_run_chk("chk_probe_1", [ta.target_id, ta.target_id])], req_ab, run_id="r4", provenance=prov, targets=[ta, tb], results=res_ab)
    assert any("target_ids" in i.field and i.id == "chk_probe_1" for i in exc_dup.value.issues)

    frozen = validate_and_freeze([spec_ab], [_run_chk("chk_probe_ab", [tb.target_id, ta.target_id])], req_ab, run_id="r5", provenance=prov, targets=[ta, tb], results=res_ab)
    assert frozen.checks[0].status == CheckStatus.COMPLETED

    ext_spec = CheckSpec(check_id="chk_ext_axiom_audit", check_kind="external.axiom_audit", target_ids=[ta.target_id, tb.target_id], layer=CheckLayer.EXTERNAL, required=True, config_digest=_d("cfg"))
    ext_batch = parse_gate(
        0,
        json.dumps([{"declaration": "A", "disallowed_axioms": ["badAx"]}]),
        GateScope(check_id="chk_ext_axiom_audit", tool="axiom-audit", target_ids=[ta.target_id, tb.target_id], targets=[ta, tb]),
    )
    frozen_ext = validate_and_freeze([ext_spec], [ext_batch], req_ab, run_id="r6", provenance=prov, targets=[ta, tb], results=res_ab)
    assert frozen_ext.checks[0].target_ids == [ta.target_id, tb.target_id]
    assert frozen_ext.evidence[0].target_ids == [ta.target_id]


def test_rework5_cli_corrupt_external_gate_audit_and_diff_no_bypass(tmp_path: Path) -> None:
    from lean_faith.ecosystem import GateExecResult
    from lean_faith.git_diff import GitDiffStatus

    assert not hasattr(cli, "_DEFAULT_AUDIT_PATH")
    assert not hasattr(cli, "_DEFAULT_AUDIT_GIT_DIFF")

    lean_file = tmp_path / "Ext.lean"
    lean_file.write_text("theorem t1 : True := trivial\n", encoding="utf-8")
    probe = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("t1")])
    corrupt_res = GateExecResult(tool="axiom-audit", exit_code=0, payload="{corrupt", note="axiom-audit: INCOMPLETE (invalid_json): bad json")
    valid_res = GateExecResult(tool="axiom-audit", exit_code=0, payload="[]", note="axiom-audit: PASS (0 disallowed axioms).")
    runner = CliRunner()

    out_audit_bad = tmp_path / "audit_bad.json"
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.pipeline.run_axiom_audit_gate_result", return_value=corrupt_res),
    ):
        r_bad = runner.invoke(cli.app, ["audit", str(lean_file), "--no-probes", "--with-axiom-audit", "--fail-on", "critical", "--json-out", str(out_audit_bad), "--quiet"])
    assert r_bad.exit_code == 3, r_bad.output
    data_bad = json.loads(out_audit_bad.read_text(encoding="utf-8"))
    assert data_bad["errors"]
    assert any("invalid_json" in e or "axiom-audit" in e for e in data_bad["errors"])

    out_audit_ok = tmp_path / "audit_ok.json"
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.pipeline.run_axiom_audit_gate_result", return_value=valid_res),
    ):
        r_ok = runner.invoke(cli.app, ["audit", str(lean_file), "--no-probes", "--with-axiom-audit", "--fail-on", "critical", "--json-out", str(out_audit_ok), "--quiet"])
    assert r_ok.exit_code == 0, r_ok.output
    assert json.loads(out_audit_ok.read_text(encoding="utf-8"))["errors"] == []

    repo = tmp_path / "repo_ext"
    repo.mkdir()
    rf = repo / "R.lean"
    rf.write_text("theorem t1 : True := trivial\n", encoding="utf-8")
    diff_status = GitDiffStatus(ok=True, base_ref="origin/main", files=[rf.resolve()], merge_base="aaa", head="bbb")
    out_diff_bad = tmp_path / "diff_bad.json"
    with (
        patch("lean_faith.git_diff.inspect_git_diff_status", return_value=diff_status),
        patch("lean_faith.git_diff.extract_files_batch", return_value={rf.resolve(): probe}),
        patch("lean_faith.git_diff._extract_base_snapshots", return_value=({}, {}, {rf.resolve(): {}}, {rf.resolve(): []}, {rf.resolve(): ""}, {})),
        patch("lean_faith.pipeline.run_dynamic_probes_batch", return_value={"t1": (DynamicProbeSummary(ran=True, probe_status="complete"), [])}),
        patch("lean_faith.pipeline.run_axiom_audit_gate_result", return_value=corrupt_res),
    ):
        d_bad = runner.invoke(cli.app, ["diff", "--repo", str(repo), "--with-axiom-audit", "--fail-on", "critical", "--json-out", str(out_diff_bad), "--quiet"])
    assert d_bad.exit_code == 3, d_bad.output
    assert json.loads(out_diff_bad.read_text(encoding="utf-8"))["errors"]

    out_diff_ok = tmp_path / "diff_ok.json"
    with (
        patch("lean_faith.git_diff.inspect_git_diff_status", return_value=diff_status),
        patch("lean_faith.git_diff.extract_files_batch", return_value={rf.resolve(): probe}),
        patch("lean_faith.git_diff._extract_base_snapshots", return_value=({}, {}, {rf.resolve(): {}}, {rf.resolve(): []}, {rf.resolve(): ""}, {})),
        patch("lean_faith.pipeline.run_dynamic_probes_batch", return_value={"t1": (DynamicProbeSummary(ran=True, probe_status="complete"), [])}),
        patch("lean_faith.pipeline.run_axiom_audit_gate_result", return_value=valid_res),
    ):
        d_ok = runner.invoke(cli.app, ["diff", "--repo", str(repo), "--with-axiom-audit", "--fail-on", "critical", "--json-out", str(out_diff_ok), "--quiet"])
    assert d_ok.exit_code == 0, d_ok.output
    assert json.loads(out_diff_ok.read_text(encoding="utf-8"))["errors"] == []

    probe_amb = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("Ns1.foo"), _mk_decl("Ns2.foo")])
    amb_res = GateExecResult(tool="axiom-audit", exit_code=0, payload=json.dumps([{"declaration": "foo", "disallowed_axioms": ["badAx"]}]), note="axiom-audit: 1 violation(s)")
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe_amb),
        patch("lean_faith.pipeline.run_axiom_audit_gate_result", return_value=amb_res),
    ):
        _, v1_amb = audit_v2_with_v1(
            AuditRequest(target=lean_file, config=AuditConfig(run_probes=False, with_axiom_audit=True)),
            resolve_effective_policy(command="audit", fail_on=Severity.CRITICAL),
        )
    by_name = {r.decl_name: r for r in v1_amb.results}
    assert not any(f.rule_id == "EXT-AXIOM" for f in by_name["Ns1.foo"].findings)
    assert not any(f.rule_id == "EXT-AXIOM" for f in by_name["Ns2.foo"].findings)
    assert any("ambiguous" in e.lower() for e in v1_amb.errors)


def test_supp1_external_dedup_preserves_distinct_axioms_and_decls() -> None:
    t1 = make_declaration_ref(project="p", path="src/A.lean", full_name="Ns1.foo", snapshot=_d("s1"), type_digest=_d("t1"))
    t2 = make_declaration_ref(project="p", path="src/B.lean", full_name="Ns2.foo", snapshot=_d("s2"), type_digest=_d("t2"))
    scope = GateScope(check_id="chk_ext_axiom_audit", tool="axiom-audit", target_ids=[t1.target_id, t2.target_id], targets=[t1, t2])
    payload = json.dumps([
        {"declaration": "Ns2.foo", "disallowed_axioms": ["axA"]},
        {"declaration": "Ns2.foo", "disallowed_axioms": ["axB"]},
        {"declaration": "Ns2.foo", "disallowed_axioms": ["axA"]},
        {"declaration": "foo", "disallowed_axioms": ["axA"]},
    ])
    batch = parse_gate(0, payload, scope)
    facts = AuditFacts(
        run_id="run_supp1",
        provenance=_make_provenance(),
        targets=[t1, t2],
        requested_targets=[
            TargetResolution(request_id="r1", requested_name="Ns1.foo", status=TargetResolutionStatus.RESOLVED, matched_ids=[t1.target_id]),
            TargetResolution(request_id="r2", requested_name="Ns2.foo", status=TargetResolutionStatus.RESOLVED, matched_ids=[t2.target_id]),
        ],
        checks=batch.checks,
        evidence=batch.evidence,
        findings=batch.findings,
        results=[
            TargetResult(target_id=t1.target_id, check_ids=["chk_ext_axiom_audit"], finding_ids=[batch.findings[3].finding_id], alignment=AlignmentStatus.NOT_REQUESTED),
            TargetResult(target_id=t2.target_id, check_ids=["chk_ext_axiom_audit"], finding_ids=[f.finding_id for f in batch.findings], alignment=AlignmentStatus.NOT_REQUESTED),
        ],
        errors=batch.errors,
    )
    dec = decide(facts, resolve_effective_policy(command="audit", fail_on=Severity.CRITICAL))
    disp_by_id = {d.finding_id: d.action for d in dec.dispositions}
    assert disp_by_id[batch.findings[0].finding_id] == DispositionAction.KEEP
    assert disp_by_id[batch.findings[1].finding_id] == DispositionAction.KEEP
    assert disp_by_id[batch.findings[2].finding_id] == DispositionAction.DUPLICATE
    assert disp_by_id[batch.findings[3].finding_id] == DispositionAction.KEEP


def test_supp2_scoped_suppressions_no_cross_file_leak_or_ext_override(tmp_path: Path) -> None:
    from lean_faith.config import FileSuppressions
    from lean_faith.ecosystem import GateExecResult
    from lean_faith.pipeline import _collect_suppressions

    src_dir = tmp_path / "src"
    src_dir.mkdir()
    fa = src_dir / "A.lean"
    fb = src_dir / "B.lean"
    fa.write_text("-- lean-faith: ignore LSG001\ntheorem foo : True := trivial\n", encoding="utf-8")
    fb.write_text("theorem Ns2.foo : True := trivial\n", encoding="utf-8")
    probe_a = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("foo")])
    probe_b = ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("Ns2.foo")])
    f_warn = Finding(
        rule_id="LSG001",
        layer="L1-static",
        severity=Severity.HIGH,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-NatSub",
        title="Suspicious Nat subtraction",
        detail="underflow risk",
        evidence="a - b",
        machine_verified=False,
    )

    def _fake_static(decl, **kwargs):
        return [f_warn] if decl.declName in ("foo", "Ns2.foo") else []

    with (
        patch("lean_faith.pipeline.extract_files_batch", return_value={fa.resolve(): probe_a, fb.resolve(): probe_b}),
        patch("lean_faith.pipeline.evaluate_static_rules", side_effect=_fake_static),
    ):
        rep = audit_v2(
            AuditRequest(target=src_dir, config=AuditConfig(run_probes=False)),
            resolve_effective_policy(command="audit", fail_on=Severity.HIGH),
        )
    assert rep.decision.exit_code == 1
    t_by_name = {t.full_name: t.target_id for t in rep.targets if t.full_name}
    disp_map = {d.finding_id: d.action for d in rep.decision.dispositions}
    f_a = next(f for f in rep.findings if f.target_ids == [t_by_name["foo"]])
    f_b = next(f for f in rep.findings if f.target_ids == [t_by_name["Ns2.foo"]])
    assert disp_map[f_a.finding_id] == DispositionAction.SUPPRESS
    assert disp_map[f_b.finding_id] == DispositionAction.KEEP

    fa_all = tmp_path / "IgnoreAll.lean"
    fa_all.write_text("-- lean-faith: ignore-file\ntheorem t1 : True := trivial\n", encoding="utf-8")
    ext_bad = GateExecResult(tool="axiom-audit", exit_code=0, payload=json.dumps([{"declaration": "t1", "disallowed_axioms": ["customAx"]}]), note="axiom-audit: 1 violation(s)")
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=ProbeOutput(ok=True, leanVersion="4.18.0", declarations=[_mk_decl("t1")])),
        patch("lean_faith.pipeline.run_axiom_audit_gate_result", return_value=ext_bad),
    ):
        rep_ext = audit_v2(
            AuditRequest(target=fa_all, config=AuditConfig(run_probes=False, with_axiom_audit=True)),
            resolve_effective_policy(command="audit", fail_on=Severity.CRITICAL),
        )
    assert rep_ext.decision.exit_code == 1
    ext_f = next(f for f in rep_ext.findings if f.rule_id == "EXT-AXIOM")
    ext_disp = {d.finding_id: d.action for d in rep_ext.decision.dispositions}
    assert ext_disp[ext_f.finding_id] == DispositionAction.KEEP

    ta1 = make_declaration_ref(project="p", path="A.lean", full_name="Ns1.foo", snapshot=_d("sa1"), type_digest=_d("ta1"))
    ta2 = make_declaration_ref(project="p", path="A.lean", full_name="Ns2.foo", snapshot=_d("sa2"), type_digest=_d("ta2"))
    fsup = FileSuppressions(decl_rules={"foo": {"LSG001"}})
    assert _collect_suppressions(ProjectConfig(), [("A.lean", fsup)], targets=[ta1, ta2]) == []


def test_supp3_and_supp4_strict_external_json_and_unified_notes(tmp_path: Path) -> None:
    import subprocess

    from lean_faith.ecosystem import (
        parse_axiom_audit_json,
        parse_safeverify_json,
        run_axiom_audit_gate_result,
        run_comparator_gate_result,
        run_safeverify_gate_result,
    )

    t1 = make_declaration_ref(project="p", path="A.lean", full_name="A.t1", snapshot=_d("s1"), type_digest=_d("t1"))
    ax_scope = GateScope(check_id="chk_ext_axiom_audit", tool="axiom-audit", target_ids=[t1.target_id], targets=[t1])
    sv_scope = GateScope(check_id="chk_ext_safeverify", tool="safeverify", target_ids=[t1.target_id], targets=[t1])

    unknown_objs = json.dumps([{"unexpected": 1}, {}])
    assert parse_gate(0, unknown_objs, ax_scope).checks[0].status == CheckStatus.INCOMPLETE
    assert parse_gate(0, unknown_objs, sv_scope).checks[0].status == CheckStatus.INCOMPLETE

    both_keys = json.dumps([{"declaration": "A.t1", "disallowed_axioms": [], "unapproved_axioms": ["customAx"]}])
    b_both = parse_gate(0, both_keys, ax_scope)
    assert len(b_both.findings) == 1 and "customAx" in b_both.findings[0].detail
    assert len(parse_axiom_audit_json(both_keys)) == 1

    blank_ax = json.dumps([{"declaration": "A.t1", "disallowed_axioms": [""]}])
    b_blank = parse_gate(0, blank_ax, ax_scope)
    assert not b_blank.findings
    assert b_blank.checks[0].status == CheckStatus.INCOMPLETE
    assert parse_axiom_audit_json(blank_ax) == []

    found_only = json.dumps([{"declaration": "A.t1", "axioms": ["propext", "Classical.choice", "Quot.sound"]}])
    b_found = parse_gate(0, found_only, ax_scope)
    assert b_found.checks[0].status == CheckStatus.COMPLETED
    assert not b_found.findings
    assert parse_axiom_audit_json(found_only) == []

    sv_pass = json.dumps([{"name": "A.t1", "outcome": "pass"}])
    b_svp = parse_gate(0, sv_pass, sv_scope)
    assert b_svp.checks[0].status == CheckStatus.COMPLETED
    assert not b_svp.findings
    assert parse_safeverify_json(sv_pass) == []

    b_unk_ax = parse_gate(0, json.dumps([{"declaration": "A.t1", "status": "mystery"}]), ax_scope)
    b_unk_sv = parse_gate(0, json.dumps([{"name": "A.t1", "outcome": "mystery"}]), sv_scope)
    assert b_unk_ax.checks[0].status == CheckStatus.INCOMPLETE
    assert b_unk_sv.checks[0].status == CheckStatus.INCOMPLETE
    assert not b_unk_sv.findings

    def _fake_proc(stdout: str, rc: int = 0):
        return subprocess.CompletedProcess(args=["lake"], returncode=rc, stdout=stdout, stderr="")

    with (
        patch("lean_faith.ecosystem.shutil.which", return_value="lake"),
        patch("lean_faith.ecosystem.subprocess.run", return_value=_fake_proc("{corrupt", 0)),
    ):
        r_ax_bad = run_axiom_audit_gate_result(tmp_path)
    assert "PASS" not in r_ax_bad.note and "INCOMPLETE" in r_ax_bad.note

    with (
        patch("lean_faith.ecosystem.shutil.which", return_value="lake"),
        patch("lean_faith.ecosystem.subprocess.run", return_value=_fake_proc(unknown_objs, 0)),
    ):
        r_ax_unk = run_axiom_audit_gate_result(tmp_path)
    assert "PASS" not in r_ax_unk.note and "INCOMPLETE" in r_ax_unk.note

    with (
        patch("lean_faith.ecosystem.shutil.which", return_value="lake"),
        patch("lean_faith.ecosystem.subprocess.run", return_value=_fake_proc("[]", 0)),
    ):
        r_ax_ok = run_axiom_audit_gate_result(tmp_path)
    assert "PASS" in r_ax_ok.note

    spec_p = tmp_path / "spec.lean"
    tgt_p = tmp_path / "tgt.lean"
    spec_p.write_text("-- s\n", encoding="utf-8")
    tgt_p.write_text("-- t\n", encoding="utf-8")

    def _sv_corrupt(cmd, **kwargs):
        save_idx = cmd.index("--save") + 1
        Path(cmd[save_idx]).write_text("{corrupt", encoding="utf-8")
        return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="", stderr="")

    with (
        patch("lean_faith.ecosystem.shutil.which", return_value="lake"),
        patch("lean_faith.ecosystem.subprocess.run", side_effect=_sv_corrupt),
    ):
        r_sv_bad = run_safeverify_gate_result(spec_p, tgt_p, tmp_path)
    assert "PASS" not in r_sv_bad.note and "INCOMPLETE" in r_sv_bad.note

    cfg_p = tmp_path / "comp.json"
    cfg_p.write_text("{}", encoding="utf-8")
    with (
        patch("lean_faith.ecosystem.shutil.which", return_value="lake"),
        patch("lean_faith.ecosystem.subprocess.run", return_value=_fake_proc("mismatch", 1)),
    ):
        r_cmp_bad = run_comparator_gate_result(cfg_p, tmp_path)
    assert "PASS" not in r_cmp_bad.note
