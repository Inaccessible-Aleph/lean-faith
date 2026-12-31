"""Contract tests, 17-case manifest, v1 compatibility snapshots, and A2 fixtures for Protocol 2.0."""

from __future__ import annotations

import asyncio
import copy
import json
import subprocess
import sys
from pathlib import Path
from unittest.mock import patch

import pytest
import typer

from lean_faith import __version__
from lean_faith.audit_result import (
    AUDIT_SCHEMA_VERSION,
    AlignmentStatus,
    AuditFacts,
    AuditReportV2,
    Binding,
    Candidate,
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckSpec,
    CheckStatus,
    Claim,
    ClaimDirection,
    ClaimKind,
    CompletenessStatus,
    ContractValidationError,
    Decision,
    Diagnostic,
    DiagnosticImpact,
    Disposition,
    DispositionAction,
    EmptyReason,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    ExternalDetail,
    ExternalParseStatus,
    FindingDraft,
    FindingV2,
    Judgement,
    Location,
    ModelDetail,
    ModelRequest,
    ModelResult,
    ModelSource,
    ModelStage,
    ModelVerdict,
    NumericDetail,
    ObservationDetail,
    OnIncompletePolicy,
    Policy,
    ProofDetail,
    ProofReceipt,
    Provenance,
    ProvenanceScope,
    RetentionPolicy,
    Suppression,
    TargetKind,
    TargetRef,
    TargetResolution,
    TargetResolutionStatus,
    TargetResult,
    Translation,
    Usage,
    VerificationStatus,
    assert_valid_audit_report_v2,
    canonical_digest,
    canonical_json,
    dump_audit_report_v2,
    make_anonymous_anchor,
    make_declaration_ref,
    make_diff_pair_ref,
    make_file_ref,
    make_joint_ref,
    normalize_rel_path,
    parse_audit_report_v2,
    parse_json_no_duplicates,
    strip_live_certifications,
    validate_audit_facts,
    validate_audit_report_v2,
)
from lean_faith.cli import _check_exit_code
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DeclIR,
    DynamicProbeSummary,
    Finding,
    LLMVerdict,
    ProbeOutput,
    SCIDimension,
    Severity,
)
from lean_faith.mcp_server import build_mcp_server
from lean_faith.report import render_sarif

# ---------------------------------------------------------------------------
# 1. Fixed 17-case manifest from artifacts/lean-faith-review-bf8f641/test_review.py
# ---------------------------------------------------------------------------

REVIEW_17_MANIFEST: tuple[dict[str, str], ...] = (
    {
        "case_id": "R17-01",
        "source_test": "test_unrelated_example",
        "priority": "P0",
        "owner_ticket": "B1",
        "ticket_slug": "b1-proof",
        "target_test_file": "tests/test_witness_binding.py",
        "isolation": "tmp_path+mock_llm",
        "summary": "Unrelated example proof must not trigger LSG301",
    },
    {
        "case_id": "R17-02",
        "source_test": "test_cache_preserves_findings",
        "priority": "P0",
        "owner_ticket": "B2",
        "ticket_slug": "b2-cache",
        "target_test_file": "tests/test_cache_replay.py",
        "isolation": "tmp_path+mock_llm",
        "summary": "Cold and warm cache runs must preserve findings, max_severity, and exit code",
    },
    {
        "case_id": "R17-03",
        "source_test": "test_truth_is_not_alignment",
        "priority": "P1",
        "owner_ticket": "B3",
        "ticket_slug": "b3-judgement",
        "target_test_file": "tests/test_judgement_evidence.py",
        "isolation": "tmp_path+mock_llm",
        "summary": "Two provable but semantically distinct statements must not auto-flip to ALIGNED",
    },
    {
        "case_id": "R17-04",
        "source_test": "test_empty_judge",
        "priority": "P1",
        "owner_ticket": "B3",
        "ticket_slug": "b3-judgement",
        "target_test_file": "tests/test_judgement_evidence.py",
        "isolation": "tmp_path+mock_llm",
        "summary": "Empty judge response without verdict must not count as valid vote",
    },
    {
        "case_id": "R17-05",
        "source_test": "test_offline",
        "priority": "P1",
        "owner_ticket": "D1",
        "ticket_slug": "d1-manifest",
        "target_test_file": "tests/test_bench_manifest.py",
        "isolation": "tmp_path+mock_llm",
        "summary": "Offline external benchmark mode must not construct LLM client",
    },
    {
        "case_id": "R17-06",
        "source_test": "test_missing_target",
        "priority": "P1",
        "owner_ticket": "C1",
        "ticket_slug": "c1-targets",
        "target_test_file": "tests/test_target_resolution.py",
        "isolation": "tmp_path",
        "summary": "Missing benchmark target must error rather than borrowing another declaration",
    },
    {
        "case_id": "R17-07",
        "source_test": "test_incomplete",
        "priority": "P1",
        "owner_ticket": "D2",
        "ticket_slug": "d2-resume",
        "target_test_file": "tests/test_bench_resume.py",
        "isolation": "tmp_path+mock_audit",
        "summary": "Timed-out incomplete result must serialize cleanly without aborting batch",
    },
    {
        "case_id": "R17-08",
        "source_test": "test_checkpoint",
        "priority": "P1",
        "owner_ticket": "D2",
        "ticket_slug": "d2-resume",
        "target_test_file": "tests/test_bench_resume.py",
        "isolation": "tmp_path",
        "summary": "Checkpoint resume must not reuse static mode results as kernel mode results",
    },
    {
        "case_id": "R17-09",
        "source_test": "test_split",
        "priority": "P2",
        "owner_ticket": "D1",
        "ticket_slug": "d1-manifest",
        "target_test_file": "tests/test_bench_manifest.py",
        "isolation": "pure_python",
        "summary": "Dev and test project splits must have empty intersection",
    },
    {
        "case_id": "R17-10",
        "source_test": "test_unknown_base",
        "priority": "P1",
        "owner_ticket": "C2",
        "ticket_slug": "c2-diff",
        "target_test_file": "tests/test_diff_scope.py",
        "isolation": "tmp_path_git",
        "summary": "Invalid git base ref must report errors instead of clean empty diff",
    },
    {
        "case_id": "R17-11",
        "source_test": "test_unicode_path",
        "priority": "P1",
        "owner_ticket": "C2",
        "ticket_slug": "c2-diff",
        "target_test_file": "tests/test_diff_scope.py",
        "isolation": "tmp_path_git",
        "summary": "Unicode filename with core.quotePath=true must audit identically to ASCII",
    },
    {
        "case_id": "R17-12",
        "source_test": "test_roots",
        "priority": "P1",
        "owner_ticket": "C1",
        "ticket_slug": "c1-targets",
        "target_test_file": "tests/test_target_resolution.py",
        "isolation": "tmp_path",
        "summary": "File joint roots must report missing requested root declaration",
    },
    {
        "case_id": "R17-13",
        "source_test": "test_directory_roots",
        "priority": "P1",
        "owner_ticket": "C1",
        "ticket_slug": "c1-targets",
        "target_test_file": "tests/test_target_resolution.py",
        "isolation": "tmp_path",
        "summary": "Directory joint roots must report missing requested root declaration",
    },
    {
        "case_id": "R17-14",
        "source_test": "test_coverage[A.ltSucc]",
        "priority": "P1",
        "owner_ticket": "C1",
        "ticket_slug": "c1-targets",
        "target_test_file": "tests/test_target_resolution.py",
        "isolation": "tmp_path",
        "summary": "Coverage must not match qualified A.ltSucc against B.ltSucc by short name",
    },
    {
        "case_id": "R17-15",
        "source_test": "test_coverage[B.ltSucc,B.missing]",
        "priority": "P1",
        "owner_ticket": "C1",
        "ticket_slug": "c1-targets",
        "target_test_file": "tests/test_target_resolution.py",
        "isolation": "tmp_path",
        "summary": "Coverage must not mark Formalized when any cited declaration is missing",
    },
    {
        "case_id": "R17-16",
        "source_test": "test_autoimplicit_scope",
        "priority": "P2",
        "owner_ticket": "C3",
        "ticket_slug": "c3-implicit",
        "target_test_file": "tests/test_autoimplicit_scope.py",
        "isolation": "tmp_path",
        "summary": "Closed section set_option autoImplicit false must not suppress later LSG016",
    },
    {
        "case_id": "R17-17",
        "source_test": "test_numeric_input",
        "priority": "P2",
        "owner_ticket": "B3",
        "ticket_slug": "b3-judgement",
        "target_test_file": "tests/test_judgement_evidence.py",
        "isolation": "tmp_path+mock_llm",
        "summary": "Numeric check trigger and execution must receive theorem type plus all 3 localDefs",
    },
)


# ---------------------------------------------------------------------------
# 2. Sanitized v1 baseline compatibility snapshots (bf8f641)
# ---------------------------------------------------------------------------

V1_COMPAT_SNAPSHOTS: dict[str, object] = {
    "v1_report_keys": [
        "tool",
        "version",
        "lean_version",
        "target",
        "results",
        "excluded_constants",
        "skipped_unchanged_decls",
        "external_gate_notes",
        "errors",
    ],
    "v1_result_keys": [
        "decl_name",
        "file_path",
        "lifecycle_stage",
        "fingerprint",
        "pretty_type",
        "joint_roots",
        "spec_source",
        "spec_text",
        "blueprint_node_id",
        "local_defs",
        "review_cone",
        "probe_status",
        "incomplete_probes",
        "dynamic_probes",
        "diff_equivalence",
        "llm_verdict",
        "findings",
        "suppressed_rules",
    ],
    "sarif_version": "2.1.0",
    "sarif_tool_name": "lean-faith",
    "mcp_tools": [
        {
            "name": "audit_declaration",
            "required": ["file_path"],
            "properties": [
                "file_path",
                "decl_name",
                "roots",
                "spec_text",
                "use_llm",
                "dealias",
                "verify_witness",
            ],
        },
        {
            "name": "check_vacuity_and_negation",
            "required": ["file_path", "decl_name"],
            "properties": ["file_path", "decl_name"],
        },
        {
            "name": "extract_spec_slice",
            "required": ["file_path", "decl_name"],
            "properties": ["file_path", "decl_name", "dealias", "max_chars"],
        },
        {
            "name": "check_equivalence",
            "required": ["candidate_prop"],
            "properties": ["candidate_prop", "reference_prop", "shadows", "context_file"],
        },
        {
            "name": "audit_project_diff",
            "required": ["repo_path"],
            "properties": ["repo_path", "base_ref"],
        },
        {
            "name": "audit_paper_coverage",
            "required": ["target_path"],
            "properties": ["target_path", "paper_path", "include_task_queue"],
        },
    ],
    "exit_codes": {
        "clean_none": 0,
        "clean_crit": 0,
        "fatal_none": 2,
        "inc_none_auto": 0,
        "inc_none_force": 3,
        "inc_crit_auto": 3,
        "inc_crit_allow": 0,
        "crit_crit": 1,
        "crit_none": 0,
    },
}


# ---------------------------------------------------------------------------
# 3. Reusable digest & fixture builders (importable by A2 and downstream tests)
# ---------------------------------------------------------------------------


def _d(label: str) -> str:
    return canonical_digest({"fixture": label})


def _make_provenance(
    *,
    scope: ProvenanceScope = ProvenanceScope.CONFIGURED,
    retention: RetentionPolicy = RetentionPolicy.REPLAY_ALLOWED,
    git_base: str | None = None,
    merge_base: str | None = None,
    head: str | None = None,
) -> Provenance:
    return Provenance(
        tool_version=__version__,
        python_version="3.12.10",
        lean_version="4.38.0-rc2",
        lake_version="5.0.0",
        git_base=git_base,
        merge_base=merge_base,
        head=head,
        config_digest=_d("config"),
        rules_digest=_d("rules"),
        proof_policy_digest=_d("proof_policy"),
        scope=scope,
        retention=retention,
    )


def _make_default_policy(
    *,
    fail_on: Severity | str = Severity.CRITICAL,
    on_incomplete: OnIncompletePolicy = OnIncompletePolicy.AUTO,
    strict: bool = False,
    allow_empty: bool = False,
    suppressions: list[Suppression] | None = None,
) -> Policy:
    return Policy(
        fail_on=fail_on,  # type: ignore[arg-type]
        on_incomplete=on_incomplete,
        strict=strict,
        allow_empty=allow_empty,
        suppressions=list(suppressions or []),
        version="2.0",
    )


def _make_qualified_receipt(
    formal_target_id: str,
    goal_digest: str,
    *,
    env_digest: str | None = None,
    axioms: list[str] | None = None,
    witness_digest: str | None = None,
    premises_verified: bool | None = None,
) -> ProofReceipt:
    return ProofReceipt(
        formal_target_id=formal_target_id,
        goal_digest=goal_digest,
        term_type_digest=_d("term_type:" + formal_target_id),
        environment_digest=env_digest or _d("env"),
        policy_digest=_d("proof_policy"),
        universes=[],
        axioms=list(axioms if axioms is not None else ["propext"]),
        defeq=True,
        closed=True,
        acyclic=True,
        axioms_complete=True,
        replay_ok=True,
        witness_digest=witness_digest,
        premises_verified=premises_verified,
    )


def build_minimal_complete_report() -> AuditReportV2:
    """A2 sample 1: minimal complete clean report (exit_code=0)."""
    tgt = make_declaration_ref(
        project="proj_demo",
        path="src/Demo.lean",
        full_name="Demo.add_pos",
        snapshot=_d("snap_demo_v1"),
        type_digest=_d("type_add_pos"),
    )
    res = TargetResolution(
        request_id="req_1",
        requested_name="Demo.add_pos",
        status=TargetResolutionStatus.RESOLVED,
        matched_ids=[tgt.target_id],
        candidate_ids=[tgt.target_id],
        reason=None,
    )
    ev = Evidence(
        id="ev_obs_1",
        check_id="chk_static_1",
        target_ids=[tgt.target_id],
        kind=EvidenceKind.OBSERVATION,
        claim=Claim(
            kind=ClaimKind.OBSERVED_FACT,
            statement="Declaration elaborated with zero sorry",
            goal_digest=None,
            direction=ClaimDirection.NONE,
            subject_ids=[tgt.target_id],
        ),
        context_digest=_d("ctx_static_1"),
        verification=VerificationStatus.OBSERVED,
        artifact_ref=None,
        artifact_digest=None,
        proof=None,
        detail=ObservationDetail(
            predicate="no_sorry",
            version="2.0",
            location=Location(path="src/Demo.lean", line=1, column=1),
            input_digest=_d("snap_demo_v1"),
        ),
    )
    chk = CheckRun(
        check_id="chk_static_1",
        check_kind="static.rules",
        target_ids=[tgt.target_id],
        layer=CheckLayer.L1_STATIC,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        reason_code=None,
        reasons=[],
        elapsed_ms=5,
        attempts=1,
        usage=None,
        evidence_ids=[ev.id],
    )
    return AuditReportV2(
        run_id="run_minimal_complete",
        provenance=_make_provenance(),
        requested_targets=[res],
        targets=[tgt],
        checks=[chk],
        evidence=[ev],
        findings=[],
        results=[
            TargetResult(
                target_id=tgt.target_id,
                check_ids=[chk.check_id],
                finding_ids=[],
                spec_source=None,
                spec_digest=None,
                blueprint_node_id=None,
                alignment=AlignmentStatus.NOT_REQUESTED,
            )
        ],
        errors=[],
        excluded_constants=[],
        skipped_unchanged_decls=0,
        external_gate_notes=[],
        empty_reason=None,
        policy=_make_default_policy(),
        decision=Decision(
            completeness=CompletenessStatus.COMPLETE,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[],
            effective_findings=[],
            max_severity=None,
            threshold_hit=False,
            exit_code=0,
        ),
    )


def build_partial_incomplete_report(
    *,
    fail_on: Severity | str = Severity.CRITICAL,
    on_incomplete: OnIncompletePolicy = OnIncompletePolicy.AUTO,
) -> AuditReportV2:
    """A2 sample 2: partial completion with required probe timeout (exit_code=3 under critical/auto)."""
    tgt = make_declaration_ref(
        project="proj_demo",
        path="src/Demo.lean",
        full_name="Demo.slow_thm",
        snapshot=_d("snap_slow"),
        type_digest=_d("type_slow"),
    )
    res = TargetResolution(
        request_id="req_slow",
        requested_name="Demo.slow_thm",
        status=TargetResolutionStatus.RESOLVED,
        matched_ids=[tgt.target_id],
        candidate_ids=[tgt.target_id],
        reason=None,
    )
    ev_obs = Evidence(
        id="ev_static_slow",
        check_id="chk_static",
        target_ids=[tgt.target_id],
        kind=EvidenceKind.OBSERVATION,
        claim=Claim(
            kind=ClaimKind.OBSERVED_FACT,
            statement="Static checks completed",
            subject_ids=[tgt.target_id],
        ),
        context_digest=_d("ctx_static_slow"),
        verification=VerificationStatus.OBSERVED,
        detail=ObservationDetail(
            predicate="static_clean",
            version="2.0",
            location=Location(path="src/Demo.lean", line=3, column=1),
            input_digest=_d("snap_slow"),
        ),
    )
    ev_probe = Evidence(
        id="ev_probe_timeout",
        check_id="chk_probe",
        target_ids=[tgt.target_id],
        kind=EvidenceKind.KERNEL,
        claim=Claim(
            kind=ClaimKind.NEGATION,
            statement="Target negation probe timed out",
            goal_digest=_d("goal_slow_neg"),
            subject_ids=[tgt.target_id],
        ),
        context_digest=_d("ctx_probe_slow"),
        verification=VerificationStatus.UNKNOWN,
        detail=ProofDetail(
            candidate_digest=None,
            obligation="negation",
            failure_code="timeout",
        ),
    )
    chk_static = CheckRun(
        check_id="chk_static",
        check_kind="static.rules",
        target_ids=[tgt.target_id],
        layer=CheckLayer.L1_STATIC,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        elapsed_ms=4,
        attempts=1,
        evidence_ids=[ev_obs.id],
    )
    chk_probe = CheckRun(
        check_id="chk_probe",
        check_kind="probe.falsifiability",
        target_ids=[tgt.target_id],
        layer=CheckLayer.L2_PROBE,
        required=True,
        status=CheckStatus.INCOMPLETE,
        execution_source=ExecutionSource.LIVE,
        reason_code="timeout",
        reasons=["kernel probe exceeded 30s budget"],
        elapsed_ms=30000,
        attempts=1,
        evidence_ids=[ev_probe.id],
    )
    block = on_incomplete == OnIncompletePolicy.FAIL or (
        on_incomplete == OnIncompletePolicy.AUTO and fail_on != "none"
    )
    return AuditReportV2(
        run_id="run_partial_incomplete",
        provenance=_make_provenance(),
        requested_targets=[res],
        targets=[tgt],
        checks=[chk_static, chk_probe],
        evidence=[ev_obs, ev_probe],
        findings=[],
        results=[
            TargetResult(
                target_id=tgt.target_id,
                check_ids=[chk_static.check_id, chk_probe.check_id],
                finding_ids=[],
                alignment=AlignmentStatus.NOT_REQUESTED,
            )
        ],
        errors=[
            Diagnostic(
                code="probe_timeout",
                message="probe.falsifiability timed out on Demo.slow_thm",
                impact=DiagnosticImpact.INCOMPLETE,
                request_id=res.request_id,
                target_id=tgt.target_id,
                check_id=chk_probe.check_id,
            )
        ],
        policy=_make_default_policy(fail_on=fail_on, on_incomplete=on_incomplete),
        decision=Decision(
            completeness=CompletenessStatus.INCOMPLETE,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[],
            effective_findings=[],
            max_severity=None,
            threshold_hit=False,
            exit_code=3 if block else 0,
        ),
    )


def build_fatal_failure_report() -> AuditReportV2:
    """A2 sample 3: fatal failure coexisting with a high-severity finding (exit_code=2)."""
    tgt = make_declaration_ref(
        project="proj_demo",
        path="src/Demo.lean",
        full_name="Demo.broken",
        snapshot=_d("snap_broken"),
        type_digest=_d("type_broken"),
    )
    res = TargetResolution(
        request_id="req_broken",
        requested_name="Demo.broken",
        status=TargetResolutionStatus.RESOLVED,
        matched_ids=[tgt.target_id],
        candidate_ids=[tgt.target_id],
    )
    ev = Evidence(
        id="ev_risk_1",
        check_id="chk_static_broken",
        target_ids=[tgt.target_id],
        kind=EvidenceKind.RULE,
        claim=Claim(
            kind=ClaimKind.RISK,
            statement="Suspicious Nat subtraction truncation pattern",
            subject_ids=[tgt.target_id],
        ),
        context_digest=_d("ctx_broken"),
        verification=VerificationStatus.OBSERVED,
        detail=ObservationDetail(
            predicate="LSG001",
            version="2.0",
            location=Location(path="src/Demo.lean", line=2, column=5),
            input_digest=_d("snap_broken"),
        ),
    )
    finding = FindingV2(
        finding_id="f_high_1",
        check_id="chk_static_broken",
        target_ids=[tgt.target_id],
        rule_id="LSG001",
        sci_dimension=SCIDimension.CONSTRAINT,
        sci_category="C-NatSubTruncation",
        layer=CheckLayer.L1_STATIC,
        claim_kind=ClaimKind.RISK,
        evidence_ids=[ev.id],
        severity=Severity.HIGH,
        title="Possible Nat subtraction truncation",
        detail="a - b without a >= b guard",
        location=Location(path="src/Demo.lean", line=2, column=5),
    )
    chk = CheckRun(
        check_id="chk_static_broken",
        check_kind="static.rules",
        target_ids=[tgt.target_id],
        layer=CheckLayer.L1_STATIC,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        elapsed_ms=2,
        attempts=1,
        evidence_ids=[ev.id],
    )
    return AuditReportV2(
        run_id="run_fatal_failure",
        provenance=_make_provenance(git_base="missing-branch"),
        requested_targets=[res],
        targets=[tgt],
        checks=[chk],
        evidence=[ev],
        findings=[finding],
        results=[
            TargetResult(
                target_id=tgt.target_id,
                check_ids=[chk.check_id],
                finding_ids=[finding.finding_id],
                alignment=AlignmentStatus.NOT_REQUESTED,
            )
        ],
        errors=[
            Diagnostic(
                code="invalid_git_base",
                message="Git base ref 'missing-branch' could not be resolved",
                impact=DiagnosticImpact.FATAL,
                request_id=None,
                target_id=None,
                check_id=None,
            )
        ],
        policy=_make_default_policy(fail_on=Severity.HIGH),
        decision=Decision(
            completeness=CompletenessStatus.FATAL,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[
                Disposition(
                    finding_id=finding.finding_id,
                    action=DispositionAction.KEEP,
                    effective_severity=Severity.HIGH,
                )
            ],
            effective_findings=[finding.finding_id],
            max_severity=Severity.HIGH,
            threshold_hit=True,
            exit_code=2,
        ),
    )


def build_joint_second_member_candidate_fixture(
    *,
    fail_on: Severity | str = Severity.CRITICAL,
    verify_status: CheckStatus = CheckStatus.INCOMPLETE,
) -> tuple[AuditReportV2, Candidate]:
    """A2 fixture: cached model judgement on joint root with candidate targeting 2nd member B."""
    member_a = make_declaration_ref(
        project="proj_joint",
        path="src/Joint.lean",
        full_name="Joint.A",
        snapshot=_d("snap_A"),
        type_digest=_d("type_A"),
    )
    member_b = make_declaration_ref(
        project="proj_joint",
        path="src/Joint.lean",
        full_name="Joint.B",
        snapshot=_d("snap_B"),
        type_digest=_d("type_B"),
    )
    joint = make_joint_ref(
        project="proj_joint",
        request_ids=["req_a", "req_b"],
        members=[member_a, member_b],
        path="src/Joint.lean",
    )
    res_a = TargetResolution(
        request_id="req_a",
        requested_name="Joint.A",
        status=TargetResolutionStatus.RESOLVED,
        matched_ids=[member_a.target_id],
        candidate_ids=[member_a.target_id],
    )
    res_b = TargetResolution(
        request_id="req_b",
        requested_name="Joint.B",
        status=TargetResolutionStatus.RESOLVED,
        matched_ids=[member_b.target_id],
        candidate_ids=[member_b.target_id],
    )
    candidate = Candidate(
        candidate_id="cand_b_1",
        source_evidence_id="ev_model_joint",
        member_id=member_b.target_id,
        snapshot=member_b.snapshot,
        expected_type_digest=_d("goal_neg_B"),
        assignments=[Binding(binder_index=0, term="0"), Binding(binder_index=1, term="1")],
        proof_text=None,
    )
    ev_model = Evidence(
        id="ev_model_joint",
        check_id="chk_judge",
        target_ids=[joint.target_id],
        kind=EvidenceKind.MODEL,
        claim=Claim(
            kind=ClaimKind.ALIGNMENT,
            statement="Member B fails when a = 0, b = 1 under Nat subtraction",
            subject_ids=[joint.target_id],
        ),
        context_digest=_d("ctx_judge"),
        verification=VerificationStatus.UNVERIFIED,
        detail=ModelDetail(
            stage=ModelStage.JUDGE,
            verdict=ModelVerdict.MISFORMALIZED,
            request_digest=_d("req_judge"),
            candidate_ids=[candidate.candidate_id],
        ),
    )
    goal_b = _d("goal_neg_B")
    is_verified = verify_status == CheckStatus.COMPLETED
    ev_verify = Evidence(
        id="ev_verify_b",
        check_id="chk_verify_b",
        target_ids=[member_b.target_id],
        kind=EvidenceKind.KERNEL,
        claim=Claim(
            kind=ClaimKind.NEGATION,
            statement="Negation of Joint.B holds at (0, 1)",
            goal_digest=goal_b,
            subject_ids=[member_b.target_id],
        ),
        context_digest=_d("ctx_verify_b"),
        verification=VerificationStatus.VERIFIED if is_verified else VerificationStatus.UNKNOWN,
        artifact_ref="artifacts/verify_b.lean" if is_verified else None,
        artifact_digest=_d("art_verify_b") if is_verified else None,
        proof=(
            _make_qualified_receipt(
                member_b.target_id,
                goal_b,
                witness_digest=_d("witness_0_1"),
                premises_verified=True,
            )
            if is_verified
            else None
        ),
        detail=ProofDetail(
            candidate_digest=_d("cand_b_1"),
            obligation="¬ Joint.B",
            failure_code=None if is_verified else "timeout",
        ),
    )
    chk_judge = CheckRun(
        check_id="chk_judge",
        check_kind="llm.judge",
        target_ids=[joint.target_id],
        layer=CheckLayer.L3_LLM,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.CACHE,
        attempts=0,
        usage=Usage(new_input=0, new_output=0, historical_input=320, historical_output=80),
        evidence_ids=[ev_model.id],
    )
    chk_verify = CheckRun(
        check_id="chk_verify_b",
        check_kind="witness.verify",
        target_ids=[member_b.target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=verify_status,
        execution_source=ExecutionSource.LIVE,
        reason_code=None if is_verified else "timeout",
        reasons=[] if is_verified else ["witness verifier timed out"],
        elapsed_ms=120 if is_verified else 15000,
        attempts=1,
        evidence_ids=[ev_verify.id],
    )
    f_model = FindingV2(
        finding_id="f_lsg302",
        check_id=chk_judge.check_id,
        target_ids=[joint.target_id],
        rule_id="LSG302",
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-MisformalizedWitnessed",
        layer=CheckLayer.L3_LLM,
        claim_kind=ClaimKind.ALIGNMENT,
        evidence_ids=[ev_model.id],
        severity=Severity.HIGH,
        title="Model reports concrete diverging witness on member B",
        detail="Candidate points to Joint.B at (0, 1)",
    )
    findings = [f_model]
    disps = [
        Disposition(
            finding_id=f_model.finding_id,
            action=DispositionAction.KEEP,
            effective_severity=Severity.HIGH,
        )
    ]
    b_findings: list[str] = []
    if is_verified:
        f_cert = FindingV2(
            finding_id="f_lsg301_b",
            check_id=chk_verify.check_id,
            target_ids=[member_b.target_id],
            rule_id="LSG301",
            sci_dimension=SCIDimension.SEMANTIC,
            sci_category="S-KernelRefutedNegation",
            layer=CheckLayer.L3_WITNESS,
            claim_kind=ClaimKind.NEGATION,
            evidence_ids=[ev_verify.id],
            severity=Severity.CRITICAL,
            title="Verified negation of target proposition Joint.B",
            detail="Kernel proved ¬ Joint.B independently of member A",
        )
        findings.append(f_cert)
        disps.append(
            Disposition(
                finding_id=f_cert.finding_id,
                action=DispositionAction.KEEP,
                effective_severity=Severity.CRITICAL,
            )
        )
        b_findings.append(f_cert.finding_id)

    max_sev = Severity.CRITICAL if is_verified else Severity.HIGH
    policy = _make_default_policy(fail_on=fail_on, on_incomplete=OnIncompletePolicy.AUTO)
    hit = policy.fail_on != "none" and max_sev.rank() >= policy.fail_on.rank()
    completeness = CompletenessStatus.COMPLETE if is_verified else CompletenessStatus.INCOMPLETE
    exit_code = 1 if hit else (3 if completeness == CompletenessStatus.INCOMPLETE and policy.fail_on != "none" else 0)

    report = AuditReportV2(
        run_id="run_joint_second_member",
        provenance=_make_provenance(),
        requested_targets=[res_a, res_b],
        targets=[member_a, member_b, joint],
        checks=[chk_judge, chk_verify],
        evidence=[ev_model, ev_verify],
        findings=findings,
        results=[
            TargetResult(
                target_id=member_a.target_id,
                check_ids=[],
                finding_ids=[],
                alignment=AlignmentStatus.NOT_REQUESTED,
            ),
            TargetResult(
                target_id=member_b.target_id,
                check_ids=[chk_verify.check_id],
                finding_ids=b_findings,
                alignment=AlignmentStatus.NOT_REQUESTED,
            ),
            TargetResult(
                target_id=joint.target_id,
                check_ids=[chk_judge.check_id],
                finding_ids=[f_model.finding_id],
                alignment=AlignmentStatus.MISFORMALIZED,
            ),
        ],
        errors=[],
        policy=policy,
        decision=Decision(
            completeness=completeness,
            alignment=AlignmentStatus.MISFORMALIZED,
            dispositions=disps,
            effective_findings=[d.finding_id for d in disps],
            max_severity=max_sev,
            threshold_hit=hit,
            exit_code=exit_code,
        ),
    )
    return report, candidate


def build_bad_external_check_fixture() -> AuditReportV2:
    """A2 fixture: external tool returned exit code 0 but corrupted JSON (incomplete, not pass)."""
    f_tgt = make_file_ref(project="proj_ext", path="src/Main.lean", snapshot=_d("snap_ext"))
    ev_ext = Evidence(
        id="ev_bad_ext",
        check_id="chk_ext_axiom",
        target_ids=[f_tgt.target_id],
        kind=EvidenceKind.EXTERNAL,
        claim=Claim(
            kind=ClaimKind.OBSERVED_FACT,
            statement="axiom-audit emitted malformed JSON despite exit code 0",
            subject_ids=[f_tgt.target_id],
        ),
        context_digest=_d("ctx_ext"),
        verification=VerificationStatus.UNKNOWN,
        detail=ExternalDetail(
            tool="axiom-audit",
            version="0.3.0",
            return_code=0,
            parse_status=ExternalParseStatus.INVALID,
        ),
    )
    chk_ext = CheckRun(
        check_id="chk_ext_axiom",
        check_kind="external.axiom_audit",
        target_ids=[f_tgt.target_id],
        layer=CheckLayer.EXTERNAL,
        required=True,
        status=CheckStatus.INCOMPLETE,
        execution_source=ExecutionSource.LIVE,
        reason_code="invalid_json",
        reasons=["malformed JSON payload from axiom-audit"],
        elapsed_ms=42,
        attempts=1,
        evidence_ids=[ev_ext.id],
    )
    return AuditReportV2(
        run_id="run_bad_external",
        provenance=_make_provenance(),
        requested_targets=[],
        targets=[f_tgt],
        checks=[chk_ext],
        evidence=[ev_ext],
        findings=[],
        results=[
            TargetResult(
                target_id=f_tgt.target_id,
                check_ids=[chk_ext.check_id],
                finding_ids=[],
                alignment=AlignmentStatus.NOT_REQUESTED,
            )
        ],
        errors=[
            Diagnostic(
                code="external_parse_invalid",
                message="axiom-audit output could not be parsed as valid JSON",
                impact=DiagnosticImpact.INCOMPLETE,
                target_id=f_tgt.target_id,
                check_id=chk_ext.check_id,
            )
        ],
        policy=_make_default_policy(fail_on=Severity.CRITICAL),
        decision=Decision(
            completeness=CompletenessStatus.INCOMPLETE,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[],
            effective_findings=[],
            max_severity=None,
            threshold_hit=False,
            exit_code=3,
        ),
    )


def build_missing_required_check_fixture() -> tuple[CheckSpec, CheckBatch, AuditReportV2]:
    """A2 fixture: planned required CheckSpec with no returned result -> incomplete/missing_result."""
    tgt = make_declaration_ref(
        project="proj_miss",
        path="src/Miss.lean",
        full_name="Miss.thm",
        snapshot=_d("snap_miss"),
        type_digest=_d("type_miss"),
    )
    spec = CheckSpec(
        check_id="chk_req_vacuity",
        check_kind="probe.vacuity",
        target_ids=[tgt.target_id],
        layer=CheckLayer.L2_PROBE,
        required=True,
        config_digest=_d("cfg_vacuity"),
    )
    empty_batch = CheckBatch()
    synthesized = CheckRun(
        check_id=spec.check_id,
        check_kind=spec.check_kind,
        target_ids=list(spec.target_ids),
        layer=spec.layer,
        required=spec.required,
        status=CheckStatus.INCOMPLETE,
        execution_source=ExecutionSource.NONE,
        reason_code="missing_result",
        reasons=["required check returned no CheckRun record at freeze time"],
        elapsed_ms=0,
        attempts=0,
        evidence_ids=[],
    )
    report = AuditReportV2(
        run_id="run_missing_required",
        provenance=_make_provenance(),
        requested_targets=[
            TargetResolution(
                request_id="req_miss",
                requested_name="Miss.thm",
                status=TargetResolutionStatus.RESOLVED,
                matched_ids=[tgt.target_id],
                candidate_ids=[tgt.target_id],
            )
        ],
        targets=[tgt],
        checks=[synthesized],
        evidence=[],
        findings=[],
        results=[
            TargetResult(
                target_id=tgt.target_id,
                check_ids=[synthesized.check_id],
                finding_ids=[],
                alignment=AlignmentStatus.NOT_REQUESTED,
            )
        ],
        errors=[],
        policy=_make_default_policy(fail_on=Severity.CRITICAL),
        decision=Decision(
            completeness=CompletenessStatus.INCOMPLETE,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[],
            effective_findings=[],
            max_severity=None,
            threshold_hit=False,
            exit_code=3,
        ),
    )
    return spec, empty_batch, report


def build_threshold_switch_fixture() -> tuple[AuditReportV2, AuditReportV2]:
    """A2 fixture: identical joint-root facts under critical (exit 3) vs high (exit 1)."""
    at_critical, _ = build_joint_second_member_candidate_fixture(
        fail_on=Severity.CRITICAL, verify_status=CheckStatus.INCOMPLETE
    )
    at_high, _ = build_joint_second_member_candidate_fixture(
        fail_on=Severity.HIGH, verify_status=CheckStatus.INCOMPLETE
    )
    return at_critical, at_high


def build_diff_pair_samples() -> tuple[AuditReportV2, AuditReportV2]:
    """Two distinct samples for the same diff_pair: structural risk vs verified separation."""
    base = make_declaration_ref(
        project="proj_diff",
        path="src/Spec.lean",
        full_name="Spec.thm",
        snapshot=_d("snap_base"),
        type_digest=_d("type_base"),
    )
    head = make_declaration_ref(
        project="proj_diff",
        path="src/Spec.lean",
        full_name="Spec.thm",
        snapshot=_d("snap_head"),
        type_digest=_d("type_head"),
    )
    pair = make_diff_pair_ref(project="proj_diff", base=base, head=head)
    prov = _make_provenance(git_base="origin/main", merge_base="abc123", head="def456")

    # Sample A: structural risk only (observed, NOT separated_proved)
    ev_struct = Evidence(
        id="ev_struct",
        check_id="chk_diff_struct",
        target_ids=[pair.target_id],
        kind=EvidenceKind.OBSERVATION,
        claim=Claim(
            kind=ClaimKind.RISK,
            statement="Signature AST changed structurally; equivalence not proved",
            subject_ids=[pair.target_id],
        ),
        context_digest=_d("ctx_diff_struct"),
        verification=VerificationStatus.OBSERVED,
        detail=ObservationDetail(
            predicate="diff_structural_change",
            version="2.0",
            location=Location(path="src/Spec.lean", line=10, column=1),
            input_digest=pair.snapshot,
        ),
    )
    f_struct = FindingV2(
        finding_id="f_struct_207",
        check_id="chk_diff_struct",
        target_ids=[pair.target_id],
        rule_id="LSG207",
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-StatementEquivalenceUnverifiedInPR",
        layer=CheckLayer.L2_PROBE,
        claim_kind=ClaimKind.RISK,
        evidence_ids=[ev_struct.id],
        severity=Severity.HIGH,
        title="Statement changed structurally without separation proof",
        detail="Cannot claim non-equivalence from structural diff alone",
    )
    chk_struct = CheckRun(
        check_id="chk_diff_struct",
        check_kind="diff.structural",
        target_ids=[pair.target_id],
        layer=CheckLayer.L2_PROBE,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        evidence_ids=[ev_struct.id],
    )
    structural_report = AuditReportV2(
        run_id="run_diff_structural_risk",
        provenance=prov,
        requested_targets=[],
        targets=[base, head, pair],
        checks=[chk_struct],
        evidence=[ev_struct],
        findings=[f_struct],
        results=[
            TargetResult(
                target_id=pair.target_id,
                check_ids=[chk_struct.check_id],
                finding_ids=[f_struct.finding_id],
                alignment=AlignmentStatus.NOT_REQUESTED,
            )
        ],
        errors=[],
        policy=_make_default_policy(fail_on=Severity.HIGH),
        decision=Decision(
            completeness=CompletenessStatus.COMPLETE,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[
                Disposition(
                    finding_id=f_struct.finding_id,
                    action=DispositionAction.KEEP,
                    effective_severity=Severity.HIGH,
                )
            ],
            effective_findings=[f_struct.finding_id],
            max_severity=Severity.HIGH,
            threshold_hit=True,
            exit_code=1,
        ),
    )

    # Sample B: kernel-verified separation ¬(H ↔ B)
    sep_goal = _d("goal_sep_pair")
    ev_sep = Evidence(
        id="ev_sep",
        check_id="chk_diff_sep",
        target_ids=[pair.target_id],
        kind=EvidenceKind.RELATION,
        claim=Claim(
            kind=ClaimKind.SEPARATION,
            statement="Verified ¬(Head ↔ Base)",
            goal_digest=sep_goal,
            direction=ClaimDirection.NONE,
            subject_ids=[pair.target_id],
        ),
        context_digest=_d("ctx_diff_sep"),
        verification=VerificationStatus.VERIFIED,
        artifact_ref="artifacts/sep.lean",
        artifact_digest=_d("art_sep"),
        proof=_make_qualified_receipt(pair.target_id, sep_goal),
        detail=ProofDetail(obligation="¬(Head ↔ Base)", failure_code=None),
    )
    f_sep = FindingV2(
        finding_id="f_sep_207",
        check_id="chk_diff_sep",
        target_ids=[pair.target_id],
        rule_id="LSG207",
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-StatementDivergedInPR",
        layer=CheckLayer.L2_PROBE,
        claim_kind=ClaimKind.SEPARATION,
        evidence_ids=[ev_sep.id],
        severity=Severity.CRITICAL,
        title="Modified theorem statement is provably non-equivalent to base",
        detail="Kernel verified ¬(Head ↔ Base)",
    )
    chk_sep = CheckRun(
        check_id="chk_diff_sep",
        check_kind="diff.separation",
        target_ids=[pair.target_id],
        layer=CheckLayer.L2_PROBE,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
        evidence_ids=[ev_sep.id],
    )
    separated_report = AuditReportV2(
        run_id="run_diff_separated_proof",
        provenance=prov,
        requested_targets=[],
        targets=[base, head, pair],
        checks=[chk_sep],
        evidence=[ev_sep],
        findings=[f_sep],
        results=[
            TargetResult(
                target_id=pair.target_id,
                check_ids=[chk_sep.check_id],
                finding_ids=[f_sep.finding_id],
                alignment=AlignmentStatus.NOT_REQUESTED,
            )
        ],
        errors=[],
        policy=_make_default_policy(fail_on=Severity.CRITICAL),
        decision=Decision(
            completeness=CompletenessStatus.COMPLETE,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[
                Disposition(
                    finding_id=f_sep.finding_id,
                    action=DispositionAction.KEEP,
                    effective_severity=Severity.CRITICAL,
                )
            ],
            effective_findings=[f_sep.finding_id],
            max_severity=Severity.CRITICAL,
            threshold_hit=True,
            exit_code=1,
        ),
    )
    return structural_report, separated_report


# ---------------------------------------------------------------------------
# 4. Tests
# ---------------------------------------------------------------------------


def test_review_17_manifest_is_complete_and_unique() -> None:
    assert len(REVIEW_17_MANIFEST) == 17
    ids = [entry["case_id"] for entry in REVIEW_17_MANIFEST]
    tests = [entry["source_test"] for entry in REVIEW_17_MANIFEST]
    assert len(set(ids)) == 17
    assert len(set(tests)) == 17
    owners = {entry["owner_ticket"] for entry in REVIEW_17_MANIFEST}
    assert owners == {"B1", "B2", "B3", "C1", "C2", "C3", "D1", "D2"}
    assert "test_coverage[A.ltSucc]" in tests
    assert "test_coverage[B.ltSucc,B.missing]" in tests
    assert "test_roots" in tests
    assert "test_directory_roots" in tests


def test_no_circular_imports_and_clean_layering() -> None:
    code = (
        "import sys; "
        "import lean_faith.audit_result as ar; "
        "import lean_faith.ir as ir; "
        "forbidden = {'lean_faith.pipeline','lean_faith.cli','lean_faith.llm_auditor',"
        "'lean_faith.mcp_server','lean_faith.lean_runner','lean_faith.bench',"
        "'lean_faith.coverage','lean_faith.git_diff','lean_faith.ecosystem'}; "
        "leaked = sorted(forbidden & set(sys.modules)); "
        "assert not leaked, f'Unexpected imports: {leaked}'; "
        "assert ar.AUDIT_SCHEMA_VERSION == '2.0'; "
        "assert hasattr(ir, 'AuditReport') and hasattr(ir, 'DeclIR') and hasattr(ir, 'DynamicProbeSummary')"
    )
    proc = subprocess.run(
        [sys.executable, "-c", code],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr or proc.stdout


def test_v1_baseline_compat_snapshots() -> None:
    clean = AuditReport(
        lean_version="4.38.0-rc2",
        target="examples/Demo.lean",
        results=[
            DeclAuditResult(
                decl_name="Demo.add_pos",
                file_path="examples/Demo.lean",
                lifecycle_stage="post-proof",
                fingerprint=_d("fp_demo"),
                pretty_type="∀ n : Nat, n < n + 1",
                probe_status="complete",
                dynamic_probes=DynamicProbeSummary(
                    ran=True, probe_status="complete", vacuity_checked=True
                ),
                llm_verdict=LLMVerdict(ran=False, verdict="SKIPPED"),
            )
        ],
    )
    dumped = clean.model_dump(mode="json")
    assert list(dumped.keys()) == V1_COMPAT_SNAPSHOTS["v1_report_keys"]
    assert list(dumped["results"][0].keys()) == V1_COMPAT_SNAPSHOTS["v1_result_keys"]

    sarif = json.loads(render_sarif(clean))
    assert sarif["version"] == V1_COMPAT_SNAPSHOTS["sarif_version"]
    assert sarif["runs"][0]["tool"]["driver"]["name"] == V1_COMPAT_SNAPSHOTS["sarif_tool_name"]

    srv = build_mcp_server()
    tools = asyncio.run(srv.list_tools())
    actual_tools = [
        {
            "name": t.name,
            "required": t.inputSchema.get("required", []),
            "properties": list(t.inputSchema.get("properties", {}).keys()),
        }
        for t in tools
    ]
    assert actual_tools == V1_COMPAT_SNAPSHOTS["mcp_tools"]

    def _exit_of(rep: AuditReport, fail_on: str, inc: bool | None = None) -> int:
        try:
            _check_exit_code(rep, fail_on, fail_on_incomplete=inc)
            return 0
        except typer.Exit as exc:
            return exc.exit_code

    fatal_r = AuditReport(target="examples/Bad.lean", errors=["parse error"])
    inc_r = AuditReport(
        target="examples/Inc.lean",
        results=[
            DeclAuditResult(
                decl_name="d",
                file_path="examples/Inc.lean",
                lifecycle_stage="post-proof",
                fingerprint="fp",
                pretty_type="True",
                probe_status="incomplete",
                incomplete_probes=["vacuity"],
                dynamic_probes=DynamicProbeSummary(
                    ran=True, probe_status="incomplete", incomplete_reasons=["timeout"]
                ),
            )
        ],
    )
    crit_r = AuditReport(
        target="examples/Crit.lean",
        results=[
            DeclAuditResult(
                decl_name="d",
                file_path="examples/Crit.lean",
                lifecycle_stage="post-proof",
                fingerprint="fp",
                pretty_type="False",
                probe_status="complete",
                findings=[
                    Finding(
                        rule_id="LSG201",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-Vacuous",
                        title="Vacuous",
                        detail="detail",
                        machine_verified=True,
                    )
                ],
            )
        ],
    )
    actual_exits = {
        "clean_none": _exit_of(clean, "none"),
        "clean_crit": _exit_of(clean, "critical"),
        "fatal_none": _exit_of(fatal_r, "none"),
        "inc_none_auto": _exit_of(inc_r, "none"),
        "inc_none_force": _exit_of(inc_r, "none", True),
        "inc_crit_auto": _exit_of(inc_r, "critical"),
        "inc_crit_allow": _exit_of(inc_r, "critical", False),
        "crit_crit": _exit_of(crit_r, "critical"),
        "crit_none": _exit_of(crit_r, "none"),
    }
    assert actual_exits == V1_COMPAT_SNAPSHOTS["exit_codes"]


def test_mcp_tool_return_shape_snapshot(tmp_path: Path) -> None:
    lean_file = tmp_path / "Demo.lean"
    lean_file.write_text("theorem t : True := trivial\n", encoding="utf-8")
    mock_decl = DeclIR(declName="Demo.t", kind="theorem", prettyType="True")
    mock_probe = ProbeOutput(ok=True, declarations=[mock_decl])
    mock_summary = DynamicProbeSummary(ran=True, probe_status="complete", vacuity_checked=True)

    srv = build_mcp_server()
    with (
        patch("lean_faith.mcp_server.extract_file_ir", return_value=mock_probe),
        patch("lean_faith.mcp_server.run_dynamic_probes", return_value=(mock_summary, [])),
    ):
        res_list = asyncio.run(
            srv.call_tool(
                "check_vacuity_and_negation",
                {"file_path": str(lean_file), "decl_name": "Demo.t"},
            )
        )
    content = res_list[0] if isinstance(res_list, list) else res_list[0][0]
    payload = json.loads(content.text)
    assert set(payload.keys()) == {
        "ok",
        "status",
        "probe_status",
        "incomplete_probes",
        "incomplete_reasons",
        "decl_name",
        "probes",
        "findings",
    }
    assert payload["ok"] is True
    assert payload["status"] == "COMPLETE"


def test_a2_sample_builders_and_fixtures_are_valid() -> None:
    minimal = build_minimal_complete_report()
    assert_valid_audit_report_v2(minimal)
    assert minimal.schema_version == AUDIT_SCHEMA_VERSION
    assert minimal.decision.exit_code == 0

    partial = build_partial_incomplete_report()
    assert_valid_audit_report_v2(partial)
    assert partial.decision.completeness == CompletenessStatus.INCOMPLETE
    assert partial.decision.exit_code == 3

    fatal = build_fatal_failure_report()
    assert_valid_audit_report_v2(fatal)
    assert fatal.decision.completeness == CompletenessStatus.FATAL
    assert fatal.decision.max_severity == Severity.HIGH
    assert fatal.decision.exit_code == 2

    joint_inc, cand = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.INCOMPLETE)
    assert_valid_audit_report_v2(joint_inc)
    joint_target = next(t for t in joint_inc.targets if t.kind == TargetKind.JOINT)
    assert cand.member_id == joint_target.member_ids[1]
    assert joint_inc.decision.exit_code == 3

    joint_ver, _ = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.COMPLETED)
    assert_valid_audit_report_v2(joint_ver, trust_mode="live_verifier")
    assert joint_ver.decision.max_severity == Severity.CRITICAL
    assert joint_ver.decision.exit_code == 1

    bad_ext = build_bad_external_check_fixture()
    assert_valid_audit_report_v2(bad_ext)
    assert bad_ext.decision.completeness == CompletenessStatus.INCOMPLETE
    assert bad_ext.decision.exit_code == 3

    spec, batch, missing_rep = build_missing_required_check_fixture()
    assert spec.required is True
    assert batch.checks == []
    assert_valid_audit_report_v2(missing_rep)
    assert missing_rep.checks[0].reason_code == "missing_result"
    assert missing_rep.decision.exit_code == 3

    at_crit, at_high = build_threshold_switch_fixture()
    assert_valid_audit_report_v2(at_crit)
    assert_valid_audit_report_v2(at_high)
    assert at_crit.decision.exit_code == 3
    assert at_high.decision.exit_code == 1
    assert at_crit.checks == at_high.checks
    assert at_crit.findings == at_high.findings

    struct_rep, sep_rep = build_diff_pair_samples()
    assert_valid_audit_report_v2(struct_rep)
    assert_valid_audit_report_v2(sep_rep, trust_mode="live_verifier")
    assert struct_rep.evidence[0].verification == VerificationStatus.OBSERVED
    assert sep_rep.evidence[0].verification == VerificationStatus.VERIFIED
    assert struct_rep.targets[2].target_id == sep_rep.targets[2].target_id


def test_valid_roundtrip_and_forward_compatible_extension() -> None:
    minimal = build_minimal_complete_report()
    raw_minimal = dump_audit_report_v2(minimal)
    reloaded = parse_audit_report_v2(raw_minimal)
    assert reloaded == minimal
    assert reloaded.schema_version == "2.0"
    assert reloaded.provenance.tool_version == __version__

    # Same-major minor bump + unknown non-semantic extension field are allowed
    data = json.loads(raw_minimal)
    data["schema_version"] = "2.1"
    data["x_non_semantic_note"] = {"origin": "future-minor"}
    reloaded_minor = parse_audit_report_v2(data)
    assert reloaded_minor.schema_version == "2.1"

    # Live report with verified proof round-trips under live_verifier and strips cleanly for import
    _, sep_rep = build_diff_pair_samples()
    raw_sep = dump_audit_report_v2(sep_rep)
    assert parse_audit_report_v2(raw_sep, trust_mode="live_verifier") == sep_rep

    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(raw_sep)  # default trust_mode="imported"
    assert any(i.code == "untrusted_verified_import" and i.id == "ev_sep" for i in exc_info.value.issues)

    downgraded = strip_live_certifications(sep_rep)
    assert downgraded.evidence[0].verification == VerificationStatus.UNKNOWN


def test_canonical_helpers_and_constructors() -> None:
    assert canonical_json({"b": 1, "a": "数"}) == '{"a":"数","b":1}'
    assert canonical_digest({"b": 1, "a": 2}) == canonical_digest({"a": 2, "b": 1})
    with pytest.raises(ValueError):
        canonical_json({"x": float("nan")})

    assert normalize_rel_path("./src\\Demo.lean") == "src/Demo.lean"
    for bad_path in ["/abs/Demo.lean", "C:/Demo.lean", "../escape.lean", ""]:
        with pytest.raises(ValueError):
            normalize_rel_path(bad_path)

    anchor = make_anonymous_anchor("src/Ex.lean", line=12, column=3, ordinal=0, syntax_digest=_d("syn"))
    anon_decl = make_declaration_ref(
        project="p",
        path="src/Ex.lean",
        snapshot=_d("s1"),
        anonymous_anchor=anchor,
    )
    assert anon_decl.full_name is None
    assert anon_decl.anonymous_anchor == anchor

    with pytest.raises(ValueError):
        make_anonymous_anchor("src/Ex.lean", line=0, column=1, ordinal=0, syntax_digest=_d("syn"))

    a = make_declaration_ref(project="p", path="a.lean", full_name="A", snapshot=_d("sa"))
    b = make_declaration_ref(project="p", path="b.lean", full_name="B", snapshot=_d("sb"))
    joint = make_joint_ref(project="p", request_ids=["r1", "r2", "r3"], members=[b, a, b])
    assert joint.request_ids == ["r1", "r2", "r3"]
    assert joint.member_ids == [b.target_id, a.target_id]

    pair = make_diff_pair_ref(project="p", base=a, head=b)
    assert pair.base_id == a.target_id and pair.head_id == b.target_id
    with pytest.raises(ValueError):
        make_diff_pair_ref(project="p", base=None, head=None)
    with pytest.raises(ValueError):
        make_diff_pair_ref(project="p", base=a, head=a)


def test_inter_module_model_types_and_raw_prompt_excluded() -> None:
    req = ModelRequest(
        stage=ModelStage.TRANSLATE,
        request_digest=_d("req"),
        prompt_digest=_d("prompt"),
        input_digest=_d("input"),
        protocol_digest=_d("proto"),
        provider="openai",
        model="gpt-test",
        template_version="v2",
        sample_index=0,
        requested_samples=1,
        raw_prompt="SECRET_PROMPT_DO_NOT_SERIALIZE",
    )
    assert "SECRET_PROMPT_DO_NOT_SERIALIZE" not in req.model_dump_json()

    tr_res = ModelResult(
        request_digest=_d("req"),
        stage=ModelStage.TRANSLATE,
        source=ModelSource.LIVE,
        usage=Usage(new_input=10, new_output=5),
        validated_payload=Translation(text="For all n, n = n."),
    )
    assert tr_res.stage == ModelStage.TRANSLATE

    jg_res = ModelResult(
        request_digest=_d("req_j"),
        stage=ModelStage.JUDGE,
        source=ModelSource.CACHE,
        usage=Usage(new_input=0, new_output=0, historical_input=20, historical_output=8),
        validated_payload=Judgement(
            verdict=ModelVerdict.UNDECIDABLE,
            summary="Missing definition",
            sci_category="S-MissingContext",
            missing_context=["Foo.bar"],
        ),
        raw_findings=[
            FindingDraft(
                stable_key=_d("fd"),
                rule_id="LSG304",
                severity=Severity.INFO,
                title="Undecidable",
                detail="Missing context",
            )
        ],
    )
    assert jg_res.raw_findings[0].rule_id == "LSG304"

    with pytest.raises(ValueError):
        ModelResult(
            request_digest=_d("req_bad"),
            stage=ModelStage.JUDGE,
            source=ModelSource.LIVE,
            usage=Usage(),
            validated_payload=Translation(text="wrong payload type"),
        )


def test_negative_schema_version_duplicates_and_enums() -> None:
    raw = dump_audit_report_v2(build_minimal_complete_report())

    for bad_ver in ("1.0", "3.0", "2", "v2.0"):
        data = json.loads(raw)
        data["schema_version"] = bad_ver
        with pytest.raises(ContractValidationError):
            parse_audit_report_v2(data)

    # Duplicate JSON key
    dup_json = raw.replace('"run_id":', '"run_id": "x", "run_id":', 1)
    with pytest.raises(ContractValidationError) as exc_dup:
        parse_json_no_duplicates(dup_json)
    assert exc_dup.value.issues[0].code == "duplicate_json_key"

    # Non-finite JSON number
    with pytest.raises(ContractValidationError) as exc_nan:
        parse_json_no_duplicates('{"elapsed_ms": NaN}')
    assert exc_nan.value.issues[0].code == "non_finite_number"

    # Missing required nullable key
    missing_empty = json.loads(raw)
    del missing_empty["empty_reason"]
    with pytest.raises(ContractValidationError) as exc_miss:
        parse_audit_report_v2(missing_empty)
    assert any(i.field == "empty_reason" and i.code == "missing_required_field" for i in exc_miss.value.issues)

    # Unknown decision enum
    bad_enum = json.loads(raw)
    bad_enum["decision"]["completeness"] = "almost_done"
    with pytest.raises(ContractValidationError):
        parse_audit_report_v2(bad_enum)


def test_negative_duplicate_ids_and_dangling_refs_and_cycles() -> None:
    base_rep = build_minimal_complete_report()
    tgt = base_rep.targets[0]

    # Duplicate request_id rejected; duplicate requested_name with distinct request_id allowed
    dup_req_rep = base_rep.model_copy(
        update={"requested_targets": [base_rep.requested_targets[0], base_rep.requested_targets[0]]}
    )
    issues = validate_audit_report_v2(dup_req_rep)
    assert any(i.code == "duplicate_id" and "request_id" in i.field and i.id == "req_1" for i in issues)

    same_name_distinct_id = base_rep.model_copy(
        update={
            "requested_targets": [
                base_rep.requested_targets[0],
                base_rep.requested_targets[0].model_copy(update={"request_id": "req_2"}),
            ]
        }
    )
    assert validate_audit_report_v2(same_name_distinct_id) == []

    # Dangling joint member
    missing_member_joint = TargetRef(
        target_id="tgt_joint_bad",
        stable_key=_d("sk_jb"),
        kind=TargetKind.JOINT,
        project="proj_demo",
        snapshot=_d("snap_jb"),
        snapshot_complete=False,
        member_ids=[tgt.target_id, "tgt_ghost"],
        request_ids=["req_1"],
    )
    bad_joint_rep = base_rep.model_copy(update={"targets": [tgt, missing_member_joint]})
    issues = validate_audit_report_v2(bad_joint_rep)
    assert any(i.code == "dangling_member" and i.id == "tgt_ghost" for i in issues)

    # Dangling evidence reference & reverse link mismatch
    bad_check = base_rep.checks[0].model_copy(update={"evidence_ids": ["ev_missing"]})
    bad_ref_rep = base_rep.model_copy(update={"checks": [bad_check]})
    issues = validate_audit_report_v2(bad_ref_rep)
    assert any(i.code == "dangling_evidence" and i.id == "ev_missing" for i in issues)
    assert any(i.code == "reverse_link_mismatch" and i.id == "ev_obs_1" for i in issues)

    # Cyclic composite targets
    j1 = TargetRef(
        target_id="tgt_j1",
        stable_key=_d("sk_j1"),
        kind=TargetKind.JOINT,
        project="proj_demo",
        snapshot=_d("snap_j1"),
        snapshot_complete=True,
        member_ids=["tgt_j2"],
        request_ids=[],
    )
    j2 = TargetRef(
        target_id="tgt_j2",
        stable_key=_d("sk_j2"),
        kind=TargetKind.JOINT,
        project="proj_demo",
        snapshot=_d("snap_j2"),
        snapshot_complete=True,
        member_ids=["tgt_j1"],
        request_ids=[],
    )
    cyc_rep = base_rep.model_copy(update={"targets": [tgt, j1, j2]})
    issues = validate_audit_report_v2(cyc_rep)
    assert any(i.code == "cyclic_target" for i in issues)


def test_negative_cross_snapshot_reverse_evidence_and_conflicts() -> None:
    # Cross-snapshot kernel proof
    t_old = make_declaration_ref(project="p", path="a.lean", full_name="A", snapshot=_d("snap_old"))
    t_new = make_declaration_ref(project="p", path="a.lean", full_name="A", snapshot=_d("snap_new"))
    goal = _d("goal_neg_A")
    ev_cross = Evidence(
        id="ev_cross",
        check_id="chk_v",
        target_ids=[t_new.target_id],
        kind=EvidenceKind.KERNEL,
        claim=Claim(
            kind=ClaimKind.NEGATION,
            statement="¬A",
            goal_digest=goal,
            subject_ids=[t_new.target_id],
        ),
        context_digest=_d("ctx_v"),
        verification=VerificationStatus.VERIFIED,
        artifact_ref="artifacts/cross.lean",
        artifact_digest=_d("art_cross"),
        proof=_make_qualified_receipt(t_old.target_id, goal),
        detail=ProofDetail(obligation="¬A"),
    )
    chk_v = CheckRun(
        check_id="chk_v",
        check_kind="witness.verify",
        target_ids=[t_new.target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
        evidence_ids=[ev_cross.id],
    )
    facts = AuditFacts(
        run_id="run_cross",
        provenance=_make_provenance(),
        targets=[t_old, t_new],
        checks=[chk_v],
        evidence=[ev_cross],
    )
    issues = validate_audit_facts(facts, trust_mode="live_verifier")
    assert any(i.code == "cross_snapshot_proof" and i.id == t_old.target_id for i in issues)

    # Reverse / invalid direction claims
    with pytest.raises(ValueError):
        Claim(
            kind=ClaimKind.IMPLICATION,
            statement="H → B",
            direction=ClaimDirection.NONE,
            subject_ids=["t1"],
        )
    with pytest.raises(ValueError):
        Claim(
            kind=ClaimKind.SEPARATION,
            statement="¬(H ↔ B)",
            direction=ClaimDirection.HEAD_TO_BASE,
            subject_ids=["t1"],
        )

    # Forged verified on model / numeric / sorryAx receipt / credential artifact_ref
    with pytest.raises(ValueError):
        Evidence(
            id="ev_fake_model",
            check_id="c",
            target_ids=["t"],
            kind=EvidenceKind.MODEL,
            claim=Claim(kind=ClaimKind.ALIGNMENT, statement="ok", subject_ids=["t"]),
            context_digest=_d("c"),
            verification=VerificationStatus.VERIFIED,
            detail=ModelDetail(stage=ModelStage.JUDGE, verdict=ModelVerdict.ALIGNED, request_digest=_d("r")),
        )
    with pytest.raises(ValueError):
        Evidence(
            id="ev_fake_obs_num",
            check_id="c",
            target_ids=["t"],
            kind=EvidenceKind.NUMERIC,
            claim=Claim(kind=ClaimKind.NUMERIC_CANDIDATE, statement="ok", subject_ids=["t"]),
            context_digest=_d("c"),
            verification=VerificationStatus.OBSERVED,
            detail=NumericDetail(input_digest=_d("i"), environment_digest=_d("e"), precision_bits=53),
        )
    with pytest.raises(ValueError):
        Evidence(
            id="ev_sorry_proof",
            check_id="c",
            target_ids=["t"],
            kind=EvidenceKind.KERNEL,
            claim=Claim(kind=ClaimKind.NEGATION, statement="¬t", goal_digest=goal, subject_ids=["t"]),
            context_digest=_d("c"),
            verification=VerificationStatus.VERIFIED,
            proof=_make_qualified_receipt("t", goal, axioms=["sorryAx"]),
            detail=ProofDetail(obligation="¬t"),
        )
    with pytest.raises(ValueError):
        Evidence(
            id="ev_cred",
            check_id="c",
            target_ids=["t"],
            kind=EvidenceKind.OBSERVATION,
            claim=Claim(kind=ClaimKind.OBSERVED_FACT, statement="ok", subject_ids=["t"]),
            context_digest=_d("c"),
            verification=VerificationStatus.OBSERVED,
            artifact_ref="logs/out.txt?api_key=secret123",
            artifact_digest=_d("art"),
            detail=ObservationDetail(predicate="p", version="1", input_digest=_d("in")),
        )

    # Evidence conflict: bidirectional implication + separation verified under same env
    pair = make_diff_pair_ref(project="p", base=t_old, head=t_new)
    env_d = _d("same_env")
    evs = []
    eids = []
    for eid, ck, cdir in [
        ("ev_fwd", ClaimKind.IMPLICATION, ClaimDirection.HEAD_TO_BASE),
        ("ev_bwd", ClaimKind.IMPLICATION, ClaimDirection.BASE_TO_HEAD),
        ("ev_sep_c", ClaimKind.SEPARATION, ClaimDirection.NONE),
    ]:
        g = _d(eid)
        evs.append(
            Evidence(
                id=eid,
                check_id="chk_rel",
                target_ids=[pair.target_id],
                kind=EvidenceKind.RELATION,
                claim=Claim(kind=ck, statement=eid, goal_digest=g, direction=cdir, subject_ids=[pair.target_id]),
                context_digest=_d("ctx_" + eid),
                verification=VerificationStatus.VERIFIED,
                artifact_ref=f"artifacts/{eid}.lean",
                artifact_digest=_d("art_" + eid),
                proof=_make_qualified_receipt(pair.target_id, g, env_digest=env_d),
                detail=ProofDetail(obligation=eid),
            )
        )
        eids.append(eid)
    conflict_facts = AuditFacts(
        run_id="run_conflict",
        provenance=_make_provenance(git_base="main"),
        targets=[t_old, t_new, pair],
        checks=[
            CheckRun(
                check_id="chk_rel",
                check_kind="diff.equiv",
                target_ids=[pair.target_id],
                layer=CheckLayer.L2_PROBE,
                required=True,
                status=CheckStatus.COMPLETED,
                execution_source=ExecutionSource.LIVE,
                attempts=1,
                evidence_ids=eids,
            )
        ],
        evidence=evs,
    )
    conflict_issues = validate_audit_facts(conflict_facts, trust_mode="live_verifier")
    assert any(i.code == "evidence_conflict" and i.id == pair.target_id for i in conflict_issues)


def test_negative_decision_inconsistency_and_lsg301_gate() -> None:
    rep = build_fatal_failure_report()
    bad_dec = rep.model_copy(update={"decision": rep.decision.model_copy(update={"exit_code": 0})})
    issues = validate_audit_report_v2(bad_dec)
    assert any(i.code == "decision_inconsistent" and i.field == "decision.exit_code" for i in issues)

    # Empty no_changes with finding rejected
    bad_empty = rep.model_copy(update={"empty_reason": EmptyReason.NO_CHANGES})
    assert any(i.code == "invalid_empty_reason" for i in validate_audit_report_v2(bad_empty))

    # LSG301 backed only by unverified model evidence rejected
    joint_inc, _ = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.INCOMPLETE)
    ev_m = joint_inc.evidence[0]
    f_fake_301 = FindingV2(
        finding_id="f_fake_301",
        check_id=ev_m.check_id,
        target_ids=ev_m.target_ids,
        rule_id="LSG301",
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-FakeRefutation",
        layer=CheckLayer.L3_LLM,
        claim_kind=ClaimKind.ALIGNMENT,
        evidence_ids=[ev_m.id],
        severity=Severity.CRITICAL,
        title="Fake LSG301 from model",
        detail="Must be rejected",
    )
    fake_rep = joint_inc.model_copy(update={"findings": [*joint_inc.findings, f_fake_301]})
    issues = validate_audit_report_v2(fake_rep)
    assert any(i.code == "lsg301_unverified_negation" and i.id == "f_fake_301" for i in issues)


# ---------------------------------------------------------------------------
# Acceptance-fix regression tests (proof ownership, integrity, completeness,
# wire validation, import boundary, and strip_live_certifications projection)
# ---------------------------------------------------------------------------


def _joint_completed_payload() -> tuple[dict[str, object], str, str, str]:
    report, _ = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.COMPLETED)
    raw = report.model_dump(mode="json")
    assert parse_audit_report_v2(raw, trust_mode="live_verifier") == report
    member_a = next(t["target_id"] for t in raw["targets"] if t["full_name"] == "Joint.A")
    member_b = next(t["target_id"] for t in raw["targets"] if t["full_name"] == "Joint.B")
    joint_id = next(t["target_id"] for t in raw["targets"] if t["kind"] == "joint")
    return raw, member_a, member_b, joint_id


def test_acceptance_fix_group1_proof_and_result_ownership() -> None:
    # 1a. Expanding verify check/evidence/claim to [B, A] and moving LSG301 to A
    # while keeping proof.formal_target_id == B must be rejected.
    raw, member_a, member_b, joint_id = _joint_completed_payload()
    data = copy.deepcopy(raw)
    chk_v = next(c for c in data["checks"] if c["check_id"] == "chk_verify_b")
    chk_v["target_ids"] = [member_b, member_a]
    ev_v = next(e for e in data["evidence"] if e["id"] == "ev_verify_b")
    ev_v["target_ids"] = [member_b, member_a]
    ev_v["claim"]["subject_ids"] = [member_b, member_a]
    assert ev_v["proof"]["formal_target_id"] == member_b
    f_301 = next(f for f in data["findings"] if f["finding_id"] == "f_lsg301_b")
    f_301["target_ids"] = [member_a]
    res_a = next(r for r in data["results"] if r["target_id"] == member_a)
    res_b = next(r for r in data["results"] if r["target_id"] == member_b)
    res_a["check_ids"].append("chk_verify_b")
    res_a["finding_ids"].append("f_lsg301_b")
    res_b["finding_ids"] = []
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    codes = {i.code for i in exc_info.value.issues}
    assert {"kernel_proof_multi_target", "lsg301_unverified_negation"} <= codes

    # 1b. Moving only B's finding_id into A's TargetResult must be rejected.
    data = copy.deepcopy(raw)
    res_a = next(r for r in data["results"] if r["target_id"] == member_a)
    res_b = next(r for r in data["results"] if r["target_id"] == member_b)
    res_a["finding_ids"].append("f_lsg301_b")
    res_b["finding_ids"] = []
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    codes = {i.code for i in exc_info.value.issues}
    assert "result_finding_target_mismatch" in codes
    assert "missing_result_finding" in codes

    # 1c. Wrong result.check_ids target ownership must be rejected.
    data = copy.deepcopy(raw)
    res_a = next(r for r in data["results"] if r["target_id"] == member_a)
    res_a["check_ids"].append("chk_verify_b")
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    assert any(i.code == "result_check_target_mismatch" for i in exc_info.value.issues)

    # 1d. Omitting TargetResult for actually audited target (member_b or joint) is rejected.
    for omitted_tid in (member_b, joint_id):
        data = copy.deepcopy(raw)
        data["results"] = [r for r in data["results"] if r["target_id"] != omitted_tid]
        with pytest.raises(ContractValidationError) as exc_info:
            parse_audit_report_v2(data, trust_mode="live_verifier")
        assert any(
            i.code == "missing_target_result" and i.id == omitted_tid
            for i in exc_info.value.issues
        )

    # 1e. Positive control: diff endpoints (base/head) and ambiguous candidates may omit TargetResult.
    _, sep_rep = build_diff_pair_samples()
    assert_valid_audit_report_v2(sep_rep, trust_mode="live_verifier")
    pair_ids = {t.target_id for t in sep_rep.targets if t.kind == TargetKind.DIFF_PAIR}
    assert {r.target_id for r in sep_rep.results} == pair_ids

    cand1 = make_declaration_ref(project="p", path="a.lean", full_name="Ns.dup1", snapshot=_d("c1"))
    cand2 = make_declaration_ref(project="p", path="b.lean", full_name="Ns.dup2", snapshot=_d("c2"))
    ambig_facts = AuditReportV2(
        run_id="run_ambig_only",
        provenance=_make_provenance(),
        requested_targets=[
            TargetResolution(
                request_id="r_ambig",
                requested_name="dup",
                status=TargetResolutionStatus.AMBIGUOUS,
                matched_ids=[],
                candidate_ids=[cand1.target_id, cand2.target_id],
                reason="multiple declarations matched",
            )
        ],
        targets=[cand1, cand2],
        checks=[],
        evidence=[],
        findings=[],
        results=[],
        errors=[],
        policy=_make_default_policy(fail_on=Severity.HIGH),
        decision=Decision(
            completeness=CompletenessStatus.FATAL,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[],
            effective_findings=[],
            max_severity=None,
            threshold_hit=False,
            exit_code=2,
        ),
    )
    assert_valid_audit_report_v2(ambig_facts)


def test_acceptance_fix_group2_identity_execution_and_artifact_integrity() -> None:
    raw, _, member_b, _ = _joint_completed_payload()

    # Positive control: real fallback execution path with attempts >= 1 is allowed.
    data_fb = copy.deepcopy(raw)
    chk_fb = next(c for c in data_fb["checks"] if c["check_id"] == "chk_verify_b")
    chk_fb["execution_source"] = "fallback"
    chk_fb["attempts"] = 1
    parsed_fb = parse_audit_report_v2(data_fb, trust_mode="live_verifier")
    assert next(c for c in parsed_fb.checks if c.check_id == "chk_verify_b").execution_source == ExecutionSource.FALLBACK

    # 2a. Mutating B's snapshot while retaining old target_id must be rejected.
    data = copy.deepcopy(raw)
    tgt_b = next(t for t in data["targets"] if t["target_id"] == member_b)
    tgt_b["snapshot"] = _d("tampered_snap_B")
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    codes = {i.code for i in exc_info.value.issues}
    assert {"target_id_mismatch", "joint_snapshot_mismatch"} <= codes

    # 2b. Reversing joint.member_ids while keeping original request_ids and digests must be rejected.
    data = copy.deepcopy(raw)
    joint_t = next(t for t in data["targets"] if t["kind"] == "joint")
    joint_t["member_ids"] = list(reversed(joint_t["member_ids"]))
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    codes = {i.code for i in exc_info.value.issues}
    assert {
        "joint_member_order_mismatch",
        "joint_snapshot_mismatch",
        "target_stable_key_mismatch",
    } <= codes

    # 2c. Changing proof.policy_digest must be rejected.
    data = copy.deepcopy(raw)
    ev_v = next(e for e in data["evidence"] if e["id"] == "ev_verify_b")
    ev_v["proof"]["policy_digest"] = _d("tampered_policy")
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    assert any(i.code == "proof_policy_digest_mismatch" for i in exc_info.value.issues)

    # 2d. Changing proof check to cache with attempts=0 must be rejected.
    data = copy.deepcopy(raw)
    chk_v = next(c for c in data["checks"] if c["check_id"] == "chk_verify_b")
    chk_v["execution_source"] = "cache"
    chk_v["attempts"] = 0
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    codes = {i.code for i in exc_info.value.issues}
    assert "verified_execution_source_forbidden" in codes
    assert "verified_check_zero_attempts" in codes

    # 2e. Deleting both artifact_ref and artifact_digest under replay_allowed must be rejected.
    data = copy.deepcopy(raw)
    ev_v = next(e for e in data["evidence"] if e["id"] == "ev_verify_b")
    ev_v["artifact_ref"] = None
    ev_v["artifact_digest"] = None
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    assert any(i.code == "missing_proof_artifact" for i in exc_info.value.issues)

    # 2f. Keeping witness_digest while setting premises_verified=None must be rejected.
    data = copy.deepcopy(raw)
    ev_v = next(e for e in data["evidence"] if e["id"] == "ev_verify_b")
    assert ev_v["proof"]["witness_digest"] is not None
    ev_v["proof"]["premises_verified"] = None
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    assert any("premises_verified" in i.message for i in exc_info.value.issues)


def test_acceptance_fix_group3_alignment_and_empty_completeness_rules() -> None:
    raw, _, _, _ = _joint_completed_payload()

    # 3a. decision.alignment mismatch ("aligned" when sole opinion is "misformalized") rejected.
    data = copy.deepcopy(raw)
    data["decision"]["alignment"] = "aligned"
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(data, trust_mode="live_verifier")
    assert any(
        i.code == "decision_inconsistent" and i.field == "decision.alignment"
        for i in exc_info.value.issues
    )

    # 3b. Clearing minimal complete report while keeping complete & empty_reason=None rejected.
    minimal = build_minimal_complete_report().model_dump(mode="json")
    minimal["requested_targets"] = []
    minimal["targets"] = []
    minimal["results"] = []
    minimal["checks"] = []
    minimal["evidence"] = []
    minimal["errors"] = []
    assert minimal["decision"]["completeness"] == "complete"
    assert minimal["empty_reason"] is None
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(minimal, trust_mode="live_verifier")
    assert any(i.code == "invalid_empty_report" for i in exc_info.value.issues)

    # 3c. Positive controls: valid allowed_empty (including excluded-only), no_changes,
    # all-missing explicit request (fatal, exit 2), and partial missing (incomplete, exit 3).
    allowed_empty = AuditReportV2(
        run_id="run_allowed_empty",
        provenance=_make_provenance(),
        requested_targets=[
            TargetResolution(
                request_id="req_excl",
                requested_name="Excluded.Thm",
                status=TargetResolutionStatus.EXCLUDED,
                matched_ids=[],
                candidate_ids=[],
                reason="excluded by project config",
            )
        ],
        targets=[],
        checks=[],
        evidence=[],
        findings=[],
        results=[],
        errors=[],
        empty_reason=EmptyReason.ALLOWED_EMPTY,
        policy=_make_default_policy(allow_empty=True),
        decision=Decision(
            completeness=CompletenessStatus.COMPLETE,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[],
            effective_findings=[],
            max_severity=None,
            threshold_hit=False,
            exit_code=0,
        ),
    )
    assert_valid_audit_report_v2(allowed_empty)

    no_changes = AuditReportV2(
        run_id="run_no_changes",
        provenance=_make_provenance(git_base="origin/main"),
        requested_targets=[],
        targets=[],
        checks=[],
        evidence=[],
        findings=[],
        results=[],
        errors=[],
        empty_reason=EmptyReason.NO_CHANGES,
        policy=_make_default_policy(),
        decision=Decision(
            completeness=CompletenessStatus.NO_CHANGES,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[],
            effective_findings=[],
            max_severity=None,
            threshold_hit=False,
            exit_code=0,
        ),
    )
    assert_valid_audit_report_v2(no_changes)

    all_missing = AuditReportV2(
        run_id="run_all_missing",
        provenance=_make_provenance(),
        requested_targets=[
            TargetResolution(
                request_id="req_miss",
                requested_name="NoSuch.Thm",
                status=TargetResolutionStatus.MISSING,
                matched_ids=[],
                candidate_ids=[],
                reason="declaration not found",
            )
        ],
        targets=[],
        checks=[],
        evidence=[],
        findings=[],
        results=[],
        errors=[],
        policy=_make_default_policy(fail_on=Severity.HIGH),
        decision=Decision(
            completeness=CompletenessStatus.FATAL,
            alignment=AlignmentStatus.NOT_REQUESTED,
            dispositions=[],
            effective_findings=[],
            max_severity=None,
            threshold_hit=False,
            exit_code=2,
        ),
    )
    assert_valid_audit_report_v2(all_missing)

    partial = build_partial_incomplete_report()
    assert_valid_audit_report_v2(partial)
    assert partial.decision.completeness == CompletenessStatus.INCOMPLETE
    assert partial.decision.exit_code == 3

    # 3d. Negative empty_reason combinations
    bad_allow_flag = allowed_empty.model_copy(
        update={"policy": _make_default_policy(allow_empty=False)}
    )
    assert any(i.code == "invalid_empty_reason" for i in validate_audit_report_v2(bad_allow_flag))

    bad_allow_req = allowed_empty.model_copy(
        update={
            "requested_targets": [
                TargetResolution(
                    request_id="req_miss",
                    requested_name="NoSuch.Thm",
                    status=TargetResolutionStatus.MISSING,
                    matched_ids=[],
                    candidate_ids=[],
                    reason="not found",
                )
            ],
            "decision": allowed_empty.decision.model_copy(
                update={"completeness": CompletenessStatus.FATAL, "exit_code": 2}
            ),
        }
    )
    assert any(i.code == "invalid_empty_reason" for i in validate_audit_report_v2(bad_allow_req))

    bad_no_diff = no_changes.model_copy(update={"provenance": _make_provenance(git_base=None)})
    assert any(i.code == "invalid_empty_reason" for i in validate_audit_report_v2(bad_no_diff))


def test_acceptance_fix_group4_wire_errors_import_boundary_and_strip_projection() -> None:
    raw, _, member_b, _ = _joint_completed_payload()

    # 4a. Malformed container types raise ContractValidationError (never unwrapped TypeError).
    for field, bad_val in [
        ("checks", 1),
        ("evidence", 1),
        ("findings", [123]),
        ("provenance", 42),
    ]:
        data = copy.deepcopy(raw)
        data[field] = bad_val
        with pytest.raises(ContractValidationError) as exc_info:
            parse_audit_report_v2(data, trust_mode="live_verifier")
        assert any(
            i.code == "invalid_type" and i.field.startswith(field)
            for i in exc_info.value.issues
        )

    for bad_root in (1, [], "not valid json {"):
        with pytest.raises(ContractValidationError) as exc_info:
            parse_audit_report_v2(bad_root)  # type: ignore[arg-type]
        assert exc_info.value.issues[0].code in {"invalid_type", "invalid_json"}

    # 4b. Default trust_mode="imported" refuses verified claims.
    with pytest.raises(ContractValidationError) as exc_info:
        parse_audit_report_v2(raw)
    assert any(i.code == "untrusted_verified_import" and i.id == "ev_verify_b" for i in exc_info.value.issues)

    # 4c. strip_live_certifications produces self-consistent imported projections.
    joint_ver, _ = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.COMPLETED)
    projected_joint = strip_live_certifications(joint_ver)
    assert_valid_audit_report_v2(projected_joint, trust_mode="imported")
    assert all(ev.verification != VerificationStatus.VERIFIED for ev in projected_joint.evidence)
    assert any(d.code == "legacy_unverified" and d.impact == DiagnosticImpact.INCOMPLETE for d in projected_joint.errors)
    assert {f.finding_id for f in projected_joint.findings} == {"f_lsg302"}
    res_b = next(r for r in projected_joint.results if r.target_id == member_b)
    assert res_b.finding_ids == []
    assert projected_joint.decision.max_severity == Severity.HIGH
    assert projected_joint.decision.completeness == CompletenessStatus.INCOMPLETE
    assert projected_joint.decision.alignment == AlignmentStatus.MISFORMALIZED
    assert projected_joint.decision.threshold_hit is False
    assert projected_joint.decision.exit_code == 3
    assert parse_audit_report_v2(dump_audit_report_v2(projected_joint)) == projected_joint

    # Duplicate promotion: if f_lsg302 was marked DUPLICATE of f_lsg301_b, stripping promotes it to KEEP.
    dup_disps = [
        Disposition(
            finding_id="f_lsg302",
            action=DispositionAction.DUPLICATE,
            canonical_id="f_lsg301_b",
            effective_severity=None,
        ),
        Disposition(
            finding_id="f_lsg301_b",
            action=DispositionAction.KEEP,
            effective_severity=Severity.CRITICAL,
        ),
    ]
    dup_joint = joint_ver.model_copy(
        update={
            "decision": joint_ver.decision.model_copy(
                update={"dispositions": dup_disps, "effective_findings": ["f_lsg301_b"]}
            )
        }
    )
    projected_dup = strip_live_certifications(dup_joint)
    assert_valid_audit_report_v2(projected_dup, trust_mode="imported")
    assert [d.finding_id for d in projected_dup.decision.dispositions] == ["f_lsg302"]
    assert projected_dup.decision.dispositions[0].action == DispositionAction.KEEP
    assert projected_dup.decision.dispositions[0].effective_severity == Severity.HIGH
    assert projected_dup.decision.effective_findings == ["f_lsg302"]

    _, sep_rep = build_diff_pair_samples()
    projected_sep = strip_live_certifications(sep_rep)
    assert_valid_audit_report_v2(projected_sep, trust_mode="imported")
    assert projected_sep.findings == []
    assert projected_sep.results[0].finding_ids == []
    assert projected_sep.decision.max_severity is None
    assert projected_sep.decision.completeness == CompletenessStatus.INCOMPLETE
    assert projected_sep.decision.threshold_hit is False
    assert projected_sep.decision.exit_code == 3
    assert any(d.code == "legacy_unverified" for d in projected_sep.errors)
    assert parse_audit_report_v2(dump_audit_report_v2(projected_sep)) == projected_sep
