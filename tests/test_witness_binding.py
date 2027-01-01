"""B1 regression and contract tests: strict target-bound negation verification & ProofReceipt."""

from __future__ import annotations

import hashlib
import shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

import pytest

from lean_faith.audit_result import (
    Binding,
    Candidate,
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckStatus,
    Claim,
    ClaimKind,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    FindingV2,
    ProofDetail,
    ProofReceipt,
    RetentionPolicy,
    TargetKind,
    TargetRef,
    VerificationStatus,
    canonical_digest,
    make_declaration_ref,
)
from lean_faith.ir import DeclIR, DivergingWitness, EquivalenceResult, SCIDimension, Severity
from lean_faith.lean_runner import (
    VerifyNegationResult,
    _parse_verify_negation_payload,
    extract_file_ir,
    verify_negation_in_lean,
)
from lean_faith.llm_auditor import run_llm_audit
from lean_faith.pipeline import AuditConfig, audit_file
from lean_faith.witness_lifter import (
    VerifyEnv,
    _canonical_path,
    _file_snapshot_digest,
    _persist_proof_artifact,
    lift_witness_to_lean_refutation,
    verify_candidate,
    verify_witness_with_receipt,
)

# ---------------------------------------------------------------------------
# Migrated fixture & test from artifacts/lean-faith-review-bf8f641/test_review.py
# ---------------------------------------------------------------------------

CLEAN = "theorem target (n : Nat) : n < n+1 := by omega\n"


@pytest.fixture
def source(tmp_path: Path) -> Path:
    p = tmp_path / "Test.lean"
    p.write_text(CLEAN, encoding="utf-8")
    return p


@pytest.fixture
def model():
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", return_value=({}, 1, 1)) as call,
    ):
        yield call


def judge(model, **extra) -> None:
    data = dict(
        verdict="MISFORMALIZED",
        diverging_witness={"object_description": "test point n = 0"},
    )
    data.update(extra)
    model.side_effect = [({"blind_translation": "successor"}, 1, 1), (data, 1, 1)]


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_unrelated_example(source: Path, model) -> None:
    judge(
        model,
        diverging_witness={
            "object_description": "test point n = 0",
            "optional_lean_example": "example : (1 : Nat) = 1 := rfl",
        },
    )
    rep = audit_file(
        source,
        AuditConfig(
            run_llm=True,
            use_cache=False,
            verify_witness=True,
            inline_spec="successor",
        ),
    )
    assert rep.results and not any(f.rule_id == "LSG301" for f in rep.results[0].findings)
    assert any(f.rule_id in ("LSG302", "LSG303") for f in rep.results[0].findings)


# ---------------------------------------------------------------------------
# Helpers for B1 tests
# ---------------------------------------------------------------------------


def _setup_file_and_target(
    tmp_path: Path,
    filename: str,
    code: str,
    decl_name: str,
) -> tuple[Path, DeclIR, TargetRef]:
    f = tmp_path / filename
    f.write_text(code, encoding="utf-8")
    probe = extract_file_ir(f)
    by_name = {d.declName: d for d in probe.declarations}
    assert decl_name in by_name, f"Missing {decl_name} in {list(by_name)}"
    snap = _file_snapshot_digest(f)
    target = make_declaration_ref(
        project=tmp_path.name or "proj",
        path=filename,
        snapshot=snap,
        full_name=decl_name,
    )
    return f, by_name[decl_name], target


def _make_env(
    f: Path,
    decl: DeclIR,
    *,
    tmp_path: Path,
    use_worker: bool | None = None,
    retention: RetentionPolicy = RetentionPolicy.REPLAY_ALLOWED,
    resolved_member_ids: frozenset[str] | None = None,
    enabled: bool = True,
    required: bool = True,
    general_negation_only: bool = False,
    lean_verifier=None,
) -> VerifyEnv:
    art_dir = tmp_path / "artifacts"
    return VerifyEnv(
        file_path=f,
        decl=decl,
        check_id="verify",
        required=required,
        enabled=enabled,
        timeout_s=20.0,
        artifact_dir=art_dir if retention == RetentionPolicy.REPLAY_ALLOWED else None,
        artifact_root=tmp_path if retention == RetentionPolicy.REPLAY_ALLOWED else None,
        retention=retention,
        resolved_member_ids=resolved_member_ids,
        use_worker=use_worker,
        lean_verifier=lean_verifier,
        general_negation_only=general_negation_only,
    )


def _assert_not_certified(batch: CheckBatch, expected_status: CheckStatus, expected_verif: VerificationStatus) -> None:
    assert batch.checks, "Expected a CheckRun"
    assert batch.evidence, "Expected an Evidence record"
    assert batch.checks[0].status == expected_status
    assert batch.evidence[0].verification == expected_verif
    assert not any(f.rule_id == "LSG301" for f in batch.findings)


def _make_fake_verify_res(
    *,
    target_name: str,
    status: str = "verified",
    reason_code: str = "",
    detail: str = "",
    defeq: bool = True,
    closed: bool = True,
    acyclic: bool = True,
    axioms: list[str] | None = None,
    axioms_complete: bool = True,
    replay_ok: bool = True,
    execution_source: str = "live",
    goal_type_raw: str = "Not (∀ (a b : Nat), a - b + b = a)",
    candidate_type_raw: str = "Not (∀ (a b : Nat), a - b + b = a)",
    target_type_raw: str = "∀ (a b : Nat), a - b + b = a",
    witness_check_status: str = "",
    uses_forbidden_decl: bool = False,
    has_skip_kernel_tc: bool = False,
    loaded_source_digest: str = "",
    loaded_source_len: int = 0,
    target_type_pretty: str | None = None,
) -> VerifyNegationResult:
    return VerifyNegationResult(
        ok=status not in ("timeout", "error", "incomplete"),
        status=status,
        reason_code=reason_code,
        detail=detail,
        lean_version="4.34.1",
        target_full_name=target_name,
        target_universes=[],
        target_type_pretty=target_type_raw if target_type_pretty is None else target_type_pretty,
        goal_pretty=goal_type_raw,
        target_type_raw=target_type_raw,
        goal_type_raw=goal_type_raw,
        candidate_universes=[],
        candidate_type_pretty=candidate_type_raw,
        candidate_type_raw=candidate_type_raw,
        defeq=defeq,
        closed=closed,
        acyclic=acyclic,
        axioms=[] if axioms is None else axioms,
        axioms_complete=axioms_complete,
        replay_ok=replay_ok,
        uses_forbidden_decl=uses_forbidden_decl,
        has_skip_kernel_tc=has_skip_kernel_tc,
        witness_check_status=witness_check_status,
        loaded_source_digest=loaded_source_digest,
        loaded_source_len=loaded_source_len,
        execution_source=execution_source,
        elapsed_ms=5,
    )


def _make_qualified_batch(target_id: str, check_id: str = "verify") -> CheckBatch:
    gd = canonical_digest({"g": target_id}, namespace="proof_goal")
    td = canonical_digest({"t": target_id}, namespace="proof_term_type")
    ed = canonical_digest({"e": target_id}, namespace="proof_env")
    pd = canonical_digest({"p": "policy"}, namespace="proof_policy")
    cd = canonical_digest({"c": target_id}, namespace="verify_context")
    cand_d = canonical_digest({"cand": target_id}, namespace="proof_candidate")
    receipt = ProofReceipt(
        formal_target_id=target_id,
        goal_digest=gd,
        term_type_digest=td,
        environment_digest=ed,
        policy_digest=pd,
        universes=[],
        axioms=[],
        defeq=True,
        closed=True,
        acyclic=True,
        axioms_complete=True,
        replay_ok=True,
    )
    chk = CheckRun(
        check_id=check_id,
        check_kind="verify_negation",
        target_ids=[target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        elapsed_ms=3,
        attempts=1,
        evidence_ids=["ev_1"],
    )
    ev = Evidence(
        id="ev_1",
        check_id=check_id,
        target_ids=[target_id],
        kind=EvidenceKind.KERNEL,
        claim=Claim(
            kind=ClaimKind.NEGATION,
            statement=f"Verified ¬P for {target_id}",
            goal_digest=gd,
            subject_ids=[target_id],
        ),
        context_digest=cd,
        verification=VerificationStatus.VERIFIED,
        proof=receipt,
        detail=ProofDetail(candidate_digest=cand_d, obligation="¬P"),
    )
    fnd = FindingV2(
        finding_id="fnd_1",
        check_id=check_id,
        target_ids=[target_id],
        rule_id="LSG301",
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-Boundary",
        layer=CheckLayer.L3_WITNESS,
        claim_kind=ClaimKind.NEGATION,
        evidence_ids=["ev_1"],
        severity=Severity.CRITICAL,
        title="Machine-verified semantic divergence (S-Boundary)",
        detail="Verified negation proof.",
    )
    return CheckBatch(checks=[chk], evidence=[ev], findings=[fnd], errors=[])


# ---------------------------------------------------------------------------
# Real Lean positive tests: worker and fallback paths + counter proof
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.parametrize(
    ("use_worker", "expected_source"),
    [(True, ExecutionSource.LIVE), (False, ExecutionSource.FALLBACK)],
)
@pytest.mark.slow
def test_nat_sub_positive_worker_and_fallback_with_counter(
    tmp_path: Path,
    use_worker: bool,
    expected_source: ExecutionSource,
) -> None:
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "NatSub.lean", code, "bad_nat_sub")

    calls = 0

    def _counting_verifier(*args, **kwargs):
        nonlocal calls
        calls += 1
        return verify_negation_in_lean(*args, **kwargs)

    env = _make_env(
        f,
        decl,
        tmp_path=tmp_path,
        use_worker=use_worker,
        resolved_member_ids=frozenset({target.target_id}),
        lean_verifier=_counting_verifier,
    )
    cand = Candidate(
        candidate_id="cand_nat_sub",
        source_evidence_id="ev_model",
        member_id=target.target_id,
        snapshot=target.snapshot,
        assignments=[Binding(binder_index=0, term="0"), Binding(binder_index=1, term="1")],
    )
    batch = verify_candidate(cand, target, env)
    assert calls == 1
    assert batch.checks[0].status == CheckStatus.COMPLETED
    assert batch.checks[0].execution_source == expected_source
    assert batch.checks[0].attempts == 1
    ev = batch.evidence[0]
    assert ev.verification == VerificationStatus.VERIFIED
    assert ev.proof is not None
    assert ev.proof.formal_target_id == target.target_id
    assert ev.proof.check_qualified() == []
    assert ev.proof.defeq is True
    assert ev.proof.closed is True
    assert ev.proof.acyclic is True
    assert ev.proof.axioms_complete is True
    assert ev.proof.replay_ok is True
    assert ev.proof.witness_digest is not None
    assert ev.proof.premises_verified is True
    assert ev.artifact_ref is not None and ev.artifact_digest is not None
    assert any(f.rule_id == "LSG301" and f.target_ids == [target.target_id] for f in batch.findings)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_tuple_witness_binding_positive(tmp_path: Path) -> None:
    code = "theorem bad_pair_sum (p : Nat × Nat) : p.1 + p.2 = p.1 := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "Pair.lean", code, "bad_pair_sum")
    env = _make_env(f, decl, tmp_path=tmp_path, use_worker=True)
    cand = Candidate(
        candidate_id="cand_pair",
        source_evidence_id="ev_model",
        member_id=target.target_id,
        snapshot=target.snapshot,
        assignments=[Binding(binder_index=0, term="(0, 1)")],
    )
    batch = verify_candidate(cand, target, env)
    assert batch.checks[0].status == CheckStatus.COMPLETED
    assert batch.evidence[0].verification == VerificationStatus.VERIFIED
    assert batch.evidence[0].proof is not None
    assert batch.evidence[0].proof.check_qualified() == []
    assert batch.evidence[0].proof.premises_verified is True
    assert any(f.rule_id == "LSG301" for f in batch.findings)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_general_negation_only_omits_witness_certification(tmp_path: Path) -> None:
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "NatGen.lean", code, "bad_nat_sub")
    env = _make_env(f, decl, tmp_path=tmp_path, use_worker=True, general_negation_only=True)
    cand = Candidate(
        candidate_id="cand_gen",
        source_evidence_id="ev_model",
        member_id=target.target_id,
        snapshot=target.snapshot,
        proof_text="theorem _lf_gen : ¬ (∀ (a b : Nat), (a - b) + b = a) := fun h => absurd (h 0 1) (by decide)",
    )
    batch = verify_candidate(cand, target, env)
    assert batch.checks[0].status == CheckStatus.COMPLETED
    assert batch.checks[0].reason_code == "general_negation_only"
    ev = batch.evidence[0]
    assert ev.verification == VerificationStatus.VERIFIED
    assert ev.proof is not None
    assert ev.proof.check_qualified() == []
    assert ev.proof.witness_digest is None
    assert ev.proof.premises_verified is None
    assert any(f.rule_id == "LSG301" for f in batch.findings)


# ---------------------------------------------------------------------------
# Real Lean negative tests (both worker and fallback)
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.parametrize("use_worker", [True, False])
@pytest.mark.slow
def test_negative_unrelated_eq_and_wrong_target_rejected(tmp_path: Path, use_worker: bool) -> None:
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "Neg.lean", code, "bad_nat_sub")
    env = _make_env(f, decl, tmp_path=tmp_path, use_worker=use_worker)

    # 1. Unrelated 1 = 1 on a FALSE theorem must still be rejected
    c_unrelated = Candidate(
        candidate_id="c_unrelated",
        source_evidence_id="ev_m",
        member_id=target.target_id,
        snapshot=target.snapshot,
        proof_text="example : (1 : Nat) = 1 := rfl",
    )
    b1 = verify_candidate(c_unrelated, target, env)
    _assert_not_certified(b1, CheckStatus.COMPLETED, VerificationStatus.REJECTED)
    assert b1.checks[0].reason_code == "type_mismatch"

    # 2. Wrong target negation
    c_wrong = Candidate(
        candidate_id="c_wrong",
        source_evidence_id="ev_m",
        member_id=target.target_id,
        snapshot=target.snapshot,
        proof_text="theorem _lf_wrong : ¬ (∀ n : Nat, n = 0) := fun h => absurd (h 1) (by decide)",
    )
    b2 = verify_candidate(c_wrong, target, env)
    _assert_not_certified(b2, CheckStatus.COMPLETED, VerificationStatus.REJECTED)
    assert b2.checks[0].reason_code == "type_mismatch"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.parametrize("use_worker", [True, False])
@pytest.mark.slow
def test_negative_sorry_custom_axiom_and_cycle_rejected(tmp_path: Path, use_worker: bool) -> None:
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "BadProofs.lean", code, "bad_nat_sub")
    env = _make_env(f, decl, tmp_path=tmp_path, use_worker=use_worker)

    # 1. sorry proof
    c_sorry = Candidate(
        candidate_id="c_sorry",
        source_evidence_id="ev_m",
        member_id=target.target_id,
        snapshot=target.snapshot,
        proof_text="theorem _lf_s : ¬ (∀ (a b : Nat), (a - b) + b = a) := by sorry",
    )
    b_sorry = verify_candidate(c_sorry, target, env)
    _assert_not_certified(b_sorry, CheckStatus.COMPLETED, VerificationStatus.REJECTED)

    # 2. Transitive custom axiom
    c_ax = Candidate(
        candidate_id="c_ax",
        source_evidence_id="ev_m",
        member_id=target.target_id,
        snapshot=target.snapshot,
        proof_text=(
            "axiom sneakyAx : False\n"
            "private def helper : False := sneakyAx\n"
            "theorem _lf_ax : ¬ (∀ (a b : Nat), (a - b) + b = a) := fun _ => helper\n"
        ),
    )
    b_ax = verify_candidate(c_ax, target, env)
    _assert_not_certified(b_ax, CheckStatus.COMPLETED, VerificationStatus.REJECTED)

    # 3. Target cycle (borrowing target declaration itself)
    c_cycle = Candidate(
        candidate_id="c_cycle",
        source_evidence_id="ev_m",
        member_id=target.target_id,
        snapshot=target.snapshot,
        proof_text=(
            "theorem _lf_cyc : ¬ (∀ (a b : Nat), (a - b) + b = a) := fun _ => by\n"
            "  have h := bad_nat_sub 0 1\n"
            "  omega\n"
        ),
    )
    b_cyc = verify_candidate(c_cycle, target, env)
    _assert_not_certified(b_cyc, CheckStatus.COMPLETED, VerificationStatus.REJECTED)
    assert b_cyc.evidence[0].proof is not None
    assert b_cyc.evidence[0].proof.acyclic is False


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_second_member_and_wrong_member_binding(tmp_path: Path) -> None:
    code = (
        "theorem first_ok (n : Nat) : n = n := rfl\n"
        "theorem second_bad (a b : Nat) : (a - b) + b = a := sorry\n"
    )
    f, decl1, t1 = _setup_file_and_target(tmp_path, "Two.lean", code, "first_ok")
    _, decl2, t2 = _setup_file_and_target(tmp_path, "Two.lean", code, "second_bad")

    # Wrong member: candidate claims t1, verified against t2
    env2 = _make_env(
        f,
        decl2,
        tmp_path=tmp_path,
        use_worker=True,
        resolved_member_ids=frozenset({t1.target_id, t2.target_id}),
    )
    c_wrong_member = Candidate(
        candidate_id="c_wrong_m",
        source_evidence_id="ev_m",
        member_id=t1.target_id,
        snapshot=t2.snapshot,
        assignments=[Binding(binder_index=0, term="0"), Binding(binder_index=1, term="1")],
    )
    b_wrong = verify_candidate(c_wrong_member, t2, env2)
    _assert_not_certified(b_wrong, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert b_wrong.checks[0].reason_code == "member_mismatch"

    # Unbound member
    c_unbound = Candidate(
        candidate_id="c_unbound",
        source_evidence_id="ev_m",
        member_id=None,
        snapshot=t2.snapshot,
        assignments=[Binding(binder_index=0, term="0"), Binding(binder_index=1, term="1")],
    )
    b_unbound = verify_candidate(c_unbound, t2, env2)
    _assert_not_certified(b_unbound, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert b_unbound.checks[0].reason_code == "unbound_member"

    # Exact second member succeeds and binds LSG301 to t2 (not t1)
    c_second = Candidate(
        candidate_id="c_second",
        source_evidence_id="ev_m",
        member_id=t2.target_id,
        snapshot=t2.snapshot,
        assignments=[Binding(binder_index=0, term="0"), Binding(binder_index=1, term="1")],
    )
    b_ok = verify_candidate(c_second, t2, env2)
    assert b_ok.checks[0].status == CheckStatus.COMPLETED
    assert b_ok.evidence[0].verification == VerificationStatus.VERIFIED
    assert b_ok.evidence[0].proof is not None
    assert b_ok.evidence[0].proof.formal_target_id == t2.target_id
    assert any(fnd.rule_id == "LSG301" and fnd.target_ids == [t2.target_id] for fnd in b_ok.findings)

    # True first member never gets LSG301 via search
    _, ok1, _, _ = verify_witness_with_receipt(
        decl1,
        f,
        DivergingWitness(object_description="n = 0"),
        use_worker=True,
    )
    assert ok1 is False


# ---------------------------------------------------------------------------
# Fail-closed contract & receipt tests (fast, deterministic)
# ---------------------------------------------------------------------------


def test_joint_target_disabled_and_digest_only_modes(tmp_path: Path) -> None:
    f = tmp_path / "J.lean"
    f.write_text("theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n", encoding="utf-8")
    snap = _file_snapshot_digest(f)
    decl = DeclIR(declName="bad_nat_sub", kind="theorem", prettyType="∀ a b : Nat, a - b + b = a")
    target = make_declaration_ref(project="p", path="J.lean", snapshot=snap, full_name="bad_nat_sub")

    # 1. Joint target rejected without invoking Lean
    joint_target = TargetRef(
        target_id="joint:p:J.lean",
        kind=TargetKind.JOINT,
        project="p",
        path="J.lean",
        snapshot=snap,
        snapshot_complete=True,
        stable_key=canonical_digest({"joint": target.target_id}, namespace="target"),
        member_ids=[target.target_id],
    )
    cand = Candidate(
        candidate_id="c1",
        source_evidence_id="ev_m",
        member_id=joint_target.target_id,
        snapshot=snap,
        proof_text="example : True := trivial",
    )
    b_joint = verify_candidate(cand, joint_target, _make_env(f, decl, tmp_path=tmp_path))
    _assert_not_certified(b_joint, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert b_joint.checks[0].reason_code == "invalid_target_kind"

    # 2. Explicitly disabled -> disabled (required=False) + unknown
    b_dis = verify_candidate(
        Candidate(
            candidate_id="c2",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=snap,
            proof_text="example : True := trivial",
        ),
        target,
        _make_env(f, decl, tmp_path=tmp_path, enabled=False, required=False),
    )
    assert b_dis.checks[0].status == CheckStatus.DISABLED
    assert b_dis.checks[0].required is False
    assert b_dis.evidence[0].verification == VerificationStatus.UNKNOWN
    assert not b_dis.findings

    # 3. Digest-only with no proof material cannot restore certification or write artifacts
    art_dir = tmp_path / "artifacts"
    b_dig = verify_candidate(
        Candidate(
            candidate_id="c3",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=snap,
        ),
        target,
        _make_env(f, decl, tmp_path=tmp_path, retention=RetentionPolicy.DIGEST_ONLY),
    )
    _assert_not_certified(b_dig, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert b_dig.checks[0].reason_code == "digest_only_no_proof_material"
    assert not art_dir.exists()

    # 4. Digest-only with live proof material writes NO proof artifact to disk
    b_dig_live = verify_candidate(
        Candidate(
            candidate_id="c4",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=snap,
            proof_text="theorem _lf_ok : ¬ (∀ (a b : Nat), a - b + b = a) := by decide",
        ),
        target,
        _make_env(
            f,
            decl,
            tmp_path=tmp_path,
            retention=RetentionPolicy.DIGEST_ONLY,
            lean_verifier=lambda *a, **kw: _make_fake_verify_res(
                target_name="bad_nat_sub",
                loaded_source_digest=snap,
                loaded_source_len=len(f.read_bytes()),
                target_type_pretty=decl.prettyType,
            ),
        ),
    )
    assert b_dig_live.evidence[0].verification == VerificationStatus.VERIFIED
    assert b_dig_live.evidence[0].artifact_ref is None
    assert not art_dir.exists()


def test_timeout_missing_axioms_mvar_and_corrupt_readback(tmp_path: Path) -> None:
    f = tmp_path / "M.lean"
    f.write_text("theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n", encoding="utf-8")
    snap = _file_snapshot_digest(f)
    decl = DeclIR(declName="bad_nat_sub", kind="theorem", prettyType="∀ a b : Nat, a - b + b = a")
    target = make_declaration_ref(project="p", path="M.lean", snapshot=snap, full_name="bad_nat_sub")
    cand = Candidate(
        candidate_id="c_mock",
        source_evidence_id="ev_m",
        member_id=target.target_id,
        snapshot=snap,
        proof_text="theorem _lf_ok : ¬ (∀ (a b : Nat), a - b + b = a) := by decide",
    )

    # Timeout -> incomplete + unknown
    b_to = verify_candidate(
        cand,
        target,
        _make_env(
            f,
            decl,
            tmp_path=tmp_path,
            lean_verifier=lambda *a, **kw: _make_fake_verify_res(
                target_name="bad_nat_sub",
                status="timeout",
                reason_code="timeout",
                detail="timed out",
                replay_ok=False,
            ),
        ),
    )
    _assert_not_certified(b_to, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert b_to.checks[0].reason_code == "timeout"

    # Missing axiom receipt -> incomplete + unknown
    b_ax_miss = verify_candidate(
        cand,
        target,
        _make_env(
            f,
            decl,
            tmp_path=tmp_path,
            lean_verifier=lambda *a, **kw: _make_fake_verify_res(
                target_name="bad_nat_sub",
                status="verified",
                axioms=None,
                axioms_complete=False,
                loaded_source_digest=snap,
                loaded_source_len=len(f.read_bytes()),
                target_type_pretty=decl.prettyType,
            ),
        ),
    )
    _assert_not_certified(b_ax_miss, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)

    # Unsolved metavariable -> completed + rejected
    b_mvar = verify_candidate(
        cand,
        target,
        _make_env(
            f,
            decl,
            tmp_path=tmp_path,
            lean_verifier=lambda *a, **kw: _make_fake_verify_res(
                target_name="bad_nat_sub",
                status="verified",
                closed=False,
                replay_ok=False,
                loaded_source_digest=snap,
                loaded_source_len=len(f.read_bytes()),
                target_type_pretty=decl.prettyType,
            ),
        ),
    )
    _assert_not_certified(b_mvar, CheckStatus.COMPLETED, VerificationStatus.REJECTED)

    # Corrupt readback payload -> incomplete + unknown
    corrupt_res = _parse_verify_negation_payload({"ok": True, "status": "verified"}, execution_source="live", elapsed_ms=4)
    assert corrupt_res.status == "incomplete"
    assert corrupt_res.reason_code in ("corrupt_readback", "readback_corrupt")


@pytest.mark.parametrize("relation", ["WEAKER", "SEPARATED"])
def test_llm_auditor_never_promotes_weaker_or_separated_to_lsg301(tmp_path: Path, relation: str) -> None:
    f = tmp_path / "W.lean"
    f.write_text("theorem target (n : Nat) : n < n + 1 := by omega\n", encoding="utf-8")
    decl = DeclIR(declName="target", kind="theorem", prettyType="∀ (n : Nat), n < n + 1")
    fake_eq = EquivalenceResult(
        ran=True,
        relation=relation,
        note=f"Mock {relation} relation",
        elapsed_ms=2,
    )
    responses = [
        ({"blind_translation": "n < n + 1"}, 10, 5),
        (
            {
                "verdict": "MISFORMALIZED",
                "sci_category": "S-Boundary",
                "summary": "Claimed mismatch.",
                "suggested_lean_signature": "∀ (n : Nat), n ≤ n",
                "diverging_witness": {"object_description": "test point n = 0"},
            },
            10,
            5,
        ),
    ]
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=responses),
        patch("lean_faith.llm_auditor.check_statement_equivalence", return_value=fake_eq),
    ):
        verdict, findings = run_llm_audit(
            decl,
            f,
            "spec",
            [],
            verify_witness=True,
            verify_fn=lambda **kw: (False, "not refuted", None),
        )
    assert verdict.diverging_witness is not None
    assert verdict.diverging_witness.kernel_verified is False
    assert all(fnd.rule_id != "LSG301" for fnd in findings)
    assert any(fnd.rule_id == "LSG302" and fnd.machine_verified is False for fnd in findings)


def test_llm_auditor_rejects_legacy_bool_and_accepts_qualified_batch(tmp_path: Path) -> None:
    f = tmp_path / "L.lean"
    f.write_text("theorem target (a b : Nat) : (a - b) + b = a := sorry\n", encoding="utf-8")
    decl = DeclIR(declName="target", kind="theorem", prettyType="∀ (a b : Nat), (a - b) + b = a")
    target = make_declaration_ref(
        project=tmp_path.name,
        path="L.lean",
        snapshot=_file_snapshot_digest(f),
        full_name="target",
    )

    def _responses():
        return [
            ({"blind_translation": "a - b + b = a"}, 10, 5),
            (
                {
                    "verdict": "MISFORMALIZED",
                    "sci_category": "S-Boundary",
                    "summary": "Fails for a = 0, b = 1.",
                    "diverging_witness": {"object_description": "a = 0, b = 1"},
                },
                10,
                5,
            ),
        ]

    # Legacy boolean (True, ...) must NOT grant LSG301
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_responses()),
    ):
        v_legacy, f_legacy = run_llm_audit(
            decl,
            f,
            "spec",
            [],
            verify_witness=True,
            verify_fn=lambda **kw: (True, "pretend ok", "example : True := trivial"),
        )
    assert v_legacy.diverging_witness is not None
    assert v_legacy.diverging_witness.kernel_verified is False
    assert all(fnd.rule_id != "LSG301" for fnd in f_legacy)
    assert any(fnd.rule_id == "LSG302" and fnd.machine_verified is False for fnd in f_legacy)

    # Qualified CheckBatch DOES grant LSG301
    batch = _make_qualified_batch(target.target_id)
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_responses()),
    ):
        v_ok, f_ok = run_llm_audit(
            decl,
            f,
            "spec",
            [],
            verify_witness=True,
            verify_fn=lambda **kw: batch,
        )
    assert v_ok.diverging_witness is not None
    assert v_ok.diverging_witness.kernel_verified is True
    assert any(fnd.rule_id == "LSG301" and fnd.machine_verified is True for fnd in f_ok)


# ---------------------------------------------------------------------------
# B1 acceptance-fix regressions: snapshot binding & strict witness bijection
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.parametrize("use_worker", [True, False])
@pytest.mark.slow
def test_stale_snapshot_same_name_different_prop_rejected(tmp_path: Path, use_worker: bool) -> None:
    """Repro 1: old DeclIR/TargetRef/snapshot must NOT certify rewritten theorem with same name."""
    f, old_decl, old_target = _setup_file_and_target(
        tmp_path,
        "NatSub.lean",
        "theorem bad_nat_sub : True := trivial\n",
        "bad_nat_sub",
    )
    # Overwrite file with a completely different false proposition sharing the same name
    f.write_text("theorem bad_nat_sub : False := sorry\n", encoding="utf-8")

    env = _make_env(f, old_decl, tmp_path=tmp_path, use_worker=use_worker)
    cand = Candidate(
        candidate_id="cand_stale",
        source_evidence_id="ev_model",
        member_id=old_target.target_id,
        snapshot=old_target.snapshot,
        proof_text="example : ¬ False := by simp",
    )
    batch = verify_candidate(cand, old_target, env)
    _assert_not_certified(batch, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert batch.checks[0].reason_code == "snapshot_mismatch"

    # verify_witness_with_receipt must NOT auto-resign old DeclIR against the modified file
    wwr_batch, wwr_ok, _, _ = verify_witness_with_receipt(
        old_decl,
        f,
        DivergingWitness(
            object_description="direct false prop",
            optional_lean_example="example : ¬ False := by simp",
        ),
        use_worker=use_worker,
    )
    assert wwr_ok is False
    assert wwr_batch is not None
    _assert_not_certified(wwr_batch, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert wwr_batch.checks[0].reason_code == "decl_type_mismatch"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.parametrize("use_worker", [True, False])
@pytest.mark.slow
def test_source_only_change_and_synthetic_snapshot_binding(tmp_path: Path, use_worker: bool) -> None:
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, old_target = _setup_file_and_target(tmp_path, "SrcChg.lean", code, "bad_nat_sub")
    orig_bytes = f.read_bytes()

    # Source-only comment edit invalidates old snapshot
    f.write_text("-- edited comment\n" + code, encoding="utf-8")
    cand = Candidate(
        candidate_id="c_src",
        source_evidence_id="ev_m",
        member_id=old_target.target_id,
        snapshot=old_target.snapshot,
        assignments=[Binding(binder_index=0, term="0"), Binding(binder_index=1, term="1")],
    )
    b_chg = verify_candidate(cand, old_target, _make_env(f, decl, tmp_path=tmp_path, use_worker=use_worker))
    _assert_not_certified(b_chg, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert b_chg.checks[0].reason_code == "snapshot_mismatch"

    # Synthetic snapshot without expected_source_digest -> unverified
    synth_snap = "sha256:" + "a" * 64
    synth_target = old_target.model_copy(update={"snapshot": synth_snap})
    synth_cand = cand.model_copy(update={"snapshot": synth_snap})
    b_synth_bad = verify_candidate(synth_cand, synth_target, _make_env(f, decl, tmp_path=tmp_path, use_worker=use_worker))
    _assert_not_certified(b_synth_bad, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert b_synth_bad.checks[0].reason_code == "snapshot_mismatch"

    # Immutable source_bytes matching original snapshot succeeds even though disk file was modified
    env_imm = _make_env(f, decl, tmp_path=tmp_path, use_worker=use_worker).model_copy(
        update={
            "source_bytes": orig_bytes,
            "expected_source_digest": old_target.snapshot,
        }
    )
    b_imm_ok = verify_candidate(cand, old_target, env_imm)
    assert b_imm_ok.checks[0].status == CheckStatus.COMPLETED
    assert b_imm_ok.evidence[0].verification == VerificationStatus.VERIFIED
    assert b_imm_ok.evidence[0].proof is not None
    assert b_imm_ok.evidence[0].proof.premises_verified is True
    assert any(fnd.rule_id == "LSG301" for fnd in b_imm_ok.findings)


def test_loaded_source_receipt_and_decl_type_mismatch_rejected(tmp_path: Path) -> None:
    f = tmp_path / "Load.lean"
    f.write_text("theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n", encoding="utf-8")
    raw = f.read_bytes()
    snap = _file_snapshot_digest(f)
    decl = DeclIR(declName="bad_nat_sub", kind="theorem", prettyType="∀ (a b : Nat), (a - b) + b = a")
    target = make_declaration_ref(project="p", path="Load.lean", snapshot=snap, full_name="bad_nat_sub")
    cand = Candidate(
        candidate_id="c_load",
        source_evidence_id="ev_m",
        member_id=target.target_id,
        snapshot=snap,
        proof_text="theorem _lf_ok : ¬ (∀ (a b : Nat), (a - b) + b = a) := by decide",
    )

    # Wrong loaded_source_digest (e.g. stale worker cache)
    b_bad_dig = verify_candidate(
        cand,
        target,
        _make_env(
            f,
            decl,
            tmp_path=tmp_path,
            lean_verifier=lambda *a, **kw: _make_fake_verify_res(
                target_name="bad_nat_sub",
                loaded_source_digest="sha256:" + "0" * 64,
                loaded_source_len=len(raw),
                target_type_pretty=decl.prettyType,
            ),
        ),
    )
    _assert_not_certified(b_bad_dig, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert b_bad_dig.checks[0].reason_code == "loaded_source_mismatch"

    # Matching digest but mismatched Lean declaration type (stale DeclIR)
    b_bad_ty = verify_candidate(
        cand,
        target,
        _make_env(
            f,
            decl,
            tmp_path=tmp_path,
            lean_verifier=lambda *a, **kw: _make_fake_verify_res(
                target_name="bad_nat_sub",
                loaded_source_digest=snap,
                loaded_source_len=len(raw),
                target_type_pretty="False",
            ),
        ),
    )
    _assert_not_certified(b_bad_ty, CheckStatus.INCOMPLETE, VerificationStatus.UNKNOWN)
    assert b_bad_ty.checks[0].reason_code == "decl_type_mismatch"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.parametrize("use_worker", [True, False])
@pytest.mark.slow
def test_duplicate_oob_and_compound_witness_assignments(tmp_path: Path, use_worker: bool) -> None:
    """Repro 2: reject out-of-range, duplicate, Prop-binder, wrong, and ambiguous assignments."""
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "WitnessBijection.lean", code, "bad_nat_sub")
    env = _make_env(f, decl, tmp_path=tmp_path, use_worker=use_worker)

    # 1. Out-of-range extra binder (3)
    b_oob = verify_candidate(
        Candidate(
            candidate_id="c_oob",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=target.snapshot,
            assignments=[
                Binding(binder_index=0, term="0"),
                Binding(binder_index=1, term="1"),
                Binding(binder_index=3, term="42"),
            ],
        ),
        target,
        env,
    )
    _assert_not_certified(b_oob, CheckStatus.COMPLETED, VerificationStatus.REJECTED)
    assert b_oob.checks[0].reason_code == "witness_binder_out_of_range"

    # 2. Duplicate binder (0 twice)
    b_dup = verify_candidate(
        Candidate(
            candidate_id="c_dup",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=target.snapshot,
            assignments=[
                Binding(binder_index=0, term="4"),
                Binding(binder_index=0, term="0"),
                Binding(binder_index=1, term="1"),
            ],
        ),
        target,
        env,
    )
    _assert_not_certified(b_dup, CheckStatus.COMPLETED, VerificationStatus.REJECTED)
    assert b_dup.checks[0].reason_code == "duplicate_witness_binder"

    # 3. Compound expression preserves application grouping and certifies
    b_comp = verify_candidate(
        Candidate(
            candidate_id="c_comp",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=target.snapshot,
            assignments=[
                Binding(binder_index=0, term="0 + 0"),
                Binding(binder_index=1, term="0 + 1"),
            ],
        ),
        target,
        env,
    )
    assert b_comp.checks[0].status == CheckStatus.COMPLETED
    assert b_comp.evidence[0].verification == VerificationStatus.VERIFIED
    assert b_comp.evidence[0].proof is not None
    assert b_comp.evidence[0].proof.premises_verified is True
    assert any(fnd.rule_id == "LSG301" for fnd in b_comp.findings)

    # 4. Wrong concrete value ((2 - 1) + 1 = 2 holds) must NOT certify
    b_wrong_val = verify_candidate(
        Candidate(
            candidate_id="c_wrong_val",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=target.snapshot,
            assignments=[
                Binding(binder_index=0, term="2"),
                Binding(binder_index=1, term="1"),
            ],
        ),
        target,
        env,
    )
    _assert_not_certified(b_wrong_val, CheckStatus.COMPLETED, VerificationStatus.REJECTED)

    # 5. Mixing proof_text and assignments is rejected instead of dropping assignments
    b_mix = verify_candidate(
        Candidate(
            candidate_id="c_mix",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=target.snapshot,
            proof_text="theorem _lf_ok : ¬ (∀ (a b : Nat), (a - b) + b = a) := by decide",
            assignments=[Binding(binder_index=0, term="4"), Binding(binder_index=0, term="0")],
        ),
        target,
        env,
    )
    _assert_not_certified(b_mix, CheckStatus.COMPLETED, VerificationStatus.REJECTED)
    assert b_mix.checks[0].reason_code == "ambiguous_candidate_mode"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.parametrize("use_worker", [True, False])
@pytest.mark.slow
def test_premised_witness_positive_negative_and_prop_binder_rejected(tmp_path: Path, use_worker: bool) -> None:
    code = "theorem bad_prem (n : Nat) (h : n > 5) : n < 10 := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "Premised.lean", code, "bad_prem")
    env = _make_env(f, decl, tmp_path=tmp_path, use_worker=use_worker)

    # Assigning Prop premise binder h as numeric witness -> rejected
    b_prop = verify_candidate(
        Candidate(
            candidate_id="c_prop",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=target.snapshot,
            assignments=[
                Binding(binder_index=0, term="12"),
                Binding(binder_index=1, term="by decide"),
            ],
        ),
        target,
        env,
    )
    _assert_not_certified(b_prop, CheckStatus.COMPLETED, VerificationStatus.REJECTED)
    assert b_prop.checks[0].reason_code == "witness_assigns_prop_binder"

    # Witness violating premise (n = 3, ¬ (3 > 5)) -> rejected
    b_bad_prem = verify_candidate(
        Candidate(
            candidate_id="c_bad_prem",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=target.snapshot,
            assignments=[Binding(binder_index=0, term="3")],
        ),
        target,
        env,
    )
    _assert_not_certified(b_bad_prem, CheckStatus.COMPLETED, VerificationStatus.REJECTED)

    # Valid witness satisfying premise (n = 12, 12 > 5 and ¬ (12 < 10)) -> verified
    b_ok = verify_candidate(
        Candidate(
            candidate_id="c_ok_prem",
            source_evidence_id="ev_m",
            member_id=target.target_id,
            snapshot=target.snapshot,
            assignments=[Binding(binder_index=0, term="12")],
        ),
        target,
        env,
    )
    assert b_ok.checks[0].status == CheckStatus.COMPLETED
    assert b_ok.evidence[0].verification == VerificationStatus.VERIFIED
    assert b_ok.evidence[0].proof is not None
    assert b_ok.evidence[0].proof.premises_verified is True
    assert b_ok.evidence[0].proof.witness_digest is not None
    assert any(fnd.rule_id == "LSG301" for fnd in b_ok.findings)


# ---------------------------------------------------------------------------
# B1 acceptance-fix regressions: replay artifact content addressing & atomicity
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.parametrize("use_worker", [True, False])
@pytest.mark.slow
def test_replay_artifacts_distinct_for_same_target_and_idempotent(
    tmp_path: Path,
    use_worker: bool,
) -> None:
    """Two distinct valid proofs for the same target must never overwrite each other."""
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "NatArtifacts.lean", code, "bad_nat_sub")
    env = _make_env(f, decl, tmp_path=tmp_path, use_worker=use_worker)

    def _run(cid: str, a: str, b: str):
        cand = Candidate(
            candidate_id=cid,
            source_evidence_id="ev_model",
            member_id=target.target_id,
            snapshot=target.snapshot,
            assignments=[Binding(binder_index=0, term=a), Binding(binder_index=1, term=b)],
        )
        return verify_candidate(cand, target, env)

    b1 = _run("cand_01", "0", "1")
    b2 = _run("cand_02", "0", "2")
    ev1, ev2 = b1.evidence[0], b2.evidence[0]
    assert ev1.verification == VerificationStatus.VERIFIED
    assert ev2.verification == VerificationStatus.VERIFIED
    assert ev1.artifact_ref is not None and ev1.artifact_digest is not None
    assert ev2.artifact_ref is not None and ev2.artifact_digest is not None
    assert ev1.artifact_digest != ev2.artifact_digest
    assert ev1.artifact_ref != ev2.artifact_ref

    hex1 = ev1.artifact_digest.split(":", 1)[1]
    hex2 = ev2.artifact_digest.split(":", 1)[1]
    assert len(hex1) == 64 and hex1 in ev1.artifact_ref
    assert len(hex2) == 64 and hex2 in ev2.artifact_ref

    p1 = tmp_path / ev1.artifact_ref
    p2 = tmp_path / ev2.artifact_ref
    assert p1.is_file() and p2.is_file()
    raw1 = p1.read_bytes()
    raw2 = p2.read_bytes()
    assert "sha256:" + hashlib.sha256(raw1).hexdigest() == ev1.artifact_digest
    assert "sha256:" + hashlib.sha256(raw2).hexdigest() == ev2.artifact_digest
    assert "(0) (1)" in raw1.decode("utf-8")
    assert "(0) (2)" in raw2.decode("utf-8")

    # Idempotent re-submission: same ref & digest, file mtime untouched, no stray tmp files
    mtime1_before = p1.stat().st_mtime_ns
    b1_again = _run("cand_01_again", "0", "1")
    ev1_again = b1_again.evidence[0]
    assert ev1_again.artifact_ref == ev1.artifact_ref
    assert ev1_again.artifact_digest == ev1.artifact_digest
    assert p1.stat().st_mtime_ns == mtime1_before
    assert not list((tmp_path / "artifacts").glob("*.tmp"))


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_replay_artifacts_concurrent_verify_and_persist_integrity(tmp_path: Path) -> None:
    """Concurrent distinct and duplicate writes stay atomic, collision-free, and digest-consistent."""
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "NatConc.lean", code, "bad_nat_sub")
    env = _make_env(f, decl, tmp_path=tmp_path, use_worker=True)

    pairs = [("0", "1"), ("0", "2"), ("0", "1"), ("1", "2"), ("0", "2"), ("0", "3")]

    def _verify_pair(item: tuple[int, tuple[str, str]]) -> tuple[tuple[str, str], str, str]:
        idx, (a, b) = item
        cand = Candidate(
            candidate_id=f"cand_conc_{idx}",
            source_evidence_id="ev_model",
            member_id=target.target_id,
            snapshot=target.snapshot,
            assignments=[Binding(binder_index=0, term=a), Binding(binder_index=1, term=b)],
        )
        batch = verify_candidate(cand, target, env)
        ev = batch.evidence[0]
        assert ev.verification == VerificationStatus.VERIFIED
        assert ev.artifact_ref is not None and ev.artifact_digest is not None
        assert any(fnd.rule_id == "LSG301" for fnd in batch.findings)
        return (a, b), ev.artifact_ref, ev.artifact_digest

    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(_verify_pair, enumerate(pairs)))

    by_pair: dict[tuple[str, str], tuple[str, str]] = {}
    distinct_refs: set[str] = set()
    for pair, ref, dig in results:
        file_bytes = (tmp_path / ref).read_bytes()
        assert "sha256:" + hashlib.sha256(file_bytes).hexdigest() == dig
        if pair in by_pair:
            assert by_pair[pair] == (ref, dig)
        else:
            by_pair[pair] = (ref, dig)
            distinct_refs.add(ref)
    assert len(distinct_refs) == 4

    # High-contention concurrent persistence of identical & distinct snippets
    snippets = [f"-- proof {i}\ntheorem p{i} : True := trivial\n" for i in range(4)] * 4
    with ThreadPoolExecutor(max_workers=8) as pool:
        persisted = list(
            pool.map(
                lambda s: _persist_proof_artifact(env, goal_digest="sha256:" + "a" * 64, snippet=s),
                snippets,
            )
        )
    for snip, (ref, dig) in zip(snippets, persisted, strict=True):
        assert ref is not None and dig is not None
        expected_bytes = snip.encode("utf-8")
        expected_dig = "sha256:" + hashlib.sha256(expected_bytes).hexdigest()
        assert dig == expected_dig
        assert (tmp_path / ref).read_bytes() == expected_bytes
    assert not list((tmp_path / "artifacts").glob("*.tmp"))


def test_persist_proof_artifact_checks_root_before_write_and_recovers_corrupt(tmp_path: Path) -> None:
    proj_dir = tmp_path / "proj"
    proj_dir.mkdir()
    outside_dir = tmp_path / "outside_artifacts"
    lean_file = proj_dir / "T.lean"
    lean_file.write_text("theorem t : True := trivial\n", encoding="utf-8")
    decl = DeclIR(declName="t", kind="theorem", prettyType="True")

    # Outside artifact_root -> returns (None, None) without creating directory or file
    outside_env = VerifyEnv(
        file_path=lean_file,
        decl=decl,
        artifact_dir=outside_dir,
        artifact_root=proj_dir,
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    assert _persist_proof_artifact(outside_env, snippet="example : True := trivial\n") == (None, None)
    assert not outside_dir.exists()

    # Digest-only -> returns (None, None) without creating directory or file
    art_dir = proj_dir / "artifacts"
    digest_env = VerifyEnv(
        file_path=lean_file,
        decl=decl,
        artifact_dir=art_dir,
        artifact_root=proj_dir,
        retention=RetentionPolicy.DIGEST_ONLY,
    )
    assert _persist_proof_artifact(digest_env, snippet="example : True := trivial\n") == (None, None)
    assert not art_dir.exists()

    # Corrupt file at content-addressed path is atomically replaced with exact bytes
    replay_env = digest_env.model_copy(update={"retention": RetentionPolicy.REPLAY_ALLOWED})
    good_snip = "example : True := trivial\n"
    expected_hex = hashlib.sha256(good_snip.encode("utf-8")).hexdigest()
    art_dir.mkdir()
    corrupt_path = art_dir / f"negation_{expected_hex}.lean"
    corrupt_path.write_bytes(b"corrupted content")

    ref, dig = _persist_proof_artifact(replay_env, snippet=good_snip)
    assert ref == f"artifacts/negation_{expected_hex}.lean"
    assert dig == f"sha256:{expected_hex}"
    assert corrupt_path.read_bytes() == good_snip.encode("utf-8")
    assert not list(art_dir.glob("*.tmp"))
@pytest.mark.slow
def test_persist_proof_artifact_concurrent_fresh_dir_no_none(tmp_path: Path) -> None:
    r"""Reproduces the 4-thread fresh-directory Windows \\?\ prefix race across 20 rounds."""
    ns = [1, 2, 1, 3, 2, 4]
    for r in range(20):
        rdir = tmp_path / f"r{r}"
        rdir.mkdir()
        lean_file = rdir / "T.lean"
        lean_file.write_text("theorem t : True := trivial\n", encoding="utf-8")
        art_dir = rdir / "artifacts"
        decl = DeclIR(declName="t", kind="theorem", prettyType="True")
        env = VerifyEnv(
            file_path=lean_file,
            decl=decl,
            artifact_dir=art_dir,
            artifact_root=rdir,
            retention=RetentionPolicy.REPLAY_ALLOWED,
        )

        def _write(n: int, _env: VerifyEnv = env) -> tuple[int, tuple[str | None, str | None]]:
            return n, _persist_proof_artifact(_env, goal_digest="sha256:" + "0" * 64, snippet=str(n))

        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(_write, ns))

        for n, (ref, dig) in results:
            assert ref is not None and dig is not None, f"round {r} n={n} returned {(ref, dig)}"
            expected_bytes = str(n).encode("utf-8")
            expected_hex = hashlib.sha256(expected_bytes).hexdigest()
            assert ref == f"artifacts/negation_{expected_hex}.lean"
            assert dig == f"sha256:{expected_hex}"
            assert (rdir / ref).read_bytes() == expected_bytes
        assert not list(art_dir.glob("*.tmp"))


def test_canonical_path_strips_windows_extended_prefixes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    r"""Windows \\?\ and \\?\UNC\ prefixes normalize consistently without mutating global os.name."""
    import os
    from pathlib import PureWindowsPath
    from types import SimpleNamespace

    from lean_faith import witness_lifter

    orig_os_name = os.name

    class _FakePath:
        def __init__(self, resolved: PureWindowsPath) -> None:
            self._resolved = resolved

        def resolve(self, strict: bool = False) -> PureWindowsPath:
            assert strict is False
            return self._resolved

    # Replace only module-local bindings so pathlib.Path factory and global os.name stay untouched.
    monkeypatch.setattr(witness_lifter, "os", SimpleNamespace(name="nt"))
    monkeypatch.setattr(witness_lifter, "Path", PureWindowsPath)

    # Drive-letter path: extended prefix vs unprefixed control
    drive_root = PureWindowsPath(r"C:\repo")
    drive_expected = PureWindowsPath(r"C:\repo\artifacts\negation_abc.lean")
    drive_prefixed = _canonical_path(
        _FakePath(PureWindowsPath(r"\\?\C:\repo\artifacts\negation_abc.lean"))  # type: ignore[arg-type]
    )
    drive_plain = _canonical_path(
        _FakePath(PureWindowsPath(r"C:\repo\artifacts\negation_abc.lean"))  # type: ignore[arg-type]
    )
    assert drive_prefixed == drive_expected
    assert drive_plain == drive_expected
    assert drive_prefixed.relative_to(drive_root) == PureWindowsPath(r"artifacts\negation_abc.lean")
    assert drive_plain.relative_to(drive_root) == PureWindowsPath(r"artifacts\negation_abc.lean")

    # UNC path: extended prefix vs unprefixed control
    unc_root = PureWindowsPath(r"\\server\share")
    unc_expected = PureWindowsPath(r"\\server\share\dir\negation_abc.lean")
    unc_prefixed = _canonical_path(
        _FakePath(PureWindowsPath(r"\\?\UNC\server\share\dir\negation_abc.lean"))  # type: ignore[arg-type]
    )
    unc_plain = _canonical_path(
        _FakePath(PureWindowsPath(r"\\server\share\dir\negation_abc.lean"))  # type: ignore[arg-type]
    )
    assert unc_prefixed == unc_expected
    assert unc_plain == unc_expected
    assert unc_prefixed.relative_to(unc_root) == PureWindowsPath(r"dir\negation_abc.lean")
    assert unc_plain.relative_to(unc_root) == PureWindowsPath(r"dir\negation_abc.lean")

    # Global os.name must remain untouched; module-local POSIX stub leaves resolved path as-is.
    assert os.name == orig_os_name
    monkeypatch.setattr(witness_lifter, "os", SimpleNamespace(name="posix"))
    raw_unc = PureWindowsPath(r"\\?\UNC\server\share\dir")
    assert _canonical_path(_FakePath(raw_unc)) == raw_unc  # type: ignore[arg-type]

def test_persist_proof_artifact_rejects_escaping_symlink(tmp_path: Path) -> None:
    proj_dir = tmp_path / "proj"
    proj_dir.mkdir()
    art_dir = proj_dir / "artifacts"
    art_dir.mkdir()
    outside = tmp_path / "outside.lean"
    outside.write_bytes(b"outside-sentinel")
    lean_file = proj_dir / "T.lean"
    lean_file.write_text("theorem t : True := trivial\n", encoding="utf-8")
    decl = DeclIR(declName="t", kind="theorem", prettyType="True")
    snip = "example : True := trivial\n"
    hex_digest = hashlib.sha256(snip.encode("utf-8")).hexdigest()
    link_path = art_dir / f"negation_{hex_digest}.lean"
    try:
        link_path.symlink_to(outside)
    except OSError:
        pytest.skip("OS does not permit symlink creation without elevated privileges")

    env = VerifyEnv(
        file_path=lean_file,
        decl=decl,
        artifact_dir=art_dir,
        artifact_root=proj_dir,
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    assert _persist_proof_artifact(env, snippet=snip) == (None, None)
    assert link_path.is_symlink()
    assert outside.read_bytes() == b"outside-sentinel"
    assert not list(art_dir.glob("*.tmp"))


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.parametrize("use_worker", [True, False])
@pytest.mark.slow
def test_replay_allowed_persist_failure_revokes_lsg301(tmp_path: Path, use_worker: bool) -> None:
    """When artifacts path is a regular file under REPLAY_ALLOWED, downgrade to incomplete/unknown."""
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "NatPersistFail.lean", code, "bad_nat_sub")
    blocker = tmp_path / "artifacts"
    blocker.write_text("not a dir", encoding="utf-8")

    env = _make_env(f, decl, tmp_path=tmp_path, use_worker=use_worker)
    cand = Candidate(
        candidate_id=f"cand_persist_fail_{use_worker}",
        source_evidence_id="ev_model",
        member_id=target.target_id,
        snapshot=target.snapshot,
        assignments=[Binding(binder_index=0, term="0"), Binding(binder_index=1, term="2")],
    )
    batch = verify_candidate(cand, target, env)
    chk = batch.checks[0]
    ev = batch.evidence[0]
    assert chk.status == CheckStatus.INCOMPLETE
    assert chk.reason_code == "artifact_persist_failed"
    assert ev.verification == VerificationStatus.UNKNOWN
    assert ev.artifact_ref is None
    assert ev.artifact_digest is None
    assert ev.detail is not None and ev.detail.failure_code == "artifact_persist_failed"
    assert not any(fnd.rule_id == "LSG301" for fnd in batch.findings)
    assert any(err.code == "artifact_persist_failed" for err in batch.errors)
    assert blocker.is_file() and blocker.read_text(encoding="utf-8") == "not a dir"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_replay_missing_dir_digest_only_and_legacy_lifter_compat(tmp_path: Path) -> None:
    """REPLAY_ALLOWED without artifact_dir revokes; DIGEST_ONLY and legacy lifter still verify."""
    code = "theorem bad_nat_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    f, decl, target = _setup_file_and_target(tmp_path, "NatPersistCompat.lean", code, "bad_nat_sub")
    cand = Candidate(
        candidate_id="cand_compat",
        source_evidence_id="ev_model",
        member_id=target.target_id,
        snapshot=target.snapshot,
        assignments=[Binding(binder_index=0, term="0"), Binding(binder_index=1, term="2")],
    )

    # 1. REPLAY_ALLOWED with artifact_dir=None -> INCOMPLETE/UNKNOWN, no LSG301
    env_no_dir = VerifyEnv(
        file_path=f,
        decl=decl,
        artifact_dir=None,
        artifact_root=None,
        retention=RetentionPolicy.REPLAY_ALLOWED,
        expected_source_digest=target.snapshot,
        use_worker=False,
    )
    b_no_dir = verify_candidate(cand, target, env_no_dir)
    assert b_no_dir.checks[0].status == CheckStatus.INCOMPLETE
    assert b_no_dir.checks[0].reason_code == "artifact_persist_failed"
    assert b_no_dir.evidence[0].verification == VerificationStatus.UNKNOWN
    assert b_no_dir.evidence[0].artifact_ref is None
    assert not any(fnd.rule_id == "LSG301" for fnd in b_no_dir.findings)

    # 2. verify_witness_with_receipt aborts immediately on artifact_persist_failed (no fallback)
    blocker = tmp_path / "artifacts"
    blocker.write_text("not a dir", encoding="utf-8")
    witness = DivergingWitness(
        object_description="a = 0, b = 2",
        lhs_value="2",
        rhs_value="0",
        explanation="Natural subtraction truncates at 0.",
        optional_lean_example=(
            "example : \u00ac (\u2200 (a b : Nat), (a - b) + b = a) := by\n"
            "  intro h; have := h 0 2; omega\n"
        ),
    )
    with patch("lean_faith.witness_lifter.verify_candidate", wraps=verify_candidate) as spy:
        wwr_batch, wwr_ok, _note, wwr_snip = verify_witness_with_receipt(
            decl=decl,
            file_path=f,
            witness=witness,
            retention=RetentionPolicy.REPLAY_ALLOWED,
            artifact_dir=blocker,
            artifact_root=tmp_path,
            target_ref=target,
            use_worker=False,
        )
    assert spy.call_count == 1
    assert wwr_ok is False and wwr_snip is None
    assert wwr_batch is not None
    assert wwr_batch.checks[0].status == CheckStatus.INCOMPLETE
    assert wwr_batch.checks[0].reason_code == "artifact_persist_failed"
    assert wwr_batch.evidence[0].verification == VerificationStatus.UNKNOWN
    assert not any(fnd.rule_id == "LSG301" for fnd in wwr_batch.findings)

    # 3. DIGEST_ONLY does not require disk writes (even when artifact_dir is None or a file)
    for digest_art_dir in (None, blocker):
        env_digest = VerifyEnv(
            file_path=f,
            decl=decl,
            artifact_dir=digest_art_dir,
            artifact_root=tmp_path if digest_art_dir is not None else None,
            retention=RetentionPolicy.DIGEST_ONLY,
            expected_source_digest=target.snapshot,
            use_worker=False,
        )
        b_digest = verify_candidate(cand, target, env_digest)
        assert b_digest.checks[0].status == CheckStatus.COMPLETED
        assert b_digest.evidence[0].verification == VerificationStatus.VERIFIED
        assert b_digest.evidence[0].artifact_ref is None
        assert b_digest.evidence[0].artifact_digest is None
        assert any(fnd.rule_id == "LSG301" for fnd in b_digest.findings)

    # 4. Legacy lift_witness_to_lean_refutation direct call remains compatible without artifact_dir
    legacy_ok, legacy_note, legacy_snip = lift_witness_to_lean_refutation(
        decl=decl,
        file_path=f,
        witness=DivergingWitness(
            object_description="a = 0, b = 2",
            lhs_value="2",
            rhs_value="0",
            explanation="Natural subtraction truncates at 0.",
        ),
    )
    assert legacy_ok is True, legacy_note
    assert legacy_snip is not None and "_lf_witness_check" in legacy_snip
