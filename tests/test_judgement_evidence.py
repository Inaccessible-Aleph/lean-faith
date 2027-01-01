"""B3 tests: model protocol/retry/majority, numeric slice, R02 joint-root replay, and R01 strict diff."""

from __future__ import annotations

import shutil
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

import pytest

from lean_faith.audit_result import (
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckStatus,
    Claim,
    ClaimKind,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    ModelStage,
    OnIncompletePolicy,
    Policy,
    ProofDetail,
    RetentionPolicy,
    Translation,
    Usage,
    VerificationStatus,
    canonical_digest,
)
from lean_faith.cache import ModelCache, TargetBindingContext
from lean_faith.config import ProjectConfig
from lean_faith.equiv import _classify_diff_decl_hits, _parse_axiom_lists
from lean_faith.ir import DeclIR, EquivalenceResult, LocalDefIR, ProbeOutput, Severity
from lean_faith.llm_auditor import (
    _BLIND_SYSTEM_PROMPT,
    _build_blind_user_prompt,
    prepare_request,
    run_llm_audit,
    run_llm_audit_with_evidence,
    validate_stage_response,
)
from lean_faith.num_falsifier import should_run_numeric_check
from lean_faith.pipeline import (
    AuditConfig,
    AuditRequest,
    _audit_extracted_file,
    audit_file,
    audit_v2_with_v1,
)

CLEAN = "theorem target (n : Nat) : n < n+1 := by omega\n"
JOINT_AB = (
    "theorem partA (n : Nat) : n < n + 1 := by omega\n"
    "theorem partB (a b : Nat) : a - b + b = a := by sorry\n"
)


@pytest.fixture
def source(tmp_path: Path) -> Path:
    p = tmp_path / "Test.lean"
    p.write_text(CLEAN, encoding="utf-8")
    return p


@pytest.fixture
def model():
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")) as create_mock,
        patch("lean_faith.llm_auditor._call_openai_json", return_value=({}, 1, 1)) as call_mock,
    ):
        call_mock.create_mock = create_mock
        yield call_mock


def _judge(model, **extra):
    data = {
        "verdict": "MISFORMALIZED",
        "diverging_witness": {"object_description": "test point n = 0"},
    }
    data.update(extra)
    model.side_effect = [({"blind_translation": "successor"}, 1, 1), (data, 1, 1)]


# ---------------------------------------------------------------------------
# Migrated tests from lean-faith-review-bf8f641/test_review.py
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_truth_is_not_alignment(source: Path, model) -> None:
    _judge(model, suggested_lean_signature="∀ n : Nat, n ≤ n")
    rep = audit_file(
        source,
        AuditConfig(
            run_llm=True,
            use_cache=False,
            verify_witness=True,
            inline_spec="Every natural number is less than or equal to itself",
        ),
    )
    assert rep.results[0].llm_verdict.verdict != "ALIGNED"
    assert any(f.rule_id in ("LSG302", "LSG303", "LSG301") for f in rep.results[0].findings)


def test_empty_judge(source: Path, model) -> None:
    r = audit_file(source, AuditConfig(run_llm=True, use_cache=False, inline_spec="successor"))
    assert r.errors or r.results[0].llm_verdict.verdict != "ALIGNED"
    assert r.errors
    assert r.results[0].llm_verdict.stage_status == "error"
    assert r.results[0].llm_verdict.verdict == "UNSPECIFIED"


def test_numeric_input(source: Path, model) -> None:
    model.side_effect = [({"blind_translation": "exp"}, 1, 1), ({"verdict": "ALIGNED"}, 1, 1)]
    d = DeclIR(
        declName="demo",
        kind="theorem",
        prettyType="∀ x : ℝ, Real.exp x = f2 x",
        localDefs=[
            LocalDefIR(
                name=f"f{i}",
                alias=f"Alias{i}",
                kind="def",
                prettyType="ℝ → ℝ",
                prettyBody="Real.exp",
                shadowsStandard=False,
            )
            for i in range(3)
        ],
    )
    with patch("lean_faith.llm_auditor.should_run_numeric_check", return_value=False) as gate:
        verdict, _ = run_llm_audit(d, source, "exp", [], numeric_check=True)
    assert should_run_numeric_check(gate.call_args.args[0])
    assert verdict.numeric_checks_run == 0
    assert verdict.numeric_not_run_reason == "no_analytic_construct" or verdict.numeric_not_run_reason is not None


# ---------------------------------------------------------------------------
# Step 1: Protocol validation, retry cap, strict majority, abstention, numeric
# ---------------------------------------------------------------------------


def test_validate_stage_response_rejects_bad_shapes() -> None:
    assert not validate_stage_response(ModelStage.TRANSLATE, [])[0]
    assert not validate_stage_response(ModelStage.TRANSLATE, {"blind_translation": "   "})[0]
    assert not validate_stage_response(ModelStage.TRANSLATE, {"blind_translation": "ok", "formal_clauses": "bad"})[0]
    assert validate_stage_response(ModelStage.TRANSLATE, {"blind_translation": "ok", "formal_clauses": ["a"]})[0]

    assert not validate_stage_response(ModelStage.JUDGE, {"verdict": "UNKNOWN_ENUM"})[0]
    assert not validate_stage_response(ModelStage.JUDGE, {"verdict": "ALIGNED", "confidence": float("inf")})[0]
    assert not validate_stage_response(ModelStage.JUDGE, {"verdict": "ALIGNED", "diverging_witness": "bad"})[0]
    assert validate_stage_response(ModelStage.JUDGE, {"verdict": "ALIGNED"})[0]

    assert not validate_stage_response(ModelStage.ARBITRATE, {"verdict": "ALIGNED"})[0]
    assert not validate_stage_response(ModelStage.ARBITRATE, {"verdict": "ALIGNED", "summary": "  "})[0]
    assert validate_stage_response(ModelStage.ARBITRATE, {"verdict": "ALIGNED", "summary": "checked"})[0]


def test_stage_retry_cap_and_no_cache_on_invalid(tmp_path: Path, source: Path, model) -> None:
    cache = ModelCache(tmp_path / "mc", retention=RetentionPolicy.REPLAY_ALLOWED)
    decl = DeclIR(declName="target", kind="theorem", prettyType="∀ n : Nat, n < n + 1")

    # 1. Invalid translate exhausted -> exactly 2 calls (1 + 1 retry), retries=1, max_retries=0, not cached
    model.side_effect = [({"blind_translation": ""}, 10, 2), ({}, 12, 3)]
    v1, f1 = run_llm_audit(
        decl, source, "succ", [], cache=cache, retention=RetentionPolicy.REPLAY_ALLOWED
    )
    assert model.call_count == 2
    assert all(c.kwargs.get("retries") == 1 for c in model.call_args_list)
    assert model.create_mock.call_args.kwargs.get("max_retries") == 0
    assert v1.stage_status == "error"
    assert v1.verdict == "UNSPECIFIED"
    assert v1.model_calls == 2
    assert v1.prompt_tokens == 22 and v1.completion_tokens == 5
    assert f1 == []
    assert not list((tmp_path / "mc").rglob("*.json"))

    # 2. Invalid judge exhausted -> translate cached? No, translate succeeded so 1 call then 2 judge calls
    model.reset_mock()
    model.side_effect = [
        ({"blind_translation": "successor"}, 7, 3),
        ({"verdict": "BOGUS"}, 11, 4),
        ({"verdict": ""}, 13, 5),
    ]
    v2, f2 = run_llm_audit(
        decl, source, "succ", [], cache=cache, retention=RetentionPolicy.REPLAY_ALLOWED
    )
    assert model.call_count == 3
    assert v2.stage_status == "error"
    assert v2.verdict == "UNSPECIFIED"
    assert v2.model_calls == 3
    assert f2 == []

    # 3. Arbiter invalid exhausted -> translate (new escalate_model key)=1; judge=1; arbiter=2
    model.reset_mock()
    model.side_effect = [
        ({"blind_translation": "successor"}, 3, 1),
        ({"verdict": "SUSPICIOUS", "summary": "maybe"}, 5, 2),
        ({"verdict": "ALIGNED"}, 6, 1),  # missing required summary on ARBITRATE
        ({"verdict": "NOPE", "summary": "bad"}, 8, 1),
    ]
    v3, _ = run_llm_audit(
        decl,
        source,
        "succ",
        [],
        escalate_model="arbiter-x",
        cache=cache,
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    assert model.call_count == 4  # translate=1; judge=1; arbiter=2 (1 + 1 retry)
    assert v3.stage_status == "error"
    assert v3.verdict == "UNSPECIFIED"
    assert v3.error_reason and "arbitrate_invalid" in v3.error_reason


def test_strict_majority_tie_and_invalid_exhaustion(source: Path, model) -> None:
    decl = DeclIR(declName="target", kind="theorem", prettyType="∀ n : Nat, n < n + 1")

    # 3-way split (no strict majority) -> abstained UNDECIDABLE + LSG304
    model.side_effect = [
        ({"blind_translation": "t0"}, 1, 1),
        ({"verdict": "ALIGNED", "summary": "a"}, 1, 1),
        ({"blind_translation": "t1"}, 1, 1),
        ({"verdict": "MISFORMALIZED", "summary": "m"}, 1, 1),
        ({"blind_translation": "t2"}, 1, 1),
        ({"verdict": "SUSPICIOUS", "summary": "s"}, 1, 1),
    ]
    v_split, f_split = run_llm_audit(decl, source, "succ", [], samples=3, numeric_check=False)
    assert v_split.verdict == "UNDECIDABLE"
    assert v_split.stage_status == "abstained"
    assert v_split.abstain_reason == "no_majority"
    assert any(f.rule_id == "LSG304" for f in f_split)

    # 2-way tie -> abstained
    model.reset_mock()
    model.side_effect = [
        ({"blind_translation": "t0"}, 1, 1),
        ({"verdict": "ALIGNED", "summary": "a"}, 1, 1),
        ({"blind_translation": "t1"}, 1, 1),
        ({"verdict": "MISFORMALIZED", "summary": "m"}, 1, 1),
    ]
    v_tie, f_tie = run_llm_audit(decl, source, "succ", [], samples=2, numeric_check=False)
    assert v_tie.verdict == "UNDECIDABLE"
    assert v_tie.abstain_reason == "no_majority"
    assert any(f.rule_id == "LSG304" for f in f_tie)

    # 2-of-3 strict majority -> ALIGNED
    model.reset_mock()
    model.side_effect = [
        ({"blind_translation": "t0"}, 1, 1),
        ({"verdict": "ALIGNED", "summary": "a"}, 1, 1),
        ({"blind_translation": "t1"}, 1, 1),
        ({"verdict": "ALIGNED", "summary": "a2"}, 1, 1),
        ({"blind_translation": "t2"}, 1, 1),
        ({"verdict": "MISFORMALIZED", "summary": "m"}, 1, 1),
    ]
    v_maj, _ = run_llm_audit(decl, source, "succ", [], samples=3, numeric_check=False)
    assert v_maj.verdict == "ALIGNED"
    assert v_maj.stage_status == "completed"

    # 3 samples where 2 fail validation -> valid_count=1 <= 3/2 -> error (not ALIGNED, not abstained)
    model.reset_mock()
    model.side_effect = [
        ({"blind_translation": "t0"}, 1, 1),
        ({"verdict": "ALIGNED", "summary": "a"}, 1, 1),
        ({"blind_translation": ""}, 1, 1),
        ({"blind_translation": ""}, 1, 1),
        ({"blind_translation": ""}, 1, 1),
        ({"blind_translation": ""}, 1, 1),
    ]
    v_exh, _ = run_llm_audit(decl, source, "succ", [], samples=3, numeric_check=False)
    assert v_exh.stage_status == "error"
    assert v_exh.verdict == "UNSPECIFIED"
    assert v_exh.error_reason and v_exh.error_reason.startswith("invalid_exhausted:1/3")


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_fix_equiv_does_not_suppress_semantic_verdict(source: Path, model) -> None:
    decl = DeclIR(declName="target", kind="theorem", prettyType="∀ (n : Nat), n < n + 1")
    model.side_effect = [
        ({"blind_translation": "n < n + 1"}, 10, 5),
        (
            {
                "verdict": "MISFORMALIZED",
                "summary": "Claimed mismatch despite equivalent suggested fix.",
                "suggested_lean_signature": "∀ (n : Nat), n < n + 1",
                "diverging_witness": {"object_description": "claimed point n = 0"},
            },
            20,
            5,
        ),
    ]
    verdict, findings = run_llm_audit(
        decl, source, "successor property", [], verify_witness=True, numeric_check=False
    )
    assert verdict.fix_equivalence is not None
    assert verdict.fix_equivalence.relation == "EQUIVALENT"
    assert verdict.verdict == "MISFORMALIZED"
    assert any(f.rule_id == "LSG302" for f in findings)
    assert verdict.diverging_witness is not None
    assert "does not suppress semantic verdict" in (verdict.diverging_witness.kernel_check_note or "")


def test_numeric_check_on_cached_aligned_and_abstract_space(tmp_path: Path, source: Path, model) -> None:
    cache = ModelCache(tmp_path / "num_mc", retention=RetentionPolicy.REPLAY_ALLOWED)
    decl = DeclIR(
        declName="analyticChain",
        kind="theorem",
        prettyType="∀ x : ℝ, Real.exp x = f2 x",
        localDefs=[
            LocalDefIR(
                name=f"f{i}",
                alias=f"Alias{i}",
                kind="def",
                prettyType="ℝ → ℝ",
                prettyBody="Real.exp",
                shadowsStandard=False,
            )
            for i in range(3)
        ],
    )
    # Cold: translate + judge (ALIGNED) + numeric codegen (not evaluable)
    model.side_effect = [
        ({"blind_translation": "exp chain"}, 10, 5),
        ({"verdict": "ALIGNED", "summary": "ok"}, 20, 5),
        ({"evaluable": False, "reason": "symbolic_only"}, 30, 8),
    ]
    v1, _, b1 = run_llm_audit_with_evidence(
        decl, source, "exp", [], numeric_check=True, cache=cache, retention=RetentionPolicy.REPLAY_ALLOWED
    )
    assert v1.cached is False
    assert v1.numeric_checks_run == 1
    assert v1.model_calls == 3
    assert v1.prompt_tokens == 60
    assert any(ev.kind == EvidenceKind.NUMERIC and ev.verification == VerificationStatus.UNVERIFIED for b in b1 for ev in b.evidence)

    # Hot: translate + judge HIT cache, numeric still runs live -> cached=False, model_calls=1, hist preserved
    model.reset_mock()
    model.side_effect = [({"evaluable": False, "reason": "symbolic_only"}, 15, 4)]
    v2, _, _ = run_llm_audit_with_evidence(
        decl, source, "exp", [], numeric_check=True, cache=cache, retention=RetentionPolicy.REPLAY_ALLOWED
    )
    assert v2.cached is False
    assert v2.numeric_checks_run == 1
    assert v2.model_calls == 1
    assert v2.prompt_tokens == 15 and v2.completion_tokens == 4
    assert v2.historical_prompt_tokens == 30 and v2.historical_completion_tokens == 10

    # Abstract space negative test
    abs_decl = decl.model_copy(update={"prettyType": "∀ [MetricSpace X] (x : ℝ), Real.exp x = f2 x"})
    model.reset_mock()
    model.side_effect = [
        ({"blind_translation": "abstract"}, 5, 2),
        ({"verdict": "ALIGNED", "summary": "ok"}, 5, 2),
    ]
    v_abs, _ = run_llm_audit(abs_decl, source, "exp", [], numeric_check=True)
    assert v_abs.numeric_checks_run == 0
    assert v_abs.numeric_not_run_reason == "abstract_space"


# ---------------------------------------------------------------------------
# Step 2: R02 joint-root cold/hot proof replay, timeout, digest_only, partial hit
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_r02_joint_root_cold_hot_replay_and_timeout(tmp_path: Path, model) -> None:
    lean_file = tmp_path / "Joint.lean"
    lean_file.write_text(JOINT_AB, encoding="utf-8")
    cache_dir = tmp_path / "cache"
    policy = Policy(
        fail_on=Severity.HIGH,
        on_incomplete=OnIncompletePolicy.FAIL,
        strict=False,
        allow_empty=False,
        version="1",
    )

    def _model_responses():
        return [
            ({"blind_translation": "partA says n < n+1; partB says a - b + b = a"}, 100, 20),
            (
                {
                    "verdict": "MISFORMALIZED",
                    "sci_category": "S-NatSubTruncation",
                    "summary": "partB fails on Nat because subtraction truncates at 0.",
                    "diverging_witness": {
                        "object_description": "partB at a = 0, b = 1",
                        "lean_truth_value": "False",
                        "informal_truth_value": "True",
                        "optional_lean_example": "example : ¬ (∀ a b : Nat, a - b + b = a) := by intro h; have := h 0 1; omega",
                    },
                },
                200,
                40,
            ),
        ]

    cfg_cold = AuditConfig(
        roots=["partA", "partB"],
        run_probes=False,
        run_llm=True,
        verify_witness=True,
        use_cache=True,
        cache_dir=cache_dir,
        retention=RetentionPolicy.REPLAY_ALLOWED,
        inline_spec="partA: n < n+1; partB: a - b + b = a over integers",
    )

    # 1. Cold run: model called twice, B1 certifies LSG301 bound strictly to partB
    model.side_effect = _model_responses()
    r_cold_v2, r_cold_v1 = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg_cold), policy)
    assert model.call_count == 2
    assert r_cold_v1.results[0].llm_verdict.candidate_member == "partB"
    by_id = {t.target_id: t for t in r_cold_v2.targets}
    lsg301_cold = [f for f in r_cold_v2.findings if f.rule_id == "LSG301"]
    assert len(lsg301_cold) == 1
    b_target = by_id[lsg301_cold[0].target_ids[0]]
    assert b_target.full_name == "partB"
    assert not any(f.rule_id == "LSG302" for f in r_cold_v2.findings)
    cold_verify_checks = [c for c in r_cold_v2.checks if c.check_kind.startswith("verify")]
    assert cold_verify_checks and cold_verify_checks[0].status == CheckStatus.COMPLETED
    cold_ev = {e.id: e for e in r_cold_v2.evidence}
    cert_ev = cold_ev[lsg301_cold[0].evidence_ids[0]]
    assert cert_ev.proof is not None and not cert_ev.proof.check_qualified()
    assert cert_ev.proof.formal_target_id == b_target.target_id

    # 2. Hot run: 0 new model calls & 0 new tokens, B1 still re-verifies LIVE on partB
    model.reset_mock()
    model.side_effect = AssertionError("hot replay must not call model")
    r_hot_v2, r_hot_v1 = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg_cold), policy)
    assert model.call_count == 0
    assert r_hot_v1.results[0].llm_verdict.cached is True
    assert r_hot_v1.results[0].llm_verdict.prompt_tokens == 0
    assert r_hot_v1.results[0].llm_verdict.completion_tokens == 0
    assert r_hot_v1.results[0].llm_verdict.historical_prompt_tokens == 300
    assert r_hot_v1.results[0].llm_verdict.historical_completion_tokens == 60
    lsg301_hot = [f for f in r_hot_v2.findings if f.rule_id == "LSG301"]
    assert len(lsg301_hot) == 1
    hot_verify_checks = [c for c in r_hot_v2.checks if c.check_kind.startswith("verify")]
    assert hot_verify_checks and hot_verify_checks[0].execution_source == ExecutionSource.LIVE

    # 3. Permuted roots [partB, partA]: still hits model cache (0 calls) and verifies partB
    cfg_perm = replace(cfg_cold, roots=["partB", "partA"])
    r_perm_v2, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg_perm), policy)
    assert model.call_count == 0
    lsg301_perm = [f for f in r_perm_v2.findings if f.rule_id == "LSG301"]
    assert len(lsg301_perm) == 1

    # 4. Forced timeout on B1 revokes LSG301 while preserving LSG302 risk
    def _fake_timeout_verify(*, decl, file_path, witness, target_ref=None, check_id=None, **kwargs):
        tid = target_ref.target_id if target_ref is not None else f"decl:{decl.declName}"
        cid = check_id or f"chk_verify_{tid}"
        eid = f"ev_{cid}_timeout"
        ctx = canonical_digest({"tid": tid}, namespace="check_ctx")
        batch = CheckBatch(
            checks=[
                CheckRun(
                    check_id=cid,
                    check_kind="verify.negation",
                    target_ids=[tid],
                    layer=CheckLayer.L3_WITNESS,
                    required=True,
                    status=CheckStatus.INCOMPLETE,
                    execution_source=ExecutionSource.LIVE,
                    reason_code="timeout",
                    reasons=["Lean verification timed out"],
                    attempts=1,
                    evidence_ids=[eid],
                )
            ],
            evidence=[
                Evidence(
                    id=eid,
                    check_id=cid,
                    target_ids=[tid],
                    kind=EvidenceKind.KERNEL,
                    claim=Claim(kind=ClaimKind.NEGATION, statement="Verification timed out", subject_ids=[tid]),
                    context_digest=ctx,
                    verification=VerificationStatus.UNKNOWN,
                    detail=ProofDetail(obligation="negation", failure_code="timeout"),
                )
            ],
        )
        return batch, False, "Verification timed out", None

    with patch("lean_faith.llm_auditor.verify_witness_with_receipt", side_effect=_fake_timeout_verify):
        r_to_v2, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg_cold), policy)
    assert model.call_count == 0
    assert not any(f.rule_id == "LSG301" for f in r_to_v2.findings)
    assert any(f.rule_id == "LSG302" for f in r_to_v2.findings)
    to_verify = [c for c in r_to_v2.checks if c.check_kind.startswith("verify")]
    assert to_verify and to_verify[0].reason_code == "timeout"

    # 5. Changed snapshot invalidates cache and calls model again
    lean_file.write_text(JOINT_AB + "-- snapshot bump\n", encoding="utf-8")
    model.side_effect = _model_responses()
    audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg_cold), policy)
    assert model.call_count == 2


def test_r02_digest_only_no_persist_and_partial_hit_none_usage(tmp_path: Path, source: Path, model) -> None:
    # digest_only default does not write replayable entries
    d_cache = tmp_path / "digest_cache"
    mc_d = ModelCache(d_cache)  # default DIGEST_ONLY
    decl = DeclIR(declName="target", kind="theorem", prettyType="∀ n : Nat, n < n + 1")
    model.side_effect = [
        ({"blind_translation": "succ"}, 10, 5),
        ({"verdict": "ALIGNED", "summary": "ok"}, 20, 5),
    ]
    run_llm_audit(decl, source, "succ", [], numeric_check=False, cache=mc_d, retention=RetentionPolicy.DIGEST_ONLY)
    assert not list(d_cache.rglob("*.json"))

    # Partial hit with unknown historical_input=None and known historical_output=7 keeps None (never 0!)
    p_cache = tmp_path / "partial_cache"
    mc_p = ModelCache(p_cache, retention=RetentionPolicy.REPLAY_ALLOWED)
    t_user = _build_blind_user_prompt(decl, [], True)
    from lean_faith.audit_result import ModelResult, ModelSource

    t_req = prepare_request(
        stage=ModelStage.TRANSLATE,
        system_prompt=_BLIND_SYSTEM_PROMPT,
        user_prompt=t_user,
        decl=decl,
        spec_text=None,
        prior_findings=[],
        provider="openai",
        model="gpt-5.4-mini",
        numeric_check=False,
    )
    t_res = ModelResult(
        request_digest=t_req.request_digest,
        stage=ModelStage.TRANSLATE,
        source=ModelSource.LIVE,
        usage=Usage(new_input=None, new_output=7),
        validated_payload=Translation(text="cached translate"),
    )
    assert mc_p.put(t_req, t_res, retention=RetentionPolicy.REPLAY_ALLOWED) is not None

    model.reset_mock()
    model.side_effect = [({"verdict": "ALIGNED", "summary": "ok"}, 42, 9)]
    v_part, _ = run_llm_audit(
        decl, source, "succ", [], numeric_check=False, cache=mc_p, retention=RetentionPolicy.REPLAY_ALLOWED
    )
    assert v_part.cached is False
    assert v_part.prompt_tokens == 42 and v_part.completion_tokens == 9
    assert v_part.historical_prompt_tokens is None
    assert v_part.historical_completion_tokens == 7


def test_r02_ambiguous_joint_member_refuses_certification(tmp_path: Path, model) -> None:
    lean_file = tmp_path / "Amb.lean"
    lean_file.write_text(JOINT_AB, encoding="utf-8")
    from lean_faith.audit_result import make_declaration_ref

    snap = "sha256:" + "0" * 64
    t_a = make_declaration_ref(project="p", path="Amb.lean", snapshot=snap, full_name="partA")
    t_b = make_declaration_ref(project="p", path="Amb.lean", snapshot=snap, full_name="partB")
    d_a = DeclIR(declName="partA", kind="theorem", prettyType="∀ n : Nat, n < n + 1")
    d_b = DeclIR(declName="partB", kind="theorem", prettyType="∀ a b : Nat, a - b + b = a")
    joint = DeclIR(declName="partA; partB", kind="theorem", prettyType="combined")
    binding = TargetBindingContext.from_targets(snap, [t_a, t_b])

    model.side_effect = [
        ({"blind_translation": "both"}, 1, 1),
        (
            {
                "verdict": "MISFORMALIZED",
                "summary": "Both partA and partB have issues",
                "diverging_witness": {"object_description": "check partA and partB at 0"},
            },
            1,
            1,
        ),
    ]
    v, findings, batches = run_llm_audit_with_evidence(
        joint,
        lean_file,
        "spec",
        [],
        verify_witness=True,
        numeric_check=False,
        binding=binding,
        member_targets=[t_a, t_b],
        member_decls_by_name={"partA": d_a, "partB": d_b},
    )
    assert v.candidate_member is None
    assert not any(f.rule_id == "LSG301" for f in findings)
    assert any(f.rule_id == "LSG302" for f in findings)
    assert batches == []


# ---------------------------------------------------------------------------
# Step 3: R01 strict diff classification & LSG207 evidence rules
# ---------------------------------------------------------------------------


def test_parse_axiom_lists_and_strict_diff_classifier() -> None:
    sample_out = (
        "'_LeanFaithDiffEquiv._D0._fwd' does not depend on any axioms\n"
        "'_LeanFaithDiffEquiv._D0._bwd' depends on axioms: [propext, Classical.choice]\n"
        "'_LeanFaithDiffEquiv._D0._sep' depends on axioms: [sorryAx]\n"
    )
    ax = _parse_axiom_lists(sample_out)
    assert ax["_LeanFaithDiffEquiv._D0._fwd"] == []
    assert ax["_LeanFaithDiffEquiv._D0._bwd"] == ["propext", "Classical.choice"]
    assert ax["_LeanFaithDiffEquiv._D0._sep"] == ["sorryAx"]

    base = DeclIR(declName="t", kind="theorem", prettyType="∀ n : Nat, n = n")
    head = DeclIR(declName="t", kind="theorem", prettyType="∀ n : Nat, n ≤ n")
    flags = {
        "shared_vals_ok": False,
        "same_prem": False,
        "has_prem_str": True,
        "has_concl_weak": True,
        "has_prem_equiv": False,
        "has_concl_rel": False,
    }
    p = "_LeanFaithDiffEquiv._D0"

    # ref_triv and cand_triv -> INCOMPARABLE + structural_risk (never SEPARATED)
    r_triv = _classify_diff_decl_hits(
        0, base, head, flags,
        {f"{p}._ref_triv": True, f"{p}._cand_triv": True},
        elapsed_ms=5,
        axiom_lists={f"{p}._ref_triv": [], f"{p}._cand_triv": []},
    )
    assert r_triv.relation == "INCOMPARABLE"
    assert r_triv.structural_risk is True
    assert r_triv.separated_proved is False

    # prem_str / concl_weak without _sep -> INCOMPARABLE + structural_risk
    r_ps = _classify_diff_decl_hits(
        0, base, head, flags,
        {f"{p}._prem_str": True},
        elapsed_ms=5,
        axiom_lists={f"{p}._prem_str": []},
    )
    assert r_ps.relation == "INCOMPARABLE"
    assert r_ps.structural_risk is True
    assert r_ps.separated_proved is False

    # One-way bwd without _sep -> INCOMPARABLE, backward_proved=True, separated_proved=False
    r_bwd = _classify_diff_decl_hits(
        0, base, head, flags,
        {f"{p}._bwd": True},
        elapsed_ms=5,
        axiom_lists={f"{p}._bwd": []},
    )
    assert r_bwd.relation == "INCOMPARABLE"
    assert r_bwd.backward_proved is True
    assert r_bwd.forward_proved is False
    assert r_bwd.separated_proved is False

    # Disallowed axiom on _sep -> NOT qualified, not SEPARATED
    r_bad_ax = _classify_diff_decl_hits(
        0, base, head, flags,
        {f"{p}._bwd": True, f"{p}._sep": True},
        elapsed_ms=5,
        axiom_lists={f"{p}._bwd": [], f"{p}._sep": ["Lean.ofReduceBool"]},
    )
    assert r_bad_ax.separated_proved is False
    assert r_bad_ax.separation_qualified is False

    # Evidence conflict: fwd + bwd + sep all qualified -> ERROR + evidence_conflict
    r_conf = _classify_diff_decl_hits(
        0, base, head, flags,
        {f"{p}._fwd": True, f"{p}._bwd": True, f"{p}._sep": True},
        elapsed_ms=5,
        axiom_lists={f"{p}._fwd": [], f"{p}._bwd": [], f"{p}._sep": ["propext"]},
    )
    assert r_conf.relation == "ERROR"
    assert r_conf.evidence_conflict is True
    assert r_conf.separated_proved is False

    # Genuine WEAKER: bwd + sep qualified (no fwd)
    r_weak = _classify_diff_decl_hits(
        0, base, head, flags,
        {f"{p}._bwd": True, f"{p}._sep": True},
        elapsed_ms=5,
        axiom_lists={f"{p}._bwd": ["propext"], f"{p}._sep": []},
    )
    assert r_weak.relation == "WEAKER"
    assert r_weak.separated_proved is True
    assert r_weak.backward_qualified is True
    assert r_weak.separation_qualified is True
    assert r_weak.direction_receipts["backward"] == ["propext"]
    assert r_weak.direction_receipts["separation"] == []


def test_lsg207_conflict_and_incomplete_snapshot_forbid_certification(source: Path) -> None:
    decl = DeclIR(declName="target", kind="theorem", prettyType="∀ n : Nat, n < n + 1")
    fake_probe = ProbeOutput(leanVersion="4.34.1", mode="file", target=str(source), ok=True, declarations=[decl])

    # Evidence conflict -> LSG207 with machine_verified=False
    conflict_eq = EquivalenceResult(
        relation="ERROR",
        forward_proved=True,
        backward_proved=True,
        separated_proved=False,
        evidence_conflict=True,
        structural_risk=True,
        note="conflict",
    )
    with patch("lean_faith.pipeline.check_statement_equivalence", return_value=conflict_eq):
        res_c, _, _ = _audit_extracted_file(
            source,
            fake_probe,
            AuditConfig(run_probes=False, run_llm=False, check_diff_equiv=True),
            ProjectConfig(),
            base_types={"target": "\u2200 n : Nat, n \u2264 n"},
        )
    lsg_c = [f for f in res_c[0].findings if f.rule_id == "LSG207"]
    assert len(lsg_c) == 1
    assert lsg_c[0].sci_category == "S-DiffEvidenceConflict"
    assert lsg_c[0].machine_verified is False

    # Incomplete snapshot on WEAKER -> machine_verified=False
    weaker_eq = EquivalenceResult(
        relation="WEAKER",
        backward_proved=True,
        separated_proved=True,
        backward_qualified=True,
        separation_qualified=True,
        note="weaker",
    )
    from lean_faith.audit_result import make_declaration_ref

    inc_ref = make_declaration_ref(
        project="p",
        path="Test.lean",
        snapshot="sha256:" + "1" * 64,
        full_name="target",
        snapshot_complete=False,
    )
    with patch("lean_faith.pipeline.check_statement_equivalence", return_value=weaker_eq):
        res_inc, _, _ = _audit_extracted_file(
            source,
            fake_probe,
            AuditConfig(run_probes=False, run_llm=False, check_diff_equiv=True),
            ProjectConfig(),
            base_types={"target": "\u2200 n : Nat, n \u2264 n"},
            preallocated_targets={"target": inc_ref},
        )
    lsg_inc = [f for f in res_inc[0].findings if f.rule_id == "LSG207"]
    assert len(lsg_inc) == 1
    assert lsg_inc[0].machine_verified is False

    # Complete snapshot on WEAKER WITHOUT kernel receipts -> still machine_verified=False
    ok_ref = inc_ref.model_copy(update={"snapshot_complete": True})
    with patch("lean_faith.pipeline.check_statement_equivalence", return_value=weaker_eq):
        res_norec, _, _ = _audit_extracted_file(
            source,
            fake_probe,
            AuditConfig(run_probes=False, run_llm=False, check_diff_equiv=True),
            ProjectConfig(),
            base_types={"target": "\u2200 n : Nat, n \u2264 n"},
            preallocated_targets={"target": ok_ref},
        )
    lsg_norec = [f for f in res_norec[0].findings if f.rule_id == "LSG207"]
    assert len(lsg_norec) == 1
    assert lsg_norec[0].machine_verified is False

    # Complete snapshot on WEAKER WITH valid kernel receipts -> machine_verified=True
    _env_d = "sha256:" + "a" * 64
    def _mk_rec(tag: str) -> dict[str, object]:
        return {
            "goal_digest": "sha256:" + tag * 64,
            "term_type_digest": "sha256:" + "c" * 64,
            "environment_digest": _env_d,
            "universes": [],
            "axioms": [],
            "defeq": True,
            "closed": True,
            "acyclic": True,
            "axioms_complete": True,
            "replay_ok": True,
        }
    weaker_eq_rcpt = weaker_eq.model_copy(
        update={
            "environment_digest": _env_d,
            "direction_proof_receipts": {
                "BASE_TO_HEAD": _mk_rec("2"),
                "SEPARATION": _mk_rec("3"),
            },
        }
    )
    with patch("lean_faith.pipeline.check_statement_equivalence", return_value=weaker_eq_rcpt):
        res_ok, _, _ = _audit_extracted_file(
            source,
            fake_probe,
            AuditConfig(run_probes=False, run_llm=False, check_diff_equiv=True),
            ProjectConfig(),
            base_types={"target": "\u2200 n : Nat, n \u2264 n"},
            preallocated_targets={"target": ok_ref},
        )
    lsg_ok = [f for f in res_ok[0].findings if f.rule_id == "LSG207"]
    assert len(lsg_ok) == 1
    assert lsg_ok[0].machine_verified is True


def _init_temp_git(repo: Path) -> None:
    import subprocess
    subprocess.run(["git", "init", "-b", "main"], cwd=repo, check=True, capture_output=True)
    subprocess.run(["git", "config", "user.email", "t@example.com"], cwd=repo, check=True, capture_output=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=repo, check=True, capture_output=True)


def _git_cmd(repo: Path, *args: str) -> None:
    import subprocess
    subprocess.run(["git", *args], cwd=repo, check=True, capture_output=True)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_r01_structural_risk_diff_v2_blocks_critical_without_probes(tmp_path: Path) -> None:
    """m+n=n+m -> m+0=m with run_probes=False keeps CRITICAL LSG207 and v2 diff.equiv pair."""
    from lean_faith.audit_result import ClaimKind, TargetKind
    from lean_faith.pipeline import AuditRequest, audit_v2_with_v1

    _init_temp_git(tmp_path)
    f = tmp_path / "Comm.lean"
    f.write_text(
        "theorem add_comm_claim (m n : Nat) : m + n = n + m := by omega\n",
        encoding="utf-8",
    )
    _git_cmd(tmp_path, "add", "Comm.lean")
    _git_cmd(tmp_path, "commit", "-m", "base")

    f.write_text(
        "theorem add_comm_claim (m n : Nat) : m + 0 = m := by omega\n",
        encoding="utf-8",
    )
    _git_cmd(tmp_path, "add", "Comm.lean")
    _git_cmd(tmp_path, "commit", "-m", "replace")

    req = AuditRequest(
        mode="diff",
        target=tmp_path,
        repo_dir=tmp_path,
        git_base="HEAD~1",
        config=AuditConfig(run_probes=False, run_llm=False, check_diff_equiv=True),
    )
    v2, v1 = audit_v2_with_v1(req)
    assert v1.results[0].diff_equivalence is not None
    assert v1.results[0].diff_equivalence.relation == "INCOMPARABLE"
    assert v1.results[0].diff_equivalence.structural_risk is True
    assert v1.results[0].diff_equivalence.separated_proved is False
    lsg_v1 = [x for x in v1.results[0].findings if x.rule_id == "LSG207"]
    assert len(lsg_v1) == 1
    assert lsg_v1[0].severity == Severity.CRITICAL
    assert lsg_v1[0].machine_verified is False

    pair_targets = [t for t in v2.targets if t.kind == TargetKind.DIFF_PAIR]
    assert pair_targets
    diff_checks = [c for c in v2.checks if c.check_kind == "diff.equiv"]
    assert diff_checks
    lsg_v2 = [x for x in v2.findings if x.rule_id == "LSG207"]
    assert len(lsg_v2) == 1
    assert lsg_v2[0].severity == Severity.CRITICAL
    assert lsg_v2[0].claim_kind == ClaimKind.RISK
    assert lsg_v2[0].target_ids == [pair_targets[0].target_id]
    assert v2.decision.exit_code == 1


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.parametrize("retention", [RetentionPolicy.REPLAY_ALLOWED, RetentionPolicy.DIGEST_ONLY])
@pytest.mark.slow
def test_r01_real_weaker_diff_emits_verified_relation_receipts_and_respects_retention(
    tmp_path: Path, retention: RetentionPolicy
) -> None:
    """Real False->True diff emits WEAKER with real Lean 4 kernel receipts and honours retention."""
    from lean_faith.audit_result import (
        ClaimDirection,
        ClaimKind,
        EvidenceKind,
        TargetKind,
        VerificationStatus,
    )
    from lean_faith.pipeline import AuditRequest, audit_v2_with_v1

    repo = tmp_path / f"repo_{retention.value}"
    repo.mkdir()
    cache_dir = tmp_path / f"cache_{retention.value}"
    _init_temp_git(repo)
    f = repo / "Weaker.lean"
    f.write_text("theorem weaker : False := by sorry\n", encoding="utf-8")
    _git_cmd(repo, "add", "Weaker.lean")
    _git_cmd(repo, "commit", "-m", "base")

    f.write_text("theorem weaker : True := trivial\n", encoding="utf-8")
    _git_cmd(repo, "add", "Weaker.lean")
    _git_cmd(repo, "commit", "-m", "weaken")

    req = AuditRequest(
        mode="diff",
        target=repo,
        repo_dir=repo,
        git_base="HEAD~1",
        config=AuditConfig(
            run_probes=False,
            run_llm=False,
            check_diff_equiv=True,
            retention=retention,
            cache_dir=cache_dir,
        ),
    )
    v2, v1 = audit_v2_with_v1(req)
    eq = v1.results[0].diff_equivalence
    assert eq is not None
    assert eq.relation == "WEAKER", eq
    assert eq.backward_qualified is True and eq.separation_qualified is True
    assert "BASE_TO_HEAD" in eq.direction_proof_receipts
    assert "SEPARATION" in eq.direction_proof_receipts

    lsg_v1 = [x for x in v1.results[0].findings if x.rule_id == "LSG207"]
    assert len(lsg_v1) == 1
    assert lsg_v1[0].severity == Severity.CRITICAL
    assert lsg_v1[0].machine_verified is True

    pair_targets = [t for t in v2.targets if t.kind == TargetKind.DIFF_PAIR]
    assert len(pair_targets) == 1
    rel_evs = [e for e in v2.evidence if e.kind == EvidenceKind.RELATION]
    by_dir = {(e.claim.kind, e.claim.direction): e for e in rel_evs}
    assert (ClaimKind.IMPLICATION, ClaimDirection.BASE_TO_HEAD) in by_dir
    assert (ClaimKind.SEPARATION, ClaimDirection.NONE) in by_dir
    bwd_ev = by_dir[(ClaimKind.IMPLICATION, ClaimDirection.BASE_TO_HEAD)]
    sep_ev = by_dir[(ClaimKind.SEPARATION, ClaimDirection.NONE)]
    assert bwd_ev.proof is not None and sep_ev.proof is not None
    assert bwd_ev.proof.environment_digest == sep_ev.proof.environment_digest
    assert bwd_ev.verification == VerificationStatus.VERIFIED
    assert sep_ev.verification == VerificationStatus.VERIFIED

    art_dir = cache_dir / "proof_artifacts"
    if retention == RetentionPolicy.REPLAY_ALLOWED:
        assert bwd_ev.artifact_ref is not None and bwd_ev.artifact_digest is not None
        assert sep_ev.artifact_ref is not None and sep_ev.artifact_digest is not None
        assert art_dir.is_dir() and any(art_dir.iterdir())
        lsg_v2 = [x for x in v2.findings if x.rule_id == "LSG207"]
        assert lsg_v2 and lsg_v2[0].claim_kind == ClaimKind.SEPARATION
    else:
        assert bwd_ev.artifact_ref is None and bwd_ev.artifact_digest is None
        assert sep_ev.artifact_ref is None and sep_ev.artifact_digest is None
        assert not art_dir.exists() or not any(art_dir.iterdir())


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_r01_real_stronger_diff_emits_verified_relation_receipts(tmp_path: Path) -> None:
    """Real True->False diff emits STRONGER with HEAD_TO_BASE + SEPARATION kernel receipts."""
    from lean_faith.audit_result import ClaimDirection, ClaimKind, EvidenceKind, VerificationStatus
    from lean_faith.pipeline import AuditRequest, audit_v2_with_v1

    repo = tmp_path / "repo_stronger"
    repo.mkdir()
    cache_dir = tmp_path / "cache_stronger"
    _init_temp_git(repo)
    f = repo / "Stronger.lean"
    f.write_text("theorem stronger : True := trivial\n", encoding="utf-8")
    _git_cmd(repo, "add", "Stronger.lean")
    _git_cmd(repo, "commit", "-m", "base")

    f.write_text("theorem stronger : False := by sorry\n", encoding="utf-8")
    _git_cmd(repo, "add", "Stronger.lean")
    _git_cmd(repo, "commit", "-m", "strengthen")

    req = AuditRequest(
        mode="diff",
        target=repo,
        repo_dir=repo,
        git_base="HEAD~1",
        config=AuditConfig(
            run_probes=False,
            run_llm=False,
            check_diff_equiv=True,
            retention=RetentionPolicy.REPLAY_ALLOWED,
            cache_dir=cache_dir,
        ),
    )
    v2, v1 = audit_v2_with_v1(req)
    eq = v1.results[0].diff_equivalence
    assert eq is not None
    assert eq.relation == "STRONGER", eq
    lsg_v1 = [x for x in v1.results[0].findings if x.rule_id == "LSG207"]
    assert len(lsg_v1) == 1
    assert lsg_v1[0].severity == Severity.HIGH
    assert lsg_v1[0].machine_verified is True

    rel_evs = [e for e in v2.evidence if e.kind == EvidenceKind.RELATION]
    by_dir = {(e.claim.kind, e.claim.direction): e for e in rel_evs}
    assert (ClaimKind.IMPLICATION, ClaimDirection.HEAD_TO_BASE) in by_dir
    assert (ClaimKind.SEPARATION, ClaimDirection.NONE) in by_dir
    assert by_dir[(ClaimKind.IMPLICATION, ClaimDirection.HEAD_TO_BASE)].verification == VerificationStatus.VERIFIED
    assert by_dir[(ClaimKind.SEPARATION, ClaimDirection.NONE)].verification == VerificationStatus.VERIFIED


def test_r02_joint_cache_persists_member_and_refuses_unbound_or_stale_type_digest(tmp_path: Path) -> None:
    """R02: joint target persists B's member key/type digest, links candidate_ids, and rejects tampered hits."""
    import hashlib
    import json

    from lean_faith.audit_result import ModelVerdict, canonical_digest, make_declaration_ref
    from lean_faith.cache import (
        ModelCache,
        ModelCacheEntry,
        TargetBindingContext,
        compute_response_digest,
    )
    from lean_faith.llm_auditor import run_llm_audit_with_evidence
    from lean_faith.pipeline import _llm_result_to_check_batch

    src = tmp_path / "Joint.lean"
    src.write_text(
        "theorem partA : True := trivial\ntheorem partB : \u2200 n : Nat, n = 0 := by sorry\n",
        encoding="utf-8",
    )
    src_bytes = src.read_bytes()
    snap = "sha256:" + hashlib.sha256(src_bytes).hexdigest()

    decl_a = DeclIR(declName="partA", kind="theorem", prettyType="True")
    decl_b = DeclIR(declName="partB", kind="theorem", prettyType="\u2200 n : Nat, n = 0")
    decl_j = DeclIR(declName="partA+partB", kind="theorem", prettyType="True \u2227 \u2200 n : Nat, n = 0")
    mt_a = make_declaration_ref(project="p", path="Joint.lean", snapshot=snap, full_name="partA")
    mt_b = make_declaration_ref(project="p", path="Joint.lean", snapshot=snap, full_name="partB")
    td_a = canonical_digest({"decl": "partA", "type": decl_a.prettyType}, namespace="decl_type")
    td_b = canonical_digest({"decl": "partB", "type": decl_b.prettyType}, namespace="decl_type")
    binding = TargetBindingContext(
        snapshot=snap,
        members_by_stable_key={mt_a.stable_key: (mt_a.target_id, snap), mt_b.stable_key: (mt_b.target_id, snap)},
        member_type_digests={mt_a.stable_key: td_a, mt_b.stable_key: td_b},
    )

    cache_dir = tmp_path / "mcache"
    calls = {"n": 0}
    seen_cands: list[object] = []

    def _fake_json(*_a, **_kw):
        calls["n"] += 1
        if calls["n"] % 2 == 1:
            return {"blind_translation": "partB claims all n=0", "formal_clauses": []}, 10, 5
        return {
            "verdict": "MISFORMALIZED",
            "sci_category": "S-SemanticDivergence",
            "summary": "Counterexample on partB at n=1",
            "diverging_witness": {
                "object_description": "partB with n = 1",
                "lean_truth_value": "false",
                "informal_truth_value": "true",
                "optional_lean_example": "example : \u00ac (\u2200 n : Nat, n = 0) := by intro h; exact absurd (h 1) (by decide)",
            },
        }, 20, 10

    def _fake_vwr(**kwargs):
        seen_cands.append(kwargs.get("candidate"))
        return None, False, "stubbed", None

    ev_id = "ev_chk_llm_joint_verdict"

    class _DummyClient:
        provider = "openai"

    # 1. Cold run writes ModelCache with partB's member_stable_key and expected_type_digest
    c1 = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(_DummyClient(), "fake-model")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake_json),
        patch("lean_faith.llm_auditor.verify_witness_with_receipt", side_effect=_fake_vwr),
    ):
        v1, _, _ = run_llm_audit_with_evidence(
            decl=decl_j, file_path=src, spec_text="spec", prior_findings=[],
            model="fake-model", verify_witness=True, numeric_check=False,
            cache=c1, retention=RetentionPolicy.REPLAY_ALLOWED, binding=binding,
            member_targets=[mt_a, mt_b], member_decls_by_name={"partA": decl_a, "partB": decl_b},
            source_bytes=src_bytes, verify_source_evidence_id=ev_id,
        )
    assert calls["n"] == 2
    assert v1.candidate_member == "partB"
    assert len(v1.candidate_ids) == 1
    assert seen_cands[-1] is not None
    assert seen_cands[-1].candidate_id == v1.candidate_ids[0]
    assert seen_cands[-1].source_evidence_id == ev_id
    assert seen_cands[-1].member_id == mt_b.target_id

    # Verify v2 ModelDetail propagates candidate_ids
    v2_batch = _llm_result_to_check_batch(
        check_id="chk_llm_joint",
        target_id="joint",
        verdict=v1,
        findings=[],
        context_digest="sha256:" + "0" * 64,
        required=True,
        cached=False,
    )
    model_evs = [e for e in v2_batch.evidence if e.id == ev_id]
    assert len(model_evs) == 1
    assert model_evs[0].detail.verdict == ModelVerdict.MISFORMALIZED
    assert model_evs[0].detail.candidate_ids == v1.candidate_ids

    # Verify disk entry actually stored partB's stable_key and type_digest
    entries = list(c1.entries_dir.glob("*.json"))
    assert len(entries) == 2
    judge_entry_file = None
    for ef in entries:
        obj = json.loads(ef.read_text(encoding="utf-8"))
        if obj.get("stage") == "judge":
            judge_entry_file = ef
            c0 = obj["candidates"][0]
            assert c0["member_stable_key"] == mt_b.stable_key
            assert c0["expected_type_digest"] == td_b
            assert c0["snapshot"] == snap
    assert judge_entry_file is not None
    orig_judge_json = judge_entry_file.read_text(encoding="utf-8")

    # 2. Hot run with fresh ModelCache instance and permuted member order: 0 new model calls!
    calls_before = calls["n"]
    c2 = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(_DummyClient(), "fake-model")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake_json),
        patch("lean_faith.llm_auditor.verify_witness_with_receipt", side_effect=_fake_vwr),
    ):
        v2, _, _ = run_llm_audit_with_evidence(
            decl=decl_j, file_path=src, spec_text="spec", prior_findings=[],
            model="fake-model", verify_witness=True, numeric_check=False,
            cache=c2, retention=RetentionPolicy.REPLAY_ALLOWED, binding=binding,
            member_targets=[mt_b, mt_a], member_decls_by_name={"partB": decl_b, "partA": decl_a},
            source_bytes=src_bytes, verify_source_evidence_id=ev_id,
        )
    assert calls["n"] == calls_before
    assert v2.cached is True
    assert v2.candidate_member == "partB"
    assert len(v2.candidate_ids) == 1
    assert seen_cands[-1].candidate_id == v2.candidate_ids[0]
    assert seen_cands[-1].source_evidence_id == ev_id
    assert seen_cands[-1].member_id == mt_b.target_id

    # 3. DIGEST_ONLY must bypass cache read/write completely
    do_dir = tmp_path / "mcache_digest_only"
    c_do = ModelCache(do_dir, retention=RetentionPolicy.DIGEST_ONLY)
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(_DummyClient(), "fake-model")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake_json),
        patch("lean_faith.llm_auditor.verify_witness_with_receipt", side_effect=_fake_vwr),
    ):
        v_do, _, _ = run_llm_audit_with_evidence(
            decl=decl_j, file_path=src, spec_text="spec", prior_findings=[],
            model="fake-model", verify_witness=True, numeric_check=False,
            cache=c_do, retention=RetentionPolicy.DIGEST_ONLY, binding=binding,
            member_targets=[mt_a, mt_b], member_decls_by_name={"partA": decl_a, "partB": decl_b},
            source_bytes=src_bytes, verify_source_evidence_id=ev_id,
        )
    assert v_do.cached is False
    assert not c_do.entries_dir.exists() or not any(c_do.entries_dir.iterdir())

    # 4. Tamper disk entry to simulate legacy unbound joint candidate (member_stable_key=None) -> MUST refuse!
    j_obj = json.loads(orig_judge_json)
    j_obj["candidates"][0]["member_stable_key"] = None
    m_ent = ModelCacheEntry.model_validate(j_obj)
    j_obj["response_digest"] = compute_response_digest(
        stage=m_ent.stage,
        validated_payload=m_ent.validated_payload,
        candidates=m_ent.candidates,
        raw_findings=m_ent.raw_findings,
        extra_fields=m_ent.extra_fields,
    )
    judge_entry_file.write_text(json.dumps(j_obj), encoding="utf-8")

    calls_before_tamper = calls["n"]
    vwr_count = len(seen_cands)
    c3 = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(_DummyClient(), "fake-model")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake_json),
        patch("lean_faith.llm_auditor.verify_witness_with_receipt", side_effect=_fake_vwr),
    ):
        v3, _, _ = run_llm_audit_with_evidence(
            decl=decl_j, file_path=src, spec_text="spec", prior_findings=[],
            model="fake-model", verify_witness=True, numeric_check=False,
            cache=c3, retention=RetentionPolicy.REPLAY_ALLOWED, binding=binding,
            member_targets=[mt_a, mt_b], member_decls_by_name={"partA": decl_a, "partB": decl_b},
            source_bytes=src_bytes, verify_source_evidence_id=ev_id,
        )
    assert calls["n"] == calls_before_tamper  # still cache hit (no live call)
    assert len(seen_cands) == vwr_count  # verify_witness_with_receipt NOT called!
    assert v3.diverging_witness is not None and v3.diverging_witness.kernel_verified is False
    assert "unbound_cached_joint_candidate" in (v3.diverging_witness.kernel_check_note or "")

    # 5. Tamper disk entry to drop expected_type_digest to None -> MUST refuse certification!
    j_obj2 = json.loads(orig_judge_json)
    j_obj2["candidates"][0]["expected_type_digest"] = None
    m_ent2 = ModelCacheEntry.model_validate(j_obj2)
    j_obj2["response_digest"] = compute_response_digest(
        stage=m_ent2.stage,
        validated_payload=m_ent2.validated_payload,
        candidates=m_ent2.candidates,
        raw_findings=m_ent2.raw_findings,
        extra_fields=m_ent2.extra_fields,
    )
    judge_entry_file.write_text(json.dumps(j_obj2), encoding="utf-8")

    c4 = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(_DummyClient(), "fake-model")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake_json),
        patch("lean_faith.llm_auditor.verify_witness_with_receipt", side_effect=_fake_vwr),
    ):
        v4, _, _ = run_llm_audit_with_evidence(
            decl=decl_j, file_path=src, spec_text="spec", prior_findings=[],
            model="fake-model", verify_witness=True, numeric_check=False,
            cache=c4, retention=RetentionPolicy.REPLAY_ALLOWED, binding=binding,
            member_targets=[mt_a, mt_b], member_decls_by_name={"partA": decl_a, "partB": decl_b},
            source_bytes=src_bytes, verify_source_evidence_id=ev_id,
        )
    assert calls["n"] == calls_before_tamper
    assert len(seen_cands) == vwr_count
    assert v4.diverging_witness is not None and v4.diverging_witness.kernel_verified is False
    assert "type_digest_missing_or_mismatch" in (v4.diverging_witness.kernel_check_note or "")

    # 6. Stale/mismatched expected_type_digest -> cache rejects hit (never certifies stale entry)
    judge_entry_file.write_text(orig_judge_json, encoding="utf-8")
    stale_binding = TargetBindingContext(
        snapshot=snap,
        members_by_stable_key={mt_a.stable_key: (mt_a.target_id, snap), mt_b.stable_key: (mt_b.target_id, snap)},
        member_type_digests={mt_a.stable_key: td_a, mt_b.stable_key: "sha256:" + "f" * 64},
    )
    c5 = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(_DummyClient(), "fake-model")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake_json),
        patch("lean_faith.llm_auditor.verify_witness_with_receipt", side_effect=_fake_vwr),
    ):
        v5, _, _ = run_llm_audit_with_evidence(
            decl=decl_j, file_path=src, spec_text="spec", prior_findings=[],
            model="fake-model", verify_witness=True, numeric_check=False,
            cache=c5, retention=RetentionPolicy.REPLAY_ALLOWED, binding=stale_binding,
            member_targets=[mt_a, mt_b], member_decls_by_name={"partA": decl_a, "partB": decl_b},
            source_bytes=src_bytes, verify_source_evidence_id=ev_id,
        )
    assert any(ev.outcome == "rejected" and ev.reason == "type_digest_mismatch" for ev in c5.events)
    assert v5.cached is False


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_numeric_check_single_and_joint_target_and_usage_cold_hot(tmp_path: Path) -> None:
    """Numeric check binds to real single/joint target and never double-counts v2 requests/tokens."""
    from lean_faith.audit_result import TargetKind

    src = tmp_path / "Test.lean"
    src.write_text(
        "def Real.exp (x : Nat) := x\n"
        "def f1 (x : Nat) := Real.exp x\n"
        "def f2 (x : Nat) := f1 x\n"
        "theorem claim (x : Nat) : f2 x = f1 x \u2227 f1 x = Real.exp x := by constructor <;> rfl\n"
        "theorem other : True := trivial\n",
        encoding="utf-8",
    )

    def _run_case(*, roots: list[str] | None, decl_name: str | None, use_cache: bool, cache_dir: Path, responses):
        seq = list(responses)
        calls = {"n": 0}

        def _fake(_c, **_kw):
            idx = calls["n"]
            calls["n"] += 1
            return seq[idx]

        cfg = AuditConfig(
            run_probes=False,
            run_llm=True,
            numeric_check=True,
            use_cache=use_cache,
            cache_dir=cache_dir,
            retention=RetentionPolicy.REPLAY_ALLOWED if use_cache else RetentionPolicy.DIGEST_ONLY,
            inline_spec="identity",
            model="fake-model",
            roots=roots or [],
            decl_name=decl_name,
        )
        req = AuditRequest(target=src, config=cfg)
        policy = Policy(fail_on=Severity.HIGH, on_incomplete=OnIncompletePolicy.FAIL, strict=False, allow_empty=False, version="1")
        with (
            patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(object(), "fake-model")),
            patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake),
        ):
            v2, v1 = audit_v2_with_v1(req, policy)
        return v1, v2, v2.decision.exit_code, calls["n"]

    cold_resps = [
        ({"blind_translation": "identity"}, 10, 5),
        ({"verdict": "ALIGNED", "summary": "ok"}, 20, 6),
        ({"evaluable": False, "reason": "symbolic_only"}, 30, 7),
    ]
    hot_resps = [
        ({"evaluable": False, "reason": "symbolic_only"}, 30, 7),
    ]

    # 1. Joint roots cold (use_cache=False)
    v1_j, v2_j, ec_j, n_j = _run_case(
        roots=["claim", "other"], decl_name=None, use_cache=False,
        cache_dir=tmp_path / "cj_off", responses=cold_resps,
    )
    assert ec_j != 2, f"unexpected exit 2: {v2_j.errors}"
    assert n_j == 3
    assert not any(d.code == "contract:dangling_target" for d in v2_j.errors)
    joint_targets = [t for t in v2_j.targets if t.kind == TargetKind.JOINT]
    assert len(joint_targets) == 1
    j_tid = joint_targets[0].target_id
    j_num_chk = next(c for c in v2_j.checks if c.check_kind == "numeric.falsify")
    j_llm_chk = next(c for c in v2_j.checks if c.check_kind == "llm.audit")
    j_num_ev = next(e for e in v2_j.evidence if e.kind == EvidenceKind.NUMERIC)
    assert j_num_chk.target_ids == [j_tid]
    assert j_num_ev.target_ids == [j_tid]
    assert "decl:claim" not in j_num_chk.target_ids[0]
    assert j_num_chk.status == CheckStatus.NOT_APPLICABLE
    assert j_num_chk.reason_code == "symbolic_only"
    assert j_num_ev.claim.kind == ClaimKind.NUMERIC_CANDIDATE
    assert j_num_ev.verification == VerificationStatus.UNVERIFIED
    # v1 keeps total
    assert v1_j.results[0].llm_verdict.model_calls == 3
    assert v1_j.results[0].llm_verdict.prompt_tokens == 60
    assert v1_j.results[0].llm_verdict.completion_tokens == 18
    # v2 sums without double-counting
    assert j_llm_chk.attempts == 2
    assert j_llm_chk.usage is not None
    assert (j_llm_chk.usage.new_input, j_llm_chk.usage.new_output) == (30, 11)
    assert j_num_chk.attempts == 1
    assert j_num_chk.usage is not None
    assert (j_num_chk.usage.new_input, j_num_chk.usage.new_output) == (30, 7)
    assert j_llm_chk.attempts + j_num_chk.attempts == 3
    assert j_llm_chk.usage.new_input + j_num_chk.usage.new_input == 60
    assert j_llm_chk.usage.new_output + j_num_chk.usage.new_output == 18

    # 2. Single decl cold + hot (use_cache=True)
    single_cache = tmp_path / "cs"
    v1_sc, v2_sc, ec_sc, n_sc = _run_case(
        roots=None, decl_name="claim", use_cache=True,
        cache_dir=single_cache, responses=cold_resps,
    )
    assert ec_sc != 2
    assert n_sc == 3
    assert not any(d.code == "contract:dangling_target" for d in v2_sc.errors)
    s_tid = next(t.target_id for t in v2_sc.targets if t.full_name == "claim")
    s_num_c = next(c for c in v2_sc.checks if c.check_kind == "numeric.falsify")
    s_llm_c = next(c for c in v2_sc.checks if c.check_kind == "llm.audit")
    assert s_num_c.target_ids == [s_tid]
    assert v1_sc.results[0].llm_verdict.model_calls == 3
    assert v1_sc.results[0].llm_verdict.prompt_tokens == 60
    assert v1_sc.results[0].llm_verdict.completion_tokens == 18
    assert s_llm_c.attempts + s_num_c.attempts == 3
    assert s_llm_c.usage.new_input + s_num_c.usage.new_input == 60
    assert s_llm_c.usage.new_output + s_num_c.usage.new_output == 18

    v1_sh, v2_sh, ec_sh, n_sh = _run_case(
        roots=None, decl_name="claim", use_cache=True,
        cache_dir=single_cache, responses=hot_resps,
    )
    assert ec_sh != 2
    assert n_sh == 1
    s_num_h = next(c for c in v2_sh.checks if c.check_kind == "numeric.falsify")
    s_llm_h = next(c for c in v2_sh.checks if c.check_kind == "llm.audit")
    assert s_llm_h.execution_source == ExecutionSource.CACHE
    assert s_llm_h.attempts == 0
    assert (s_llm_h.usage.new_input, s_llm_h.usage.new_output) == (0, 0)
    assert (s_llm_h.usage.historical_input, s_llm_h.usage.historical_output) == (30, 11)
    assert s_num_h.execution_source == ExecutionSource.LIVE
    assert s_num_h.attempts == 1
    assert (s_num_h.usage.new_input, s_num_h.usage.new_output) == (30, 7)
    assert s_llm_h.attempts + s_num_h.attempts == 1
    assert s_llm_h.usage.new_input + s_num_h.usage.new_input == 30
    assert s_llm_h.usage.new_output + s_num_h.usage.new_output == 7
    assert v1_sh.results[0].llm_verdict.historical_prompt_tokens == 30
    assert v1_sh.results[0].llm_verdict.historical_completion_tokens == 11

    # 3. Joint roots cold + hot (use_cache=True)
    joint_cache = tmp_path / "cj_on"
    _v1_jc, v2_jc, ec_jc, n_jc = _run_case(
        roots=["claim", "other"], decl_name=None, use_cache=True,
        cache_dir=joint_cache, responses=cold_resps,
    )
    assert ec_jc != 2 and n_jc == 3
    assert not any(d.code == "contract:dangling_target" for d in v2_jc.errors)
    _v1_jh, v2_jh, ec_jh, n_jh = _run_case(
        roots=["claim", "other"], decl_name=None, use_cache=True,
        cache_dir=joint_cache, responses=hot_resps,
    )
    assert ec_jh != 2 and n_jh == 1
    j_num_h = next(c for c in v2_jh.checks if c.check_kind == "numeric.falsify")
    j_llm_h = next(c for c in v2_jh.checks if c.check_kind == "llm.audit")
    assert j_llm_h.execution_source == ExecutionSource.CACHE
    assert j_llm_h.attempts == 0
    assert (j_llm_h.usage.historical_input, j_llm_h.usage.historical_output) == (30, 11)
    assert j_num_h.execution_source == ExecutionSource.LIVE
    assert j_num_h.attempts == 1
    assert (j_num_h.usage.new_input, j_num_h.usage.new_output) == (30, 7)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_joint_ab_tie_abstains_without_arbitration_both_orders(tmp_path: Path) -> None:
    """Valid-vote tie on JOINT_AB must abstain with no_majority + LSG304, never escalated."""
    from lean_faith.audit_result import AlignmentStatus, TargetKind

    src = tmp_path / "Joint.lean"
    src.write_text(JOINT_AB, encoding="utf-8")

    def _run_votes(votes: list[str], extra_arbiter: bool = False):
        judge_queue = []
        for idx, v in enumerate(votes):
            payload = {"verdict": v, "summary": f"vote {idx}: {v}"}
            if v == "MISFORMALIZED":
                payload["diverging_witness"] = {"object_description": "a=0, b=1 breaks Nat sub"}
            judge_queue.append((payload, 10 + idx, 3 + idx))
        calls = {"translate": 0, "judge": 0, "arbitrate": 0, "total": 0}

        from lean_faith.llm_auditor import _ARBITER_SYSTEM_PROMPT

        def _fake(_c, **kw):
            calls["total"] += 1
            sys_p = kw.get("system_prompt", "")
            if sys_p == _BLIND_SYSTEM_PROMPT:
                calls["translate"] += 1
                return ({"blind_translation": f"joint parts {calls['translate']}"}, 5, 2)
            if sys_p == _ARBITER_SYSTEM_PROMPT:
                calls["arbitrate"] += 1
                if not extra_arbiter:
                    raise AssertionError("unexpected arbiter call")
                return ({"verdict": "ALIGNED", "summary": "arbiter override"}, 40, 9)
            idx = calls["judge"]
            calls["judge"] += 1
            return judge_queue[idx]

        cfg = AuditConfig(
            run_probes=False,
            run_llm=True,
            numeric_check=False,
            use_cache=False,
            cache_dir=tmp_path / f"mc_{'_'.join(votes)}",
            inline_spec="joint spec",
            model="gpt-5.4-mini",
            escalate_model="gpt-5.4",
            samples=2,
            roots=["partA", "partB"],
        )
        req = AuditRequest(target=src, config=cfg)
        policy = Policy(fail_on=Severity.HIGH, on_incomplete=OnIncompletePolicy.FAIL, strict=False, allow_empty=False, version="1")
        with (
            patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(object(), "gpt-5.4-mini")),
            patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake),
        ):
            v2, v1 = audit_v2_with_v1(req, policy)
        return v1, v2, calls

    for pair in (["ALIGNED", "MISFORMALIZED"], ["MISFORMALIZED", "ALIGNED"]):
        v1, v2, counts = _run_votes(pair, extra_arbiter=True)
        assert counts["arbitrate"] == 0, f"arbiter must not fire on tie {pair}: {counts}"
        assert counts["total"] == 4, f"expected 2 translate + 2 judge calls: {counts}"
        lv = v1.results[0].llm_verdict
        assert lv.verdict == "UNDECIDABLE"
        assert lv.abstain_reason == "no_majority"
        assert lv.model_calls == 4
        assert lv.prompt_tokens == (5 + 5) + 10 + 11
        assert lv.completion_tokens == (2 + 2) + 3 + 4
        assert any(f.rule_id == "LSG304" for f in v1.results[0].findings)
        j_tid = next(t.target_id for t in v2.targets if t.kind == TargetKind.JOINT)
        j_tr = next(tr for tr in v2.results if tr.target_id == j_tid)
        assert j_tr.alignment == AlignmentStatus.ABSTAINED
        assert any(f.rule_id == "LSG304" for f in v2.findings)

    # Control: strict majority MUST still escalate to gpt-5.4 (5th call = arbiter)
    v1_ok, _v2_ok, counts_ok = _run_votes(["ALIGNED", "ALIGNED"], extra_arbiter=True)
    assert counts_ok["arbitrate"] == 1
    assert counts_ok["total"] == 5
    assert v1_ok.results[0].llm_verdict.verdict == "ALIGNED"
    assert v1_ok.results[0].llm_verdict.abstain_reason is None


def test_shared_retry_budget_with_fake_sdk_responses_and_chat_fallback(tmp_path: Path) -> None:
    """Shared retry budget bounds total real SDK calls (responses/chat) across fallback & validation."""
    from types import SimpleNamespace

    from lean_faith.llm_auditor import _invoke_stage_with_retry

    class _FakeSDK:
        def __init__(self, resp_outcomes, chat_outcomes):
            self.calls: list[str] = []
            self._resp = list(resp_outcomes)
            self._chat = list(chat_outcomes)
            self.responses = SimpleNamespace(create=self._do_resp)
            self.chat = SimpleNamespace(completions=SimpleNamespace(create=self._do_chat))

        def _consume(self, name: str, queue: list, is_responses: bool):
            self.calls.append(name)
            item = queue.pop(0)
            if isinstance(item, Exception):
                raise item
            raw_text, in_tok, out_tok = item
            if is_responses:
                return SimpleNamespace(
                    output_text=raw_text,
                    usage=SimpleNamespace(input_tokens=in_tok, output_tokens=out_tok),
                )
            return SimpleNamespace(
                choices=[SimpleNamespace(message=SimpleNamespace(content=raw_text))],
                usage=SimpleNamespace(prompt_tokens=in_tok, completion_tokens=out_tok),
            )

        def _do_resp(self, **_kw):
            return self._consume("responses", self._resp, True)

        def _do_chat(self, **_kw):
            return self._consume("chat", self._chat, False)

    # 1. Both APIs raise RuntimeError -> exactly 2 real calls: ["responses", "chat"], counted as 2
    sdk1 = _FakeSDK([RuntimeError("r1")], [RuntimeError("c1")])
    data, ti, to, n, err = _invoke_stage_with_retry(
        stage=ModelStage.TRANSLATE,
        ensure_client=lambda: (sdk1, "fake"),
        system_prompt="sys",
        user_prompt="usr",
    )
    assert sdk1.calls == ["responses", "chat"]
    assert data is None and n == 2 and ti == 0 and to == 0 and err is not None

    # 2. First fails, second (chat fallback) succeeds -> 2 calls, exact tokens
    sdk2 = _FakeSDK(
        [RuntimeError("r_down")],
        [('{"blind_translation": "ok"}', 10, 5)],
    )
    data2, ti2, to2, n2, err2 = _invoke_stage_with_retry(
        stage=ModelStage.TRANSLATE,
        ensure_client=lambda: (sdk2, "fake"),
        system_prompt="sys",
        user_prompt="usr",
    )
    assert sdk2.calls == ["responses", "chat"]
    assert err2 is None and data2 == {"blind_translation": "ok"}
    assert n2 == 2 and ti2 == 10 and to2 == 5

    # 3. Non-JSON response preserves known usage tokens across retry
    sdk3 = _FakeSDK(
        [("not-json-at-all", 7, 3)],
        [("still-not-json", 8, 4)],
    )
    data3, ti3, to3, n3, err3 = _invoke_stage_with_retry(
        stage=ModelStage.TRANSLATE,
        ensure_client=lambda: (sdk3, "fake"),
        system_prompt="sys",
        user_prompt="usr",
    )
    assert sdk3.calls == ["responses", "chat"]
    assert data3 is None and err3 is not None
    assert n3 == 2 and ti3 == 15 and to3 == 7

    # 4. Schema-invalid JSON retries on same transport within budget=2
    sdk4 = _FakeSDK(
        [('{"blind_translation": ""}', 10, 2), ('{"blind_translation": "   "}', 12, 3)],
        [],
    )
    data4, ti4, to4, n4, err4 = _invoke_stage_with_retry(
        stage=ModelStage.TRANSLATE,
        ensure_client=lambda: (sdk4, "fake"),
        system_prompt="sys",
        user_prompt="usr",
    )
    assert sdk4.calls == ["responses", "responses"]
    assert data4 is None and err4 is not None and "translate_invalid" in err4
    assert n4 == 2 and ti4 == 22 and to4 == 5

    # 5. Direct success -> exactly 1 call
    sdk5 = _FakeSDK([('{"blind_translation": "clean"}', 4, 2)], [])
    data5, ti5, to5, n5, err5 = _invoke_stage_with_retry(
        stage=ModelStage.TRANSLATE,
        ensure_client=lambda: (sdk5, "fake"),
        system_prompt="sys",
        user_prompt="usr",
    )
    assert sdk5.calls == ["responses"]
    assert err5 is None and data5 == {"blind_translation": "clean"}
    assert n5 == 1 and ti5 == 4 and to5 == 2

    # 6. Numeric path: responses fails -> chat fallback succeeds (2 real calls, counted once as 2)
    src = tmp_path / "Num.lean"
    src.write_text("theorem t : True := trivial\n", encoding="utf-8")
    decl = DeclIR(
        declName="analyticChain",
        kind="theorem",
        prettyType="\u2200 x : \u211d, Real.exp x = f2 x",
        localDefs=[
            LocalDefIR(
                name=f"f{i}", alias=f"A{i}", kind="def",
                prettyType="\u211d \u2192 \u211d", prettyBody="Real.exp", shadowsStandard=False,
            )
            for i in range(3)
        ],
    )
    sdk6 = _FakeSDK(
        [
            ('{"blind_translation": "exp chain"}', 10, 5),
            ('{"verdict": "ALIGNED", "summary": "ok"}', 20, 6),
            RuntimeError("num_responses_fail"),
        ],
        [
            ('{"evaluable": false, "reason": "symbolic"}', 30, 7),
        ],
    )
    with patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(sdk6, "fake")):
        v_num, _, batches_num = run_llm_audit_with_evidence(
            decl, src, "exp", [], numeric_check=True,
        )
    assert sdk6.calls == ["responses", "responses", "responses", "chat"]
    assert v_num.model_calls == 4
    assert v_num.prompt_tokens == 60 and v_num.completion_tokens == 18
    num_chk = next(c for b in batches_num for c in b.checks if c.check_kind == "numeric.falsify")
    assert num_chk.attempts == 2
    assert (num_chk.usage.new_input, num_chk.usage.new_output) == (30, 7)

    # 7. Numeric path: both APIs fail -> exactly 2 real calls, error status recorded
    sdk7 = _FakeSDK(
        [
            ('{"blind_translation": "exp chain"}', 10, 5),
            ('{"verdict": "ALIGNED", "summary": "ok"}', 20, 6),
            RuntimeError("num_r_fail"),
        ],
        [
            RuntimeError("num_c_fail"),
        ],
    )
    with patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(sdk7, "fake")):
        v_err, _, batches_err = run_llm_audit_with_evidence(
            decl, src, "exp", [], numeric_check=True,
        )
    assert sdk7.calls == ["responses", "responses", "responses", "chat"]
    assert v_err.model_calls == 4
    err_chk = next(c for b in batches_err for c in b.checks if c.check_kind == "numeric.falsify")
    assert err_chk.status == CheckStatus.ERROR
    assert err_chk.attempts == 2


@pytest.mark.slow
def test_r01_diff_boundaries_and_receipt_persistence(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    import hashlib
    import shutil
    import subprocess

    from lean_faith.audit_result import (
        CheckStatus,
        ClaimDirection,
        ClaimKind,
        EvidenceKind,
        RetentionPolicy,
        TargetKind,
        VerificationStatus,
    )
    from lean_faith.equiv import _collect_diff_kernel_receipts as orig_collect
    from lean_faith.ir import Severity
    from lean_faith.lean_runner import run_lean_snippet
    from lean_faith.pipeline import AuditConfig, AuditRequest, audit_v2_with_v1

    if shutil.which("git") is None or shutil.which("lean") is None:
        pytest.skip("git or lean binary not available")

    def _git(repo: Path, *args: str) -> None:
        subprocess.run(
            ["git", *args],
            cwd=repo,
            check=True,
            capture_output=True,
            text=True,
        )

    def _init_repo(name: str) -> Path:
        repo = tmp_path / name
        repo.mkdir()
        _git(repo, "init")
        _git(repo, "config", "user.email", "test@example.com")
        _git(repo, "config", "user.name", "Test User")
        base_lean = (
            "theorem change (n : Nat) : n + 0 = n := by omega\n"
            "theorem weaker : False := by sorry\n"
            "theorem stronger : True := trivial\n"
        )
        (repo / "Main.lean").write_text(base_lean, encoding="utf-8")
        _git(repo, "add", "Main.lean")
        _git(repo, "commit", "-m", "base")
        head_lean = (
            "theorem change : True := by trivial\n"
            "theorem weaker : True := trivial\n"
            "theorem stronger : False := by sorry\n"
        )
        (repo / "Main.lean").write_text(head_lean, encoding="utf-8")
        _git(repo, "add", "Main.lean")
        _git(repo, "commit", "-m", "head")
        return repo

    def _run_diff(repo: Path, art_root: Path):
        cfg = AuditConfig(
            run_probes=False,
            run_llm=False,
            check_diff_equiv=True,
            cache_dir=art_root,
            retention=RetentionPolicy.REPLAY_ALLOWED,
        )
        req = AuditRequest(
            mode="diff",
            target=repo,
            repo_dir=repo,
            git_base="HEAD~1",
            config=cfg,
        )
        return audit_v2_with_v1(req)

    def _pair_by_name(v2):
        return {
            t.full_name: t
            for t in v2.targets
            if t.kind == TargetKind.DIFF_PAIR and t.full_name
        }

    # Case 1: Normal run - 4 artifacts valid & loadable in Lean 4,
    # weaker cites BASE_TO_HEAD + SEPARATION, stronger cites HEAD_TO_BASE + SEPARATION,
    # change stays COMPLETED with CRITICAL RISK + separate OBSERVED_FACT.
    repo1 = _init_repo("repo_normal")
    art1 = tmp_path / "art_normal"
    v2_ok, v1_ok = _run_diff(repo1, art1)
    pairs1 = _pair_by_name(v2_ok)
    assert set(pairs1) >= {"change", "weaker", "stronger"}
    ev_by_id1 = {e.id: e for e in v2_ok.evidence}

    # Verify all 4 persisted proof artifacts exist, match SHA-256, and typecheck in Lean 4.
    art_dir1 = art1 / "proof_artifacts"
    art_files1 = sorted(art_dir1.glob("negation_*.lean"))
    assert len(art_files1) == 4
    rel_evs1 = [e for e in v2_ok.evidence if e.kind == EvidenceKind.RELATION]
    assert len(rel_evs1) == 4
    for ev in rel_evs1:
        assert ev.verification == VerificationStatus.VERIFIED
        assert ev.artifact_ref is not None and ev.artifact_digest is not None
        fpath = (art1 / ev.artifact_ref).resolve()
        assert fpath.is_file()
        data = fpath.read_bytes()
        assert "sha256:" + hashlib.sha256(data).hexdigest() == ev.artifact_digest
        lean_res = run_lean_snippet(data.decode("utf-8"), cwd=repo1, lake_root=None, timeout_s=20.0)
        assert lean_res.returncode == 0 and not lean_res.timed_out, lean_res.stderr

    # weaker FindingV2 cites BOTH BASE_TO_HEAD and SEPARATION on same pair & context.
    w_pair = pairs1["weaker"]
    w_fnd = next(f for f in v2_ok.findings if f.target_ids == [w_pair.target_id] and f.rule_id == "LSG207")
    assert w_fnd.claim_kind == ClaimKind.SEPARATION
    assert len(w_fnd.evidence_ids) == 2
    w_sup = [ev_by_id1[eid] for eid in w_fnd.evidence_ids]
    assert {(e.claim.kind, e.claim.direction) for e in w_sup} == {
        (ClaimKind.IMPLICATION, ClaimDirection.BASE_TO_HEAD),
        (ClaimKind.SEPARATION, ClaimDirection.NONE),
    }
    assert len({e.context_digest for e in w_sup}) == 1
    assert all(e.target_ids == [w_pair.target_id] and e.verification == VerificationStatus.VERIFIED for e in w_sup)

    # stronger FindingV2 cites BOTH HEAD_TO_BASE and SEPARATION on same pair & context.
    s_pair = pairs1["stronger"]
    s_fnd = next(f for f in v2_ok.findings if f.target_ids == [s_pair.target_id] and f.rule_id == "LSG207")
    assert s_fnd.claim_kind == ClaimKind.SEPARATION
    assert len(s_fnd.evidence_ids) == 2
    s_sup = [ev_by_id1[eid] for eid in s_fnd.evidence_ids]
    assert {(e.claim.kind, e.claim.direction) for e in s_sup} == {
        (ClaimKind.IMPLICATION, ClaimDirection.HEAD_TO_BASE),
        (ClaimKind.SEPARATION, ClaimDirection.NONE),
    }
    assert len({e.context_digest for e in s_sup}) == 1
    assert all(e.target_ids == [s_pair.target_id] and e.verification == VerificationStatus.VERIFIED for e in s_sup)

    # change has COMPLETED, CRITICAL RISK (machine_verified=False), AND separate OBSERVED_FACT without separation proof.
    c_pair = pairs1["change"]
    c_chk = next(c for c in v2_ok.checks if c.check_kind == "diff.equiv" and c.target_ids == [c_pair.target_id])
    assert c_chk.status == CheckStatus.COMPLETED
    c_fnd = next(f for f in v2_ok.findings if f.target_ids == [c_pair.target_id] and f.rule_id == "LSG207")
    assert c_fnd.severity == Severity.CRITICAL
    assert c_fnd.claim_kind == ClaimKind.RISK
    c_evs = [e for e in v2_ok.evidence if e.check_id == c_chk.check_id]
    assert any(
        e.kind == EvidenceKind.OBSERVATION
        and e.claim.kind == ClaimKind.OBSERVED_FACT
        and e.verification == VerificationStatus.OBSERVED
        for e in c_evs
    )
    assert not any(
        e.claim.kind == ClaimKind.SEPARATION and e.verification == VerificationStatus.VERIFIED
        for e in c_evs
    )
    c_v1 = next(f for r in v1_ok.results if r.decl_name == "change" for f in r.findings if f.rule_id == "LSG207")
    assert c_v1.severity == Severity.CRITICAL and c_v1.machine_verified is False

    # Case 2: File collision at art/proof_artifacts -> no FileExistsError, original file untouched, INCOMPLETE + revoked.
    repo2 = _init_repo("repo_collision")
    art2 = tmp_path / "art_collision"
    art2.mkdir()
    blocker = art2 / "proof_artifacts"
    marker = b"KEEP_ME_UNTOUCHED_12345"
    blocker.write_bytes(marker)
    v2_col, v1_col = _run_diff(repo2, art2)
    assert blocker.is_file() and blocker.read_bytes() == marker
    pairs2 = _pair_by_name(v2_col)
    for dname in ("weaker", "stronger"):
        pid = pairs2[dname].target_id
        chk = next(c for c in v2_col.checks if c.check_kind == "diff.equiv" and c.target_ids == [pid])
        assert chk.status == CheckStatus.INCOMPLETE
        assert chk.reason_code == "artifact_persist_failed"
        fnd = next(f for f in v2_col.findings if f.target_ids == [pid] and f.rule_id == "LSG207")
        assert fnd.claim_kind == ClaimKind.RISK
        assert "strictly" not in fnd.title.lower()
        r1_c = next(r for r in v1_col.results if r.decl_name == dname)
        eq1_c = r1_c.diff_equivalence
        assert eq1_c is not None and eq1_c.relation == "INCOMPARABLE"
        assert not (eq1_c.forward_proved or eq1_c.backward_proved or eq1_c.separated_proved)
        assert not (eq1_c.forward_qualified or eq1_c.backward_qualified or eq1_c.separation_qualified)
        assert eq1_c.receipt_incomplete_reason is not None and "artifact_persist_failed" in eq1_c.receipt_incomplete_reason
        v1_f = next(f for f in r1_c.findings if f.rule_id == "LSG207")
        assert v1_f.machine_verified is False
        assert "strictly" not in v1_f.title.lower()
    assert any("[diff:incomplete]" in e for e in v1_col.errors)
    c_chk2 = next(c for c in v2_col.checks if c.check_kind == "diff.equiv" and c.target_ids == [pairs2["change"].target_id])
    assert c_chk2.status == CheckStatus.COMPLETED

    # Case 3: _persist_proof_artifact returns (None, None) -> v1/v2 revoked, INCOMPLETE + artifact_persist_failed.
    repo3 = _init_repo("repo_persist_none")
    art3 = tmp_path / "art_persist_none"
    monkeypatch.setattr("lean_faith.pipeline._persist_proof_artifact", lambda *a, **kw: (None, None))
    v2_none, v1_none = _run_diff(repo3, art3)
    pairs3 = _pair_by_name(v2_none)
    assert not any(
        e.kind == EvidenceKind.RELATION and e.verification == VerificationStatus.VERIFIED
        for e in v2_none.evidence
    )
    for dname in ("weaker", "stronger"):
        pid = pairs3[dname].target_id
        chk = next(c for c in v2_none.checks if c.check_kind == "diff.equiv" and c.target_ids == [pid])
        assert chk.status == CheckStatus.INCOMPLETE
        assert chk.reason_code == "artifact_persist_failed"
        fnd = next(f for f in v2_none.findings if f.target_ids == [pid] and f.rule_id == "LSG207")
        assert fnd.claim_kind == ClaimKind.RISK
        assert "strictly" not in fnd.title.lower()
        r1_n = next(r for r in v1_none.results if r.decl_name == dname)
        eq1_n = r1_n.diff_equivalence
        assert eq1_n is not None and eq1_n.relation == "INCOMPARABLE"
        assert not (eq1_n.forward_proved or eq1_n.backward_proved or eq1_n.separated_proved)
        assert not (eq1_n.forward_qualified or eq1_n.backward_qualified or eq1_n.separation_qualified)
        assert eq1_n.receipt_incomplete_reason is not None and "artifact_persist_failed" in eq1_n.receipt_incomplete_reason
        v1_f = next(f for f in r1_n.findings if f.rule_id == "LSG207")
        assert v1_f.machine_verified is False
        assert "strictly" not in v1_f.title.lower()
    assert any("[diff:incomplete]" in e for e in v1_none.errors)
    c_chk3 = next(c for c in v2_none.checks if c.check_kind == "diff.equiv" and c.target_ids == [pairs3["change"].target_id])
    assert c_chk3.status == CheckStatus.COMPLETED

    # Case 4: Missing kernel receipts -> INCOMPLETE + receipt_missing, booleans & relation revoked, change stays COMPLETED.
    repo4 = _init_repo("repo_no_receipts")
    art4 = tmp_path / "art_no_receipts"
    monkeypatch.setattr("lean_faith.pipeline._persist_proof_artifact", __import__("lean_faith.witness_lifter", fromlist=["_persist_proof_artifact"])._persist_proof_artifact)

    def _empty_receipts(*args, **kwargs):
        env_d, _recs, _snips = orig_collect(*args, **kwargs)
        return env_d, {}, {}

    monkeypatch.setattr("lean_faith.equiv._collect_diff_kernel_receipts", _empty_receipts)
    v2_mr, v1_mr = _run_diff(repo4, art4)
    pairs4 = _pair_by_name(v2_mr)
    for dname, exp_sev in (("weaker", Severity.CRITICAL), ("stronger", Severity.HIGH)):
        pid = pairs4[dname].target_id
        chk = next(c for c in v2_mr.checks if c.check_kind == "diff.equiv" and c.target_ids == [pid])
        assert chk.status == CheckStatus.INCOMPLETE
        assert chk.reason_code == "receipt_missing"
        fnd = next(f for f in v2_mr.findings if f.target_ids == [pid] and f.rule_id == "LSG207")
        assert fnd.claim_kind == ClaimKind.RISK
        assert fnd.severity == exp_sev
        assert "strictly" not in fnd.title.lower()
        r1 = next(r for r in v1_mr.results if r.decl_name == dname)
        eq1 = r1.diff_equivalence
        assert eq1 is not None
        assert eq1.relation == "INCOMPARABLE"
        assert eq1.receipt_incomplete_reason is not None
        assert not (eq1.forward_proved or eq1.backward_proved or eq1.separated_proved)
        assert not (eq1.forward_qualified or eq1.backward_qualified or eq1.separation_qualified)
        v1_f = next(f for f in r1.findings if f.rule_id == "LSG207")
        assert v1_f.machine_verified is False
        assert v1_f.severity == exp_sev
        assert "strictly" not in v1_f.title.lower()
    assert any("[diff:incomplete]" in e for e in v1_mr.errors)
    r_change = next(r for r in v1_mr.results if r.decl_name == "change")
    assert r_change.diff_equivalence is not None and r_change.diff_equivalence.receipt_incomplete_reason is None
    c_chk4 = next(c for c in v2_mr.checks if c.check_kind == "diff.equiv" and c.target_ids == [pairs4["change"].target_id])
    assert c_chk4.status == CheckStatus.COMPLETED

    # Case 5: Only ONE direction (SEPARATION) fails artifact persistence -> downgraded & synced in v1/v2.
    repo5 = _init_repo("repo_partial_persist")
    art5 = tmp_path / "art_partial_persist"
    orig_persist = __import__("lean_faith.witness_lifter", fromlist=["_persist_proof_artifact"])._persist_proof_artifact
    monkeypatch.setattr("lean_faith.equiv._collect_diff_kernel_receipts", orig_collect)

    def _fail_only_separation_persist(env, *, goal_digest="", snippet=""):
        if "theorem _sep" in snippet or "¬ (" in snippet:
            return None, None
        return orig_persist(env, goal_digest=goal_digest, snippet=snippet)

    monkeypatch.setattr("lean_faith.pipeline._persist_proof_artifact", _fail_only_separation_persist)
    v2_pp, v1_pp = _run_diff(repo5, art5)
    pairs5 = _pair_by_name(v2_pp)
    ev_by_id5 = {e.id: e for e in v2_pp.evidence}
    for dname, exp_sev, kept_dir in (
        ("weaker", Severity.CRITICAL, "backward"),
        ("stronger", Severity.HIGH, "forward"),
    ):
        pid = pairs5[dname].target_id
        chk = next(c for c in v2_pp.checks if c.check_kind == "diff.equiv" and c.target_ids == [pid])
        assert chk.status == CheckStatus.INCOMPLETE
        assert chk.reason_code == "artifact_persist_failed"
        fnd = next(f for f in v2_pp.findings if f.target_ids == [pid] and f.rule_id == "LSG207")
        assert fnd.claim_kind == ClaimKind.RISK
        assert fnd.severity == exp_sev
        assert "strictly" not in fnd.title.lower()
        chk_evs = [ev_by_id5[eid] for eid in chk.evidence_ids]
        sep_ev = next(e for e in chk_evs if e.kind == EvidenceKind.RELATION and e.claim.kind == ClaimKind.SEPARATION)
        assert sep_ev.verification == VerificationStatus.UNVERIFIED
        assert sep_ev.artifact_ref is None
        assert sep_ev.detail is not None and sep_ev.detail.failure_code == "artifact_persist_failed"
        imp_ev = next(e for e in chk_evs if e.kind == EvidenceKind.RELATION and e.claim.kind == ClaimKind.IMPLICATION)
        assert imp_ev.verification == VerificationStatus.UNVERIFIED
        assert imp_ev.artifact_ref is not None
        assert imp_ev.detail is not None and imp_ev.detail.failure_code == "artifact_persist_failed"
        r1_p = next(r for r in v1_pp.results if r.decl_name == dname)
        eq1_p = r1_p.diff_equivalence
        assert eq1_p is not None and eq1_p.relation == "INCOMPARABLE"
        assert eq1_p.separated_proved is False and eq1_p.separation_qualified is False
        assert getattr(eq1_p, f"{kept_dir}_proved") is True
        assert getattr(eq1_p, f"{kept_dir}_qualified") is True
        assert eq1_p.receipt_incomplete_reason == "artifact_persist_failed:SEPARATION"
        v1_f = next(f for f in r1_p.findings if f.rule_id == "LSG207")
        assert v1_f.machine_verified is False and v1_f.severity == exp_sev
        assert "strictly" not in v1_f.title.lower()
    assert any("[diff:incomplete]" in e for e in v1_pp.errors)
    c_chk5 = next(c for c in v2_pp.checks if c.check_kind == "diff.equiv" and c.target_ids == [pairs5["change"].target_id])
    assert c_chk5.status == CheckStatus.COMPLETED

    # Case 6: Only ONE direction (SEPARATION) missing kernel receipt -> INCOMPLETE, relation & sep booleans revoked.
    repo6 = _init_repo("repo_partial_receipt")
    art6 = tmp_path / "art_partial_receipt"
    monkeypatch.setattr("lean_faith.pipeline._persist_proof_artifact", orig_persist)

    def _drop_sep_receipt(*args, **kwargs):
        env_d, recs, snips = orig_collect(*args, **kwargs)
        recs2 = {k: {dk: dv for dk, dv in v.items() if dk != "SEPARATION"} for k, v in recs.items()}
        snips2 = {k: {dk: dv for dk, dv in v.items() if dk != "SEPARATION"} for k, v in snips.items()}
        return env_d, recs2, snips2

    monkeypatch.setattr("lean_faith.equiv._collect_diff_kernel_receipts", _drop_sep_receipt)
    v2_pr, v1_pr = _run_diff(repo6, art6)
    pairs6 = _pair_by_name(v2_pr)
    for dname, exp_sev in (("weaker", Severity.CRITICAL), ("stronger", Severity.HIGH)):
        pid = pairs6[dname].target_id
        chk = next(c for c in v2_pr.checks if c.check_kind == "diff.equiv" and c.target_ids == [pid])
        assert chk.status == CheckStatus.INCOMPLETE
        assert chk.reason_code == "receipt_missing"
        fnd = next(f for f in v2_pr.findings if f.target_ids == [pid] and f.rule_id == "LSG207")
        assert fnd.claim_kind == ClaimKind.RISK
        assert fnd.severity == exp_sev
        assert "strictly" not in fnd.title.lower()
        r1_pr = next(r for r in v1_pr.results if r.decl_name == dname)
        eq1_pr = r1_pr.diff_equivalence
        assert eq1_pr is not None and eq1_pr.relation == "INCOMPARABLE"
        assert eq1_pr.separated_proved is False and eq1_pr.separation_qualified is False
        assert eq1_pr.receipt_incomplete_reason == "receipt_missing:SEPARATION"
        v1_f = next(f for f in r1_pr.findings if f.rule_id == "LSG207")
        assert v1_f.machine_verified is False and v1_f.severity == exp_sev
        assert "strictly" not in v1_f.title.lower()
    assert any("[diff:incomplete]" in e for e in v1_pr.errors)
    c_chk6 = next(c for c in v2_pr.checks if c.check_kind == "diff.equiv" and c.target_ids == [pairs6["change"].target_id])
    assert c_chk6.status == CheckStatus.COMPLETED


@pytest.mark.slow
def test_r01_partial_failure_matrix(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    import shutil
    import subprocess

    from lean_faith.audit_policy import resolve_effective_policy
    from lean_faith.audit_result import (
        CheckStatus,
        ClaimKind,
        EvidenceKind,
        RetentionPolicy,
        TargetKind,
        VerificationStatus,
    )
    from lean_faith.equiv import _collect_diff_kernel_receipts as orig_collect
    from lean_faith.ir import Severity
    from lean_faith.pipeline import AuditConfig, AuditRequest, audit_v2_with_v1
    from lean_faith.witness_lifter import _persist_proof_artifact as orig_persist

    if shutil.which("git") is None or shutil.which("lean") is None:
        pytest.skip("git or lean binary not available")

    def _git(repo: Path, *args: str) -> None:
        subprocess.run(["git", *args], cwd=repo, check=True, capture_output=True, text=True)

    def _init_repo(name: str) -> Path:
        repo = tmp_path / name
        repo.mkdir()
        _git(repo, "init")
        _git(repo, "config", "user.email", "test@example.com")
        _git(repo, "config", "user.name", "Test User")
        (repo / "Main.lean").write_text(
            "theorem change (n : Nat) : n + 0 = n := by omega\n"
            "theorem weaker : False := by sorry\n"
            "theorem stronger : True := trivial\n",
            encoding="utf-8",
        )
        _git(repo, "add", "Main.lean")
        _git(repo, "commit", "-m", "base")
        (repo / "Main.lean").write_text(
            "theorem change : True := by trivial\n"
            "theorem weaker : True := trivial\n"
            "theorem stronger : False := by sorry\n",
            encoding="utf-8",
        )
        _git(repo, "add", "Main.lean")
        _git(repo, "commit", "-m", "head")
        return repo

    def _run_case(
        label: str,
        retention: RetentionPolicy,
        *,
        expected_reason: str,
        expected_failed_pair: str | None,
        persist_fn=None,
        collect_fn=None,
        fail_on: Severity | str = Severity.CRITICAL,
        fail_on_incomplete: bool | None = None,
    ) -> None:
        repo = _init_repo(label)
        cfg = AuditConfig(
            run_probes=False,
            run_llm=False,
            use_cache=False,
            check_diff_equiv=True,
            cache_dir=tmp_path / f"art_{label}",
            retention=retention,
        )
        pol = resolve_effective_policy(
            command="diff",
            fail_on=fail_on,
            fail_on_incomplete=fail_on_incomplete,
        )
        req = AuditRequest(mode="diff", target=repo, repo_dir=repo, git_base="HEAD~1", config=cfg)
        monkeypatch.setattr("lean_faith.pipeline._persist_proof_artifact", persist_fn or orig_persist)
        monkeypatch.setattr("lean_faith.equiv._collect_diff_kernel_receipts", collect_fn or orig_collect)
        v2, v1 = audit_v2_with_v1(req, policy=pol)

        # No contract/fatal failure; all 3 diff pairs present.
        assert not any(e.code.startswith("contract:") for e in v2.errors), v2.errors
        assert v2.checks
        pairs = {t.full_name: t.target_id for t in v2.targets if t.kind == TargetKind.DIFF_PAIR and t.full_name}
        assert set(pairs) >= {"change", "weaker", "stronger"}
        ev_by_id = {e.id: e for e in v2.evidence}

        # Exit semantics: CRITICAL takes precedence (1); without fail_on, incomplete exits 3.
        if fail_on == Severity.CRITICAL:
            assert v2.decision.exit_code == 1
        elif fail_on == "none" and fail_on_incomplete:
            assert v2.decision.exit_code == 3

        # Identify which strict pair was degraded vs which stayed certified.
        degraded = []
        certified = []
        for nm in ("weaker", "stronger"):
            chk = next(c for c in v2.checks if c.check_kind == "diff.equiv" and c.target_ids == [pairs[nm]])
            if chk.status == CheckStatus.INCOMPLETE:
                degraded.append((nm, chk))
            else:
                certified.append((nm, chk))

        assert len(degraded) == 1 and len(certified) == 1
        d_nm, d_chk = degraded[0]
        o_nm, o_chk = certified[0]
        if expected_failed_pair is not None:
            assert d_nm == expected_failed_pair

        # Degraded pair checks: INCOMPLETE, zero VERIFIED evidence, RISK finding, v1/v2 synced.
        assert d_chk.reason_code == expected_reason
        d_evs = [ev_by_id[eid] for eid in d_chk.evidence_ids]
        assert not any(e.verification == VerificationStatus.VERIFIED for e in d_evs)
        d_fnd = next(f for f in v2.findings if f.target_ids == [pairs[d_nm]] and f.rule_id == "LSG207")
        assert d_fnd.claim_kind == ClaimKind.RISK
        assert "strictly" not in d_fnd.title.lower()
        r_d = next(r for r in v1.results if r.decl_name == d_nm)
        assert r_d.diff_equivalence is not None and r_d.diff_equivalence.relation == "INCOMPARABLE"
        f_d = next(f for f in r_d.findings if f.rule_id == "LSG207")
        assert f_d.machine_verified is False and "strictly" not in f_d.title.lower()
        assert any("[diff:incomplete]" in e for e in v1.errors)

        # Other strict relation pair MUST remain fully certified.
        assert o_chk.status == CheckStatus.COMPLETED
        o_fnd = next(f for f in v2.findings if f.target_ids == [pairs[o_nm]] and f.rule_id == "LSG207")
        assert o_fnd.claim_kind == ClaimKind.SEPARATION
        assert len(o_fnd.evidence_ids) == 2
        assert all(ev_by_id[eid].verification == VerificationStatus.VERIFIED for eid in o_fnd.evidence_ids)
        r_o = next(r for r in v1.results if r.decl_name == o_nm)
        f_o = next(f for f in r_o.findings if f.rule_id == "LSG207")
        assert f_o.machine_verified is True

        # Structural change pair MUST remain independently preserved.
        c_chk = next(c for c in v2.checks if c.check_kind == "diff.equiv" and c.target_ids == [pairs["change"]])
        assert c_chk.status == CheckStatus.COMPLETED
        c_evs = [ev_by_id[eid] for eid in c_chk.evidence_ids]
        assert any(
            e.kind == EvidenceKind.OBSERVATION
            and e.claim.kind == ClaimKind.OBSERVED_FACT
            and e.verification == VerificationStatus.OBSERVED
            for e in c_evs
        )
        c_fnd = next(f for f in v2.findings if f.target_ids == [pairs["change"]] and f.rule_id == "LSG207")
        assert c_fnd.severity == Severity.CRITICAL and c_fnd.claim_kind == ClaimKind.RISK

    def _make_persist_fail_nth(target_n: int):
        cnt = [0]

        def _fn(env, *, goal_digest="", snippet=""):
            cnt[0] += 1
            if cnt[0] == target_n:
                return None, None
            return orig_persist(env, goal_digest=goal_digest, snippet=snippet)

        return _fn

    def _make_drop(dir_name: str):
        def _fn(*args, **kwargs):
            env_d, recs, snips = orig_collect(*args, **kwargs)
            recs2 = {k: dict(v) for k, v in recs.items()}
            if "weaker" in recs2 and dir_name in recs2["weaker"]:
                del recs2["weaker"][dir_name]
            return env_d, recs2, snips

        return _fn

    _run_case("persist_1", RetentionPolicy.REPLAY_ALLOWED, expected_reason="artifact_persist_failed", expected_failed_pair=None, persist_fn=_make_persist_fail_nth(1))
    _run_case("persist_2", RetentionPolicy.REPLAY_ALLOWED, expected_reason="artifact_persist_failed", expected_failed_pair=None, persist_fn=_make_persist_fail_nth(2))
    _run_case("drop_b2h", RetentionPolicy.REPLAY_ALLOWED, expected_reason="receipt_missing", expected_failed_pair="weaker", collect_fn=_make_drop("BASE_TO_HEAD"))
    _run_case("drop_sep", RetentionPolicy.REPLAY_ALLOWED, expected_reason="receipt_missing", expected_failed_pair="weaker", collect_fn=_make_drop("SEPARATION"))
    _run_case("digest_only_drop_sep", RetentionPolicy.DIGEST_ONLY, expected_reason="receipt_missing", expected_failed_pair="weaker", collect_fn=_make_drop("SEPARATION"))
    _run_case("drop_sep_incomplete_exit", RetentionPolicy.REPLAY_ALLOWED, expected_reason="receipt_missing", expected_failed_pair="weaker", collect_fn=_make_drop("SEPARATION"), fail_on="none", fail_on_incomplete=True)


def test_attach_extra_batches_certified_lsg301_assembly() -> None:
    """B3 certified evidence assembly: strict target, receipt, reference, and joint candidate binding."""
    from test_result_contract import build_joint_second_member_candidate_fixture

    from lean_faith.audit_result import (
        CheckSpec,
        FindingV2,
        TargetKind,
        validate_audit_report_v2,
    )
    from lean_faith.ir import Finding, LLMVerdict, SCIDimension
    from lean_faith.llm_auditor import _qualified_negation_from_batch
    from lean_faith.pipeline import (
        _attach_extra_batches,
        _llm_result_to_check_batch,
        _resolve_joint_candidate_member_id,
    )

    rep, _cand = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.COMPLETED)
    joint_target = next(t for t in rep.targets if t.kind == TargetKind.JOINT)
    members = [t for t in rep.targets if t.kind == TargetKind.DECLARATION]
    member_a = next(t for t in members if t.full_name == "Joint.A")
    member_b = next(t for t in members if t.full_name == "Joint.B")
    tid_a = member_a.target_id
    tid_b = member_b.target_id
    cfg_digest = canonical_digest({"cfg": "b3_assembly"}, namespace="cfg")
    ctx_a = canonical_digest({"target": tid_a}, namespace="check_ctx")
    ctx_j = canonical_digest({"target": joint_target.target_id}, namespace="check_ctx")

    raw_lsg301 = Finding(
        rule_id="LSG301",
        layer="L3-llm",
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S1a",
        title="Model claims semantic divergence",
        detail="Uncertified model claim",
        machine_verified=False,
    )
    verdict_raw = LLMVerdict(
        ran=True,
        verdict="MISFORMALIZED",
        model="fake-model",
        samples=1,
        model_calls=1,
        summary="misformalized",
    )

    def _make_qualified_batch(target_ref) -> CheckBatch:
        ev_template = next(e for e in rep.evidence if e.id == "ev_verify_b")
        chk_template = next(c for c in rep.checks if c.check_id == "chk_verify_b")
        tid = target_ref.target_id
        ev_id = f"ev_cert_{tid}"
        chk_id = f"chk_cert_{tid}"
        proof = ev_template.proof.model_copy(update={"formal_target_id": tid})
        ev = ev_template.model_copy(
            update={
                "id": ev_id,
                "check_id": chk_id,
                "target_ids": [tid],
                "claim": Claim(
                    kind=ClaimKind.NEGATION,
                    statement=f"Verified negation of {target_ref.full_name}",
                    goal_digest=proof.goal_digest,
                    subject_ids=[tid],
                ),
                "proof": proof,
            }
        )
        chk = chk_template.model_copy(
            update={
                "check_id": chk_id,
                "target_ids": [tid],
                "status": CheckStatus.COMPLETED,
                "execution_source": ExecutionSource.LIVE,
                "attempts": 1,
                "evidence_ids": [ev_id],
            }
        )
        fnd = FindingV2(
            finding_id=f"fnd_cert_{tid}",
            check_id=chk_id,
            target_ids=[tid],
            rule_id="LSG301",
            sci_dimension=SCIDimension.SEMANTIC,
            sci_category="S1a",
            layer=CheckLayer.L3_WITNESS,
            claim_kind=ClaimKind.NEGATION,
            evidence_ids=[ev_id],
            severity=Severity.CRITICAL,
            title="Machine-verified semantic divergence (S1a)",
            detail=f"Verified negation of {target_ref.full_name}",
        )
        return CheckBatch(checks=[chk], evidence=[ev], findings=[fnd], errors=[])

    # 1. Exact A2 #5 reproducer: unverified MODEL evidence + ERROR check for B relabeled LSG301/NEGATION.
    ev_model_base = next(e for e in rep.evidence if e.id == "ev_model_joint")
    ev_model_b = ev_model_base.model_copy(
        update={
            "id": "ev_bad_model_b",
            "check_id": "chk_bad_err_b",
            "target_ids": [tid_b],
            "claim": ev_model_base.claim.model_copy(update={"subject_ids": [tid_b]}),
            "verification": VerificationStatus.UNVERIFIED,
        }
    )
    chk_err_b = CheckRun(
        check_id="chk_bad_err_b",
        check_kind="verify_negation",
        target_ids=[tid_b],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.ERROR,
        execution_source=ExecutionSource.LIVE,
        reason_code="error",
        attempts=1,
        evidence_ids=[ev_model_b.id],
    )
    fnd_relabeled = FindingV2(
        finding_id="fnd_bad_lsg301_b",
        check_id=chk_err_b.check_id,
        target_ids=[tid_b],
        rule_id="LSG301",
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S1a",
        layer=CheckLayer.L3_WITNESS,
        claim_kind=ClaimKind.NEGATION,
        evidence_ids=[ev_model_b.id],
        severity=Severity.CRITICAL,
        title="Relabeled unverified finding",
        detail="Must not suppress A's downgrade",
    )
    bad_batch = CheckBatch(checks=[chk_err_b], evidence=[ev_model_b], findings=[fnd_relabeled], errors=[])

    assert _qualified_negation_from_batch(bad_batch, expected_target_id=tid_a) == (False, None)
    plan_bad: list[CheckSpec] = []
    batches_bad: list[CheckBatch] = []
    has_cert_bad = _attach_extra_batches(
        plan_bad,
        batches_bad,
        [bad_batch],
        cfg_digest,
        expected_target_ids={tid_a},
    )
    assert has_cert_bad is False
    # Batch is preserved for contract validation downstream.
    assert batches_bad == [bad_batch]
    llm_batch_bad = _llm_result_to_check_batch(
        check_id=f"chk_llm_{tid_a}",
        target_id=tid_a,
        verdict=verdict_raw,
        findings=[raw_lsg301],
        context_digest=ctx_a,
        required=True,
        cached=False,
        skip_certified_lsg301=has_cert_bad,
    )
    llm_batch_ctrl = _llm_result_to_check_batch(
        check_id=f"chk_llm_{tid_a}",
        target_id=tid_a,
        verdict=verdict_raw,
        findings=[raw_lsg301],
        context_digest=ctx_a,
        required=True,
        cached=False,
        skip_certified_lsg301=False,
    )
    assert [f.rule_id for f in llm_batch_bad.findings] == ["LSG302"]
    assert [f.rule_id for f in llm_batch_ctrl.findings] == ["LSG302"]
    assert any(d.code == "unverified_lsg301_downgraded" for d in llm_batch_bad.errors)

    # 2. Qualified receipt for wrong target (B) must NOT certify single-root A.
    qual_b = _make_qualified_batch(member_b)
    assert _attach_extra_batches([], [], [qual_b], cfg_digest, expected_target_ids={tid_a}) is False
    # Fail closed when expected_target_ids is omitted.
    assert _attach_extra_batches([], [], [qual_b], cfg_digest) is False

    # 3. Malformed / incomplete reference cases must NOT certify A.
    qual_a = _make_qualified_batch(member_a)
    assert _attach_extra_batches([], [], [None, {"bad": True}], cfg_digest, expected_target_ids={tid_a}) is False  # type: ignore[list-item]

    ev_a = qual_a.evidence[0]
    chk_a = qual_a.checks[0]
    missing_ref_batch = CheckBatch(
        checks=[chk_a.model_copy(update={"evidence_ids": []})],
        evidence=[ev_a],
        findings=qual_a.findings,
        errors=[],
    )
    assert _attach_extra_batches([], [], [missing_ref_batch], cfg_digest, expected_target_ids={tid_a}) is False

    wrong_subj_batch = CheckBatch.model_construct(
        checks=[chk_a],
        evidence=[ev_a.model_copy(update={"claim": ev_a.claim.model_copy(update={"subject_ids": [tid_b]})})],
        findings=qual_a.findings,
        errors=[],
    )
    assert _attach_extra_batches([], [], [wrong_subj_batch], cfg_digest, expected_target_ids={tid_a}) is False

    bad_goal_batch = CheckBatch.model_construct(
        checks=[chk_a],
        evidence=[
            ev_a.model_copy(
                update={
                    "claim": ev_a.claim.model_copy(
                        update={"goal_digest": canonical_digest({"goal": "mismatch"}, namespace="goal")}
                    )
                }
            )
        ],
        findings=qual_a.findings,
        errors=[],
    )
    assert _attach_extra_batches([], [], [bad_goal_batch], cfg_digest, expected_target_ids={tid_a}) is False

    cached_batch = CheckBatch(
        checks=[chk_a.model_copy(update={"execution_source": ExecutionSource.CACHE, "attempts": 0})],
        evidence=[ev_a],
        findings=qual_a.findings,
        errors=[],
    )
    assert _attach_extra_batches([], [], [cached_batch], cfg_digest, expected_target_ids={tid_a}) is False

    # 4. Normal single-root control: qualified receipt for A certifies & deduplicates cleanly.
    plan_ok: list[CheckSpec] = []
    batches_ok: list[CheckBatch] = []
    has_cert_a = _attach_extra_batches(
        plan_ok,
        batches_ok,
        [qual_a],
        cfg_digest,
        expected_target_ids={tid_a},
    )
    assert has_cert_a is True
    llm_batch_a = _llm_result_to_check_batch(
        check_id=f"chk_llm_{tid_a}",
        target_id=tid_a,
        verdict=verdict_raw,
        findings=[raw_lsg301],
        context_digest=ctx_a,
        required=True,
        cached=False,
        skip_certified_lsg301=has_cert_a,
    )
    all_fnds_a = [f for b in (*batches_ok, llm_batch_a) for f in b.findings]
    assert [f.rule_id for f in all_fnds_a] == ["LSG301"]
    assert all_fnds_a[0].target_ids == [tid_a]

    # 5. Joint-root binding: unbound / wrong / external / ambiguous rejected; bound member B accepted without duplicates.
    assert _resolve_joint_candidate_member_id(None, members, joint_target.member_ids) is None
    assert _resolve_joint_candidate_member_id("Joint.Outside", members, joint_target.member_ids) is None
    assert _attach_extra_batches(
        [],
        [],
        [qual_b],
        cfg_digest,
        expected_target_ids=set(joint_target.member_ids),
        candidate_member_id=None,
        require_candidate_binding=True,
    ) is False
    cand_a = _resolve_joint_candidate_member_id("Joint.A", members, joint_target.member_ids)
    assert cand_a == tid_a
    assert _attach_extra_batches(
        [],
        [],
        [qual_b],
        cfg_digest,
        expected_target_ids=set(joint_target.member_ids),
        candidate_member_id=cand_a,
        require_candidate_binding=True,
    ) is False
    dup_b = member_a.model_copy(update={"full_name": "Joint.B"})
    assert _resolve_joint_candidate_member_id("Joint.B", [member_b, dup_b], joint_target.member_ids) is None

    cand_b = _resolve_joint_candidate_member_id("Joint.B", members, joint_target.member_ids)
    assert cand_b == tid_b
    plan_j: list[CheckSpec] = []
    batches_j: list[CheckBatch] = []
    has_cert_j = _attach_extra_batches(
        plan_j,
        batches_j,
        [qual_b],
        cfg_digest,
        expected_target_ids=set(joint_target.member_ids),
        candidate_member_id=cand_b,
        require_candidate_binding=True,
    )
    assert has_cert_j is True
    llm_batch_j = _llm_result_to_check_batch(
        check_id=f"chk_llm_{joint_target.target_id}",
        target_id=joint_target.target_id,
        verdict=verdict_raw,
        findings=[raw_lsg301],
        context_digest=ctx_j,
        required=True,
        cached=False,
        skip_certified_lsg301=has_cert_j,
    )
    all_fnds_j = [f for b in (*batches_j, llm_batch_j) for f in b.findings]
    assert [f.rule_id for f in all_fnds_j] == ["LSG301"]
    assert all_fnds_j[0].target_ids == [tid_b]

    # Contract validation remains intact on the base fixture report.
    assert validate_audit_report_v2(rep) == []
