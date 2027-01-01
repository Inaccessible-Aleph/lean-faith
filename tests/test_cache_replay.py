"""B2 cache replay, key binding, retention, concurrency, and legacy-rejection tests."""

from __future__ import annotations

import json
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

import pytest

from lean_faith.audit_policy import resolve_effective_policy
from lean_faith.audit_result import (
    AlignmentStatus,
    Binding,
    Candidate,
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckStatus,
    Claim,
    ClaimKind,
    CompletenessStatus,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    FindingDraft,
    FindingV2,
    Judgement,
    ModelRequest,
    ModelResult,
    ModelSource,
    ModelStage,
    ModelVerdict,
    ProofDetail,
    ProofReceipt,
    RetentionPolicy,
    Translation,
    Usage,
    VerificationStatus,
    canonical_digest,
    make_declaration_ref,
    make_joint_ref,
)
from lean_faith.cache import (
    MODEL_CACHE_SUBDIR,
    ModelCache,
    ModelCacheEntry,
    TargetBindingContext,
    VerdictCache,
    compute_response_digest,
    get_or_generate,
)
from lean_faith.ir import (
    DeclIR,
    DynamicProbeSummary,
    Finding,
    LLMVerdict,
    LocalDefIR,
    ProbeOutput,
    SCIDimension,
    Severity,
    compute_fingerprint,
)
from lean_faith.llm_auditor import (
    _BLIND_SYSTEM_PROMPT,
    _JUDGE_SYSTEM_PROMPT,
    _build_blind_user_prompt,
    _build_judge_user_prompt,
    prepare_request,
    run_llm_audit,
)
from lean_faith.pipeline import (
    AuditConfig,
    AuditRequest,
    audit_file,
    audit_v2_with_v1,
)

# ---------------------------------------------------------------------------
# Migrated regression from artifacts/lean-faith-review-bf8f641/test_review.py
# ---------------------------------------------------------------------------

CLEAN = "theorem target (n : Nat) : n < n+1 := by omega\n"
MULTI_LEAN = (
    "theorem partA (n : Nat) : n < n + 1 := by omega\n"
    "theorem partB (n : Nat) : n - 1 < n := by omega\n"
)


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


def judge(model, **extra):
    data = dict(
        verdict="MISFORMALIZED",
        diverging_witness={"object_description": "test point n = 0"},
    )
    data.update(extra)
    model.side_effect = [({"blind_translation": "successor"}, 1, 1), (data, 1, 1)]


def _make_fake_probe(file_path: Path, decls: list[DeclIR]) -> ProbeOutput:
    return ProbeOutput(
        leanVersion="4.34.1",
        mode="file",
        target=str(file_path),
        ok=True,
        declarations=decls,
    )


def _single_decl(name: str = "target", ptype: str = "∀ (n : Nat), n < n + 1") -> DeclIR:
    return DeclIR(declName=name, kind="theorem", prettyType=ptype)


def _mock_clean_probes(file_path: Path, decls: list[DeclIR], **kwargs):
    return {
        d.declName: (DynamicProbeSummary(ran=True, probe_status="complete"), [])
        for d in decls
    }


def test_cache_preserves_findings(source: Path, model) -> None:
    """Migrated verbatim intent from lean-faith-review-bf8f641/test_review.py."""
    judge(model)
    cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=source.parent / "cache",
        inline_spec="successor",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    probe = _make_fake_probe(source, [_single_decl()])
    with patch("lean_faith.pipeline.extract_file_ir", return_value=probe):
        a = audit_file(source, cfg)
        calls_after_cold = model.call_count
        b = audit_file(source, cfg)

    assert a.max_severity is not None and a.max_severity == b.max_severity
    assert calls_after_cold == 2
    assert model.call_count == 2  # Hot run made zero new model calls
    assert b.results[0].llm_verdict.cached is True
    assert b.total_tokens == 0
    assert any(f.rule_id == "LSG302" for f in b.results[0].findings)


# ---------------------------------------------------------------------------
# Single-root & multi-root cold/hot parity (v2 AuditReportV2 + exit codes)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("is_high", [True, False])
def test_single_root_v2_cold_hot_parity(source: Path, is_high: bool) -> None:
    cache_dir = source.parent / "cache"
    probe = _make_fake_probe(source, [_single_decl()])
    judge_payload = (
        {
            "verdict": "MISFORMALIZED",
            "sci_category": "S-BoundaryError",
            "summary": "Fails at zero.",
            "diverging_witness": {"object_description": "counterexample at n = 0"},
        }
        if is_high
        else {
            "verdict": "ALIGNED",
            "sci_category": "NONE",
            "summary": "Matches specification.",
            "diverging_witness": {"object_description": ""},
        }
    )
    responses = [
        ({"blind_translation": "for all n, n < n + 1"}, 120, 30),
        (judge_payload, 200, 50),
    ]
    cfg = AuditConfig(
        run_llm=True,
        run_probes=True,
        cache_dir=cache_dir,
        inline_spec="successor property",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    policy = resolve_effective_policy(command="audit", fail_on="high")

    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.pipeline.run_dynamic_probes_batch", side_effect=_mock_clean_probes),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")) as mk,
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=responses) as call,
    ):
        cold_v2, cold_v1 = audit_v2_with_v1(AuditRequest(target=source, config=cfg), policy)
        assert call.call_count == 2
        assert mk.call_count == 1

        hot_v2, hot_v1 = audit_v2_with_v1(AuditRequest(target=source, config=cfg), policy)
        assert call.call_count == 2  # Zero new LLM calls
        assert mk.call_count == 1  # Zero new client creations

    assert [t.stable_key for t in cold_v2.targets] == [t.stable_key for t in hot_v2.targets]
    assert [f.rule_id for f in cold_v2.findings] == [f.rule_id for f in hot_v2.findings]
    assert [e.claim.kind for e in cold_v2.evidence] == [e.claim.kind for e in hot_v2.evidence]
    assert cold_v2.decision.completeness == hot_v2.decision.completeness == CompletenessStatus.COMPLETE
    assert cold_v2.decision.max_severity == hot_v2.decision.max_severity
    assert cold_v2.decision.exit_code == hot_v2.decision.exit_code
    assert cold_v2.decision.alignment == hot_v2.decision.alignment

    if is_high:
        assert cold_v2.decision.max_severity == Severity.HIGH
        assert cold_v2.decision.exit_code == 1
        assert cold_v2.decision.alignment == AlignmentStatus.MISFORMALIZED
    else:
        assert cold_v2.decision.max_severity is None
        assert cold_v2.decision.exit_code == 0
        assert cold_v2.decision.alignment == AlignmentStatus.ALIGNED

    cold_llm_chk = next(c for c in cold_v2.checks if c.check_kind == "llm.audit")
    hot_llm_chk = next(c for c in hot_v2.checks if c.check_kind == "llm.audit")
    assert cold_llm_chk.execution_source == ExecutionSource.LIVE
    assert cold_llm_chk.usage is not None
    assert cold_llm_chk.usage.new_input == 320
    assert cold_llm_chk.usage.new_output == 80
    assert hot_llm_chk.execution_source == ExecutionSource.CACHE
    assert hot_llm_chk.attempts == 0
    assert hot_llm_chk.usage is not None
    assert hot_llm_chk.usage.new_input == 0
    assert hot_llm_chk.usage.new_output == 0
    assert hot_llm_chk.usage.historical_input == 320
    assert hot_llm_chk.usage.historical_output == 80
    assert hot_v1.total_tokens == 0
    assert cold_v1.max_severity == hot_v1.max_severity


def test_multi_root_joint_cold_hot_parity_and_threshold_switch(tmp_path: Path) -> None:
    lean_file = tmp_path / "Joint.lean"
    lean_file.write_text(MULTI_LEAN, encoding="utf-8")
    decls = [
        _single_decl("partA", "∀ (n : Nat), n < n + 1"),
        _single_decl("partB", "∀ (n : Nat), n - 1 < n"),
    ]
    probe = _make_fake_probe(lean_file, decls)
    responses = [
        ({"blind_translation": "joint translation"}, 150, 40),
        (
            {
                "verdict": "MISFORMALIZED",
                "sci_category": "I-NatSubTruncation",
                "summary": "partB fails at n = 0 due to Nat truncation.",
                "diverging_witness": {"object_description": "partB at n = 0 gives 0 < 0"},
            },
            250,
            60,
        ),
    ]
    cfg = AuditConfig(
        roots=["partA", "partB"],
        run_llm=True,
        run_probes=True,
        cache_dir=tmp_path / "cache",
        inline_spec="both inequalities hold for all naturals",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    pol_high = resolve_effective_policy(command="audit", fail_on="high")
    pol_crit = resolve_effective_policy(command="audit", fail_on="critical")

    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.joint_roots.run_dynamic_probes_batch", side_effect=_mock_clean_probes),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")) as mk,
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=responses) as call,
    ):
        cold_v2, cold_v1 = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg), pol_high)
        hot_v2, hot_v1 = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg), pol_high)
        crit_v2, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg), pol_crit)

    assert call.call_count == 2
    assert mk.call_count == 1
    assert [f.rule_id for f in cold_v2.findings] == ["LSG302"]
    assert [f.rule_id for f in hot_v2.findings] == ["LSG302"]
    assert [f.rule_id for f in crit_v2.findings] == ["LSG302"]
    assert cold_v2.decision.exit_code == 1
    assert hot_v2.decision.exit_code == 1
    assert crit_v2.decision.exit_code == 0  # Threshold switch only re-decides
    assert crit_v2.decision.max_severity == Severity.HIGH
    assert cold_v1.max_severity == hot_v1.max_severity == Severity.HIGH
    hot_chk = next(c for c in hot_v2.checks if c.check_kind == "llm.audit")
    assert hot_chk.execution_source == ExecutionSource.CACHE
    assert hot_chk.usage is not None
    assert hot_chk.usage.new_input == 0
    assert hot_chk.usage.historical_input == 400


def test_suppressed_cold_run_still_replays_unfiltered_findings(source: Path) -> None:
    """Raw unfiltered LSG302 is cached even if cold run suppresses it via lean-faith.toml."""
    cache_dir = source.parent / "cache"
    toml_path = source.parent / "lean-faith.toml"
    toml_path.write_text('[rules]\ndisable = ["LSG302"]\n', encoding="utf-8")

    probe = _make_fake_probe(source, [_single_decl()])
    responses = [
        ({"blind_translation": "successor"}, 10, 5),
        (
            {
                "verdict": "MISFORMALIZED",
                "sci_category": "S-Boundary",
                "summary": "Diverges at n=0.",
                "diverging_witness": {"object_description": "test point n = 0"},
            },
            20,
            10,
        ),
    ]
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=responses) as call,
    ):
        cold = audit_file(
            source,
            AuditConfig(
                run_llm=True,
                run_probes=False,
                cache_dir=cache_dir,
                inline_spec="spec",
                retention=RetentionPolicy.REPLAY_ALLOWED,
            ),
        )
        # Re-run ignoring repo config so LSG302 is no longer suppressed
        hot = audit_file(
            source,
            AuditConfig(
                run_llm=True,
                run_probes=False,
                cache_dir=cache_dir,
                inline_spec="spec",
                ignore_repo_config=True,
                retention=RetentionPolicy.REPLAY_ALLOWED,
            ),
        )

    assert call.call_count == 2  # Zero new LLM calls on hot run
    assert cold.results[0].findings == []
    assert "LSG302" in cold.results[0].suppressed_rules
    assert hot.results[0].llm_verdict.cached is True
    assert [f.rule_id for f in hot.results[0].findings] == ["LSG302"]
    assert hot.max_severity == Severity.HIGH


# ---------------------------------------------------------------------------
# Request key binding & invalidation matrix
# ---------------------------------------------------------------------------


def test_prepare_request_binds_all_semantic_inputs_and_strips_secrets() -> None:
    decl = _single_decl()
    bp = _build_blind_user_prompt(decl, [], dealias=True)
    base = prepare_request(
        stage=ModelStage.JUDGE,
        system_prompt=_JUDGE_SYSTEM_PROMPT,
        user_prompt=_build_judge_user_prompt(decl, "spec A", "bt", []),
        decl=decl,
        spec_text="spec A",
        prior_findings=[],
        provider="openai",
        model="gpt-5.4-mini",
        parent_digests=(canonical_digest("parent1", namespace="model_response"),),
        base_url="https://api.example.com/v1?api_key=sk-secret1234567890",
    )
    # Changing endpoint query secret must NOT change key or leak secret into serialized JSON
    same_endpoint = prepare_request(
        stage=ModelStage.JUDGE,
        system_prompt=_JUDGE_SYSTEM_PROMPT,
        user_prompt=_build_judge_user_prompt(decl, "spec A", "bt", []),
        decl=decl,
        spec_text="spec A",
        prior_findings=[],
        provider="openai",
        model="gpt-5.4-mini",
        parent_digests=(canonical_digest("parent1", namespace="model_response"),),
        base_url="https://api.example.com/v1?api_key=sk-other9999999999",
    )
    assert base.request_digest == same_endpoint.request_digest
    assert "sk-secret" not in base.model_dump_json()
    assert "raw_prompt" not in base.model_dump()

    # Each varying parameter must produce a distinct request_digest
    variants = [
        dict(model="gpt-5.4"),
        dict(provider="anthropic"),
        dict(judge_model="judge-x"),
        dict(escalate_model="arbiter-y"),
        dict(dealias=False),
        dict(verify_witness=True),
        dict(suggest_fix=True),
        dict(numeric_check=False),
        dict(requested_samples=3),
        dict(sample_index=1),
        dict(sampling_params={"temperature": 0.2}),
        dict(template_version="formalrx-cc-v2.1"),
        dict(spec_text="spec B"),
        dict(user_prompt=_build_judge_user_prompt(decl, "spec A", "different bt", [])),
        dict(parent_digests=(canonical_digest("parent2", namespace="model_response"),)),
        dict(
            prior_findings=[
                Finding(
                    rule_id="LSG001",
                    layer="L1-static",
                    severity=Severity.WARN,
                    sci_dimension=SCIDimension.IMPLEMENTATION,
                    sci_category="I-NatSub",
                    title="nat sub",
                    detail="truncates",
                )
            ]
        ),
        dict(
            decl=DeclIR(
                declName=decl.declName,
                kind="theorem",
                prettyType=decl.prettyType,
                localDefs=[
                    LocalDefIR(
                        name="helper",
                        alias="LocalDef_1",
                        kind="def",
                        prettyType="Nat -> Nat",
                        prettyBody="fun x => x",
                        shadowsStandard=False,
                    )
                ],
            )
        ),
    ]
    for overrides in variants:
        kw = dict(
            stage=ModelStage.JUDGE,
            system_prompt=_JUDGE_SYSTEM_PROMPT,
            user_prompt=_build_judge_user_prompt(decl, "spec A", "bt", []),
            decl=decl,
            spec_text="spec A",
            prior_findings=[],
            provider="openai",
            model="gpt-5.4-mini",
            parent_digests=(canonical_digest("parent1", namespace="model_response"),),
            base_url="https://api.example.com/v1",
        )
        kw.update(overrides)
        alt = prepare_request(**kw)
        assert alt.request_digest != base.request_digest, f"Expected key change for {overrides}"

    # Verify compute_fingerprint remains diff-only and ignores model config
    fp_a = compute_fingerprint(decl, spec_text="spec A")
    decl_same_sig = decl.model_copy(update={"docstring": "edited docstring", "axiomsUsed": ["propext"]})
    assert compute_fingerprint(decl_same_sig, spec_text="spec A") == fp_a
    # Translate request uses blind prompt without spec
    t_req = prepare_request(
        stage=ModelStage.TRANSLATE,
        system_prompt=_BLIND_SYSTEM_PROMPT,
        user_prompt=bp,
        decl=decl,
        spec_text=None,
        prior_findings=[],
        provider="openai",
        model="gpt-5.4-mini",
    )
    assert t_req.parent_digests == []


def test_changed_parent_translation_invalidates_judge_stage(tmp_path: Path) -> None:
    lean_file = tmp_path / "Parent.lean"
    lean_file.write_text(CLEAN, encoding="utf-8")
    decl = _single_decl()
    cache = ModelCache(tmp_path / "cache", retention=RetentionPolicy.REPLAY_ALLOWED)

    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json") as call,
    ):
        call.side_effect = [
            ({"blind_translation": "translation V1"}, 10, 5),
            ({"verdict": "ALIGNED", "summary": "ok"}, 20, 5),
        ]
        v1, _ = run_llm_audit(
            decl, lean_file, "spec", [], cache=cache, retention=RetentionPolicy.REPLAY_ALLOWED
        )
        assert call.call_count == 2

        # Corrupt/replace only the translate cache entry so parent response digest changes;
        # judge must miss cache even if old judge entry exists on disk.
        t_key = v1.cache_stage_digests["translate:0"]
        (cache.entry_path(t_key)).unlink()
        call.side_effect = [
            ({"blind_translation": "translation V2"}, 11, 6),
            ({"verdict": "ALIGNED", "summary": "ok v2"}, 22, 6),
        ]
        v2, _ = run_llm_audit(
            decl, lean_file, "spec", [], cache=cache, retention=RetentionPolicy.REPLAY_ALLOWED
        )
        assert call.call_count == 4
        assert v2.cached is False


# ---------------------------------------------------------------------------
# Verification replay, digest_only, legacy & corruption rejection
# ---------------------------------------------------------------------------


def test_verify_witness_runs_verifier_live_on_every_cache_hit(tmp_path: Path) -> None:
    lean_file = tmp_path / "Verify.lean"
    lean_file.write_text(CLEAN, encoding="utf-8")
    decl = _single_decl()
    cache = ModelCache(tmp_path / "cache", retention=RetentionPolicy.REPLAY_ALLOWED)
    verifier_calls = 0

    def _ok_verifier(**kwargs):
        nonlocal verifier_calls
        verifier_calls += 1
        goal_d = canonical_digest("neg:target", namespace="goal")
        env_d = canonical_digest("env:test", namespace="env")
        pol_d = canonical_digest("pol:test", namespace="proof_policy")
        tid = "tgt_target"
        cid = "chk_verify_target"
        ev = Evidence(
            id=f"ev_verify_{verifier_calls}",
            check_id=cid,
            target_ids=[tid],
            kind=EvidenceKind.KERNEL,
            claim=Claim(kind=ClaimKind.NEGATION, statement="verified ?target", goal_digest=goal_d, subject_ids=[tid]),
            context_digest=env_d,
            verification=VerificationStatus.VERIFIED,
            proof=ProofReceipt(
                formal_target_id=tid,
                goal_digest=goal_d,
                term_type_digest=goal_d,
                environment_digest=env_d,
                policy_digest=pol_d,
                universes=[],
                axioms=["propext"],
                defeq=True,
                closed=True,
                acyclic=True,
                axioms_complete=True,
                replay_ok=True,
            ),
            detail=ProofDetail(obligation="negation"),
        )
        return CheckBatch(
            checks=[
                CheckRun(
                    check_id=cid,
                    check_kind="witness.verify",
                    target_ids=[tid],
                    layer=CheckLayer.L3_WITNESS,
                    required=True,
                    status=CheckStatus.COMPLETED,
                    execution_source=ExecutionSource.LIVE,
                    attempts=1,
                    evidence_ids=[ev.id],
                )
            ],
            evidence=[ev],
            findings=[
                FindingV2(
                    finding_id=f"fnd_verify_{verifier_calls}",
                    check_id=cid,
                    target_ids=[tid],
                    rule_id="LSG301",
                    sci_dimension=SCIDimension.SEMANTIC,
                    sci_category="S-Boundary",
                    layer=CheckLayer.L3_WITNESS,
                    claim_kind=ClaimKind.NEGATION,
                    evidence_ids=[ev.id],
                    severity=Severity.CRITICAL,
                    title="Machine-verified semantic divergence (S-Boundary)",
                    detail="verified ?target",
                )
            ],
        )

    def _legacy_bool_verifier(**kwargs):
        nonlocal verifier_calls
        verifier_calls += 1
        return True, "legacy ok without receipt", "example : False := by decide"

    def _timeout_verifier(**kwargs):
        nonlocal verifier_calls
        verifier_calls += 1
        return False, "timeout during replay", None

    responses = [
        ({"blind_translation": "successor"}, 50, 10),
        (
            {
                "verdict": "MISFORMALIZED",
                "sci_category": "S-Boundary",
                "summary": "Fails at zero.",
                "diverging_witness": {"object_description": "test point n = 0"},
            },
            80,
            20,
        ),
    ]
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=responses) as call,
    ):
        cold_v, cold_f = run_llm_audit(
            decl,
            lean_file,
            "spec",
            [],
            verify_witness=True,
            cache=cache,
            retention=RetentionPolicy.REPLAY_ALLOWED,
            verify_fn=_ok_verifier,
        )
        hot_ok_v, hot_ok_f = run_llm_audit(
            decl,
            lean_file,
            "spec",
            [],
            verify_witness=True,
            cache=cache,
            retention=RetentionPolicy.REPLAY_ALLOWED,
            verify_fn=_ok_verifier,
        )
        hot_legacy_v, hot_legacy_f = run_llm_audit(
            decl,
            lean_file,
            "spec",
            [],
            verify_witness=True,
            cache=cache,
            retention=RetentionPolicy.REPLAY_ALLOWED,
            verify_fn=_legacy_bool_verifier,
        )
        hot_fail_v, hot_fail_f = run_llm_audit(
            decl,
            lean_file,
            "spec",
            [],
            verify_witness=True,
            cache=cache,
            retention=RetentionPolicy.REPLAY_ALLOWED,
            verify_fn=_timeout_verifier,
        )

    assert call.call_count == 2  # Model NEVER re-called on hot runs
    assert verifier_calls == 4  # Verifier MUST run live on EVERY call (cold + all hot runs)
    assert cold_v.cached is False
    assert hot_ok_v.cached is True and hot_ok_v.prompt_tokens == 0
    assert hot_ok_v.historical_prompt_tokens == 130
    assert cold_f[0].rule_id == "LSG301"
    assert hot_ok_f[0].rule_id == "LSG301"
    # Legacy boolean without ProofReceipt MUST NOT certify LSG301
    assert hot_legacy_v.cached is True
    assert hot_legacy_f[0].rule_id == "LSG302"
    assert hot_legacy_f[0].machine_verified is False
    # Timeout on replay revokes LSG301 certification while keeping raw LSG302 opinion
    assert hot_fail_v.cached is True
    assert hot_fail_f[0].rule_id == "LSG302"
    assert hot_fail_f[0].machine_verified is False

    # Verify the cache file itself NEVER stores LSG301 or kernel_verified=True
    for entry_file in cache.entries_dir.glob("*.json"):
        raw_text = entry_file.read_text(encoding="utf-8")
        assert "LSG301" not in raw_text
        assert "kernel_verified" not in raw_text


def test_digest_only_never_persists_unique_sentinel(tmp_path: Path) -> None:
    sentinel = "UNIQUE_NO_PERSIST_MARKER_9F3A2C"
    lean_file = tmp_path / "Secret.lean"
    lean_file.write_text(CLEAN, encoding="utf-8")
    cache_dir = tmp_path / "cache"
    probe = _make_fake_probe(lean_file, [_single_decl()])
    responses = [
        ({"blind_translation": f"bt {sentinel}"}, 10, 5),
        (
            {
                "verdict": "MISFORMALIZED",
                "sci_category": "S-SecretTest",
                "summary": f"summary {sentinel}",
                "diverging_witness": {"object_description": f"witness {sentinel}"},
            },
            20,
            10,
        ),
    ]
    cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=cache_dir,
        inline_spec=f"spec {sentinel}",
        retention=RetentionPolicy.DIGEST_ONLY,
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=responses) as call,
    ):
        v2, _ = audit_v2_with_v1(
            AuditRequest(target=lean_file, config=cfg),
            resolve_effective_policy(command="audit", fail_on="high"),
        )
    assert call.call_count == 2
    assert not cache_dir.exists()  # digest_only must bypass cache dir creation completely
    for diag in v2.errors:
        assert sentinel not in diag.message

    # Direct ModelCache API check with DIGEST_ONLY also records content-free bypass event
    mc = ModelCache(cache_dir, retention=RetentionPolicy.DIGEST_ONLY)
    decl = _single_decl()
    req = prepare_request(
        stage=ModelStage.TRANSLATE,
        system_prompt=_BLIND_SYSTEM_PROMPT,
        user_prompt=f"prompt {sentinel}",
        decl=decl,
        spec_text=None,
        prior_findings=[],
        provider="openai",
        model="fake",
    )
    res = ModelResult(
        request_digest=req.request_digest,
        stage=ModelStage.TRANSLATE,
        source=ModelSource.LIVE,
        usage=Usage(new_input=5, new_output=5),
        validated_payload=Translation(text=f"out {sentinel}"),
    )
    assert mc.put(req, res) is None
    assert mc.get(req) is None
    assert not cache_dir.exists()
    assert sentinel not in str(mc.events)


def test_legacy_verdict_cache_rejected_by_v2_engine(source: Path, model) -> None:
    """Legacy VerdictCache stays compatible, but v2 pipeline MUST treat legacy verdicts.json as miss."""
    cache_dir = source.parent / "cache"
    decl = _single_decl()
    fp = compute_fingerprint(decl, spec_text="successor")

    VerdictCache(cache_dir).put(
        fp,
        LLMVerdict(
            ran=True,
            model="fake",
            blind_translation="stale legacy",
            verdict="ALIGNED",
            prompt_tokens=99,
            completion_tokens=11,
        ),
    )
    assert VerdictCache(cache_dir).get(fp) is not None  # Legacy API still works

    judge(model)
    probe = _make_fake_probe(source, [decl])
    cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=cache_dir,
        inline_spec="successor",
    )
    with patch("lean_faith.pipeline.extract_file_ir", return_value=probe):
        report = audit_file(source, cfg)

    assert model.call_count == 2  # Legacy verdict-only entry was NOT reused
    assert report.results[0].llm_verdict.verdict == "MISFORMALIZED"
    assert any(f.rule_id == "LSG302" for f in report.results[0].findings)


def test_use_cache_false_bypasses_cache(source: Path, model) -> None:
    cache_dir = source.parent / "cache"
    probe = _make_fake_probe(source, [_single_decl()])
    cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        use_cache=False,
        cache_dir=cache_dir,
        inline_spec="successor",
    )
    with patch("lean_faith.pipeline.extract_file_ir", return_value=probe):
        judge(model)
        audit_file(source, cfg)
        judge(model)
        audit_file(source, cfg)
    assert model.call_count == 4
    assert not (cache_dir / MODEL_CACHE_SUBDIR).exists()


def test_corrupted_tampered_and_invalid_entries_treated_as_miss(tmp_path: Path) -> None:
    cache = ModelCache(tmp_path / "cache", retention=RetentionPolicy.REPLAY_ALLOWED)
    decl = _single_decl()
    req = prepare_request(
        stage=ModelStage.JUDGE,
        system_prompt=_JUDGE_SYSTEM_PROMPT,
        user_prompt="u",
        decl=decl,
        spec_text="s",
        prior_findings=[],
        provider="openai",
        model="fake",
    )
    valid_payload = Judgement(
        verdict=ModelVerdict.MISFORMALIZED,
        summary="bad",
        sci_category="S-Err",
        missing_context=[],
    )
    valid_draft = FindingDraft(
        stable_key=canonical_digest("f1", namespace="model_finding_draft"),
        rule_id="LSG302",
        severity=Severity.HIGH,
        title="t",
        detail="d",
    )
    valid_resp = compute_response_digest(
        stage=ModelStage.JUDGE,
        validated_payload=valid_payload,
        candidates=[],
        raw_findings=[valid_draft],
        extra_fields={},
    )
    base_entry = ModelCacheEntry(
        request_digest=req.request_digest,
        prompt_digest=req.prompt_digest,
        input_digest=req.input_digest,
        protocol_digest=req.protocol_digest,
        parent_digests=[],
        stage=ModelStage.JUDGE,
        provider=req.provider,
        model=req.model,
        template_version=req.template_version,
        sample_index=0,
        requested_samples=1,
        response_digest=valid_resp,
        validated_payload=valid_payload,
        candidates=[],
        raw_findings=[valid_draft],
        historical_usage=Usage(new_input=0, new_output=0, historical_input=10, historical_output=5),
    ).model_dump(mode="json")

    ep = cache.entry_path(req.request_digest)
    ep.parent.mkdir(parents=True, exist_ok=True)

    bad_payloads = [
        "{not valid json",
        '{"a": 1, "a": 2}',  # duplicate key
        json.dumps(dict(base_entry, schema_version="1.0")),  # wrong major
        json.dumps(dict(base_entry, schema_version="3.0")),  # unknown major
        json.dumps(dict(base_entry, complete=False)),  # incomplete
        json.dumps(dict(base_entry, retention="digest_only")),  # disallowed retention
        json.dumps(dict(base_entry, decision={"exit_code": 0})),  # forbidden decision field
        json.dumps(dict(base_entry, extra_fields={"proof_receipt": {}})),  # forbidden proof receipt
        json.dumps(dict(base_entry, extra_fields={"kernel_verified": True})),  # forbidden flag
        json.dumps(dict(base_entry, response_digest="sha256:" + "0" * 64)),  # tampered digest
        json.dumps(
            dict(
                base_entry,
                raw_findings=[dict(valid_draft.model_dump(mode="json"), rule_id="LSG301")],
            )
        ),  # LSG301 forbidden in cache
        json.dumps(dict(base_entry, extra_fields={"api_key": "sk-1234567890abcdef"})),  # secret
    ]
    for raw in bad_payloads:
        ep.write_text(raw, encoding="utf-8")
        assert cache.get(req) is None, f"Should reject malformed entry: {raw[:80]}"

    # Valid NaN rejection
    ep.write_text(json.dumps(base_entry).replace('"bad"', "NaN"), encoding="utf-8")
    assert cache.get(req) is None

    # Writing forbidden extras or credentials via put_entry must refuse persistence
    bad_res = ModelResult(
        request_digest=req.request_digest,
        stage=ModelStage.JUDGE,
        source=ModelSource.LIVE,
        usage=Usage(new_input=10, new_output=5),
        validated_payload=valid_payload,
        raw_findings=[valid_draft],
    )
    assert cache.put(req, bad_res, extra_fields={"decision": {"exit_code": 1}}) is None
    assert cache.put(req, bad_res, extra_fields={"note": "api_key=sk-1234567890abcdef"}) is None


def test_a1_member_binding_wrong_snapshot_and_unmapped_rejected(tmp_path: Path) -> None:
    """Use A1 TargetRef fixtures to test fresh IDs, wrong snapshot, unmapped & ambiguous members."""
    snap_a = canonical_digest("file_v1", namespace="snapshot")
    snap_b = canonical_digest("file_v2", namespace="snapshot")
    m1 = make_declaration_ref(
        project="proj", path="Demo.lean", snapshot=snap_a, full_name="Demo.A",
        type_digest=canonical_digest("A", namespace="decl_type"),
    )
    m2 = make_declaration_ref(
        project="proj", path="Demo.lean", snapshot=snap_a, full_name="Demo.B",
        type_digest=canonical_digest("B", namespace="decl_type"),
    )
    joint = make_joint_ref(project="proj", request_ids=["r1", "r2"], members=[m1, m2], path="Demo.lean")
    binding_ok = TargetBindingContext.from_targets(joint.snapshot, [m1, m2])

    cache = ModelCache(tmp_path / "cache", retention=RetentionPolicy.REPLAY_ALLOWED)
    decl = _single_decl("Demo.A; Demo.B")
    req = prepare_request(
        stage=ModelStage.JUDGE,
        system_prompt=_JUDGE_SYSTEM_PROMPT,
        user_prompt="joint prompt",
        decl=decl,
        spec_text="joint spec",
        prior_findings=[],
        provider="openai",
        model="fake",
        target_snapshot=joint.snapshot,
        member_stable_keys=[m1.stable_key, m2.stable_key],
    )
    orig_cand = Candidate(
        candidate_id="cand_run1_old",
        source_evidence_id="ev_run1_old",
        member_id=m2.target_id,
        snapshot=m2.snapshot,
        expected_type_digest=m2.type_digest,
        assignments=[Binding(binder_index=0, term="0")],
        proof_text="example : False := by decide",
    )
    live_res = ModelResult(
        request_digest=req.request_digest,
        stage=ModelStage.JUDGE,
        source=ModelSource.LIVE,
        usage=Usage(new_input=100, new_output=25),
        validated_payload=Judgement(
            verdict=ModelVerdict.MISFORMALIZED,
            summary="member B fails",
            sci_category="I-NatSub",
        ),
        candidates=[orig_cand],
    )
    assert cache.put(req, live_res, binding=binding_ok) is not None

    # Valid replay allocates fresh candidate_id & source_evidence_id and re-maps member_id
    hit = cache.get(req, binding=binding_ok, source_evidence_id="ev_run2_fresh")
    assert hit is not None
    assert hit.source == ModelSource.CACHE
    assert hit.usage.new_input == 0 and hit.usage.historical_input == 100
    assert hit.candidates[0].candidate_id != "cand_run1_old"
    assert hit.candidates[0].source_evidence_id == "ev_run2_fresh"
    assert hit.candidates[0].member_id == m2.target_id

    # Wrong snapshot MUST be rejected as cache miss
    m2_stale = make_declaration_ref(
        project="proj", path="Demo.lean", snapshot=snap_b, full_name="Demo.B",
        type_digest=canonical_digest("B", namespace="decl_type"),
    )
    assert cache.get(req, binding=TargetBindingContext.from_targets(joint.snapshot, [m1, m2_stale])) is None

    # Unmapped member (m2 missing) MUST be rejected as cache miss
    assert cache.get(req, binding=TargetBindingContext.from_targets(joint.snapshot, [m1])) is None

    # Ambiguous member (two distinct targets sharing stable_key) MUST be rejected as cache miss
    m2_dup = m2.model_copy(update={"target_id": m2.target_id + "_dup"})
    assert cache.get(req, binding=TargetBindingContext.from_targets(joint.snapshot, [m1, m2, m2_dup])) is None

    # Unmappable member during put MUST bypass persistence safely
    bad_cand = orig_cand.model_copy(update={"member_id": "tgt_unknown"})
    bad_live = live_res.model_copy(update={"candidates": [bad_cand]})
    assert cache.put(req, bad_live, binding=binding_ok) is None


def test_concurrent_get_or_generate_and_writes(tmp_path: Path) -> None:
    cache = ModelCache(tmp_path / "cache", retention=RetentionPolicy.REPLAY_ALLOWED)
    decl = _single_decl()

    # 1. Concurrent writes to distinct keys — every key must be readable afterwards
    def _write_one(idx: int) -> str:
        req = prepare_request(
            stage=ModelStage.TRANSLATE,
            system_prompt=_BLIND_SYSTEM_PROMPT,
            user_prompt=f"distinct prompt {idx}",
            decl=decl,
            spec_text=None,
            prior_findings=[],
            provider="openai",
            model="fake",
        )
        res = get_or_generate(
            req,
            lambda r, i=idx: ModelResult(
                request_digest=r.request_digest,
                stage=ModelStage.TRANSLATE,
                source=ModelSource.LIVE,
                usage=Usage(new_input=10 + i, new_output=5),
                validated_payload=Translation(text=f"translation {i}"),
            ),
            cache=cache,
            retention=RetentionPolicy.REPLAY_ALLOWED,
        )
        assert res.source == ModelSource.LIVE
        return req.request_digest

    with ThreadPoolExecutor(max_workers=8) as pool:
        digests = list(pool.map(_write_one, range(24)))

    assert len(set(digests)) == 24
    for i, d in enumerate(digests):
        req = prepare_request(
            stage=ModelStage.TRANSLATE,
            system_prompt=_BLIND_SYSTEM_PROMPT,
            user_prompt=f"distinct prompt {i}",
            decl=decl,
            spec_text=None,
            prior_findings=[],
            provider="openai",
            model="fake",
        )
        assert d == req.request_digest
        loaded = cache.get(req)
        assert loaded is not None
        assert isinstance(loaded.validated_payload, Translation)
        assert loaded.validated_payload.text == f"translation {i}"

    # No stray atomic temp files remain
    assert list(cache.entries_dir.glob("*.tmp")) == []

    # 2. Racing threads on the same key — serialized cleanly, generator called once
    same_req = prepare_request(
        stage=ModelStage.TRANSLATE,
        system_prompt=_BLIND_SYSTEM_PROMPT,
        user_prompt="shared race prompt",
        decl=decl,
        spec_text=None,
        prior_findings=[],
        provider="openai",
        model="fake",
    )
    gen_lock = threading.Lock()
    gen_calls = 0

    def _gen(r: ModelRequest) -> ModelResult:
        nonlocal gen_calls
        with gen_lock:
            gen_calls += 1
        return ModelResult(
            request_digest=r.request_digest,
            stage=ModelStage.TRANSLATE,
            source=ModelSource.LIVE,
            usage=Usage(new_input=42, new_output=7),
            validated_payload=Translation(text="shared result"),
        )

    with ThreadPoolExecutor(max_workers=8) as pool:
        results = list(
            pool.map(
                lambda _: get_or_generate(
                    same_req, _gen, cache=cache, retention=RetentionPolicy.REPLAY_ALLOWED
                ),
                range(16),
            )
        )

    assert gen_calls == 1
    assert sum(1 for r in results if r.source == ModelSource.LIVE) == 1
    assert sum(1 for r in results if r.source == ModelSource.CACHE) == 15
    assert all(r.usage.new_input == 0 for r in results if r.source == ModelSource.CACHE)
    assert all(r.usage.historical_input == 42 for r in results if r.source == ModelSource.CACHE)


# ---------------------------------------------------------------------------
# B2 acceptance fix: unified fail-closed retention across canonical entries
# ---------------------------------------------------------------------------


def _sentinel_responses(marker: str, count: int = 12):
    out = []
    for i in range(count):
        out.append(({"blind_translation": f"bt_{marker}_{i}"}, 10, 5))
        out.append(({"verdict": "ALIGNED", "summary": f"ok_{marker}"}, 20, 5))
    return out


def _assert_no_marker_in_diagnostics(v2_report, marker: str) -> None:
    for diag in v2_report.errors:
        assert marker not in diag.message
    for chk in v2_report.checks:
        for reason in chk.reasons:
            assert marker not in reason


def _assert_no_marker_on_disk(cache_dir: Path, marker: str) -> None:
    if not cache_dir.exists():
        return
    for path in cache_dir.rglob("*"):
        if path.is_file():
            assert marker not in path.read_text(encoding="utf-8", errors="ignore")


def _llm_checks(v2_report) -> list[CheckRun]:
    return [c for c in v2_report.checks if c.check_kind == "llm.audit"]


def test_default_retention_is_digest_only_single_decl(tmp_path: Path) -> None:
    lean_file = tmp_path / "Single.lean"
    lean_file.write_text(CLEAN, encoding="utf-8")
    cache_dir = tmp_path / "cache"
    marker = "B2_SINGLE_SECRET_MARKER_9182"
    probe = _make_fake_probe(lean_file, [_single_decl()])
    policy = resolve_effective_policy(command="audit", fail_on="high")

    default_cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=cache_dir,
        inline_spec=f"spec {marker}",
    )
    replay_cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=cache_dir,
        inline_spec=f"spec {marker}",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    digest_cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=cache_dir,
        inline_spec=f"spec {marker}",
        retention=RetentionPolicy.DIGEST_ONLY,
    )
    no_cache_cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        use_cache=False,
        cache_dir=cache_dir,
        inline_spec=f"spec {marker}",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )

    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses(marker)) as call,
    ):
        # 1. Default (retention omitted): fail-closed digest_only, zero files, live both runs
        r1, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=default_cfg), policy)
        r2, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=default_cfg), policy)
        assert call.call_count == 4
        assert r1.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert r2.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert not cache_dir.exists()
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(r1))
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(r2))
        _assert_no_marker_in_diagnostics(r1, marker)
        _assert_no_marker_in_diagnostics(r2, marker)

        # 2. Explicit REPLAY_ALLOWED + use_cache=True: cold writes marker, hot hits CACHE
        r_cold, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=replay_cfg), policy)
        assert call.call_count == 6
        assert r_cold.provenance.retention == RetentionPolicy.REPLAY_ALLOWED
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(r_cold))
        v2_files = list((cache_dir / MODEL_CACHE_SUBDIR).glob("*.json"))
        assert v2_files
        assert any(marker in f.read_text(encoding="utf-8") for f in v2_files)

        r_hot, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=replay_cfg), policy)
        assert call.call_count == 6
        assert r_hot.provenance.retention == RetentionPolicy.REPLAY_ALLOWED
        assert all(c.execution_source == ExecutionSource.CACHE for c in _llm_checks(r_hot))

        # 3. Existing REPLAY_ALLOWED cache MUST be bypassed by DIGEST_ONLY, default, and use_cache=False
        before_files = sorted(p.name for p in (cache_dir / MODEL_CACHE_SUBDIR).glob("*.json"))
        r_dig, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=digest_cfg), policy)
        assert call.call_count == 8
        assert r_dig.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(r_dig))
        _assert_no_marker_in_diagnostics(r_dig, marker)

        r_def_after, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=default_cfg), policy)
        assert call.call_count == 10
        assert r_def_after.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(r_def_after))
        _assert_no_marker_in_diagnostics(r_def_after, marker)

        r_nc, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=no_cache_cfg), policy)
        assert call.call_count == 12
        assert r_nc.provenance.retention == RetentionPolicy.REPLAY_ALLOWED
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(r_nc))
        after_files = sorted(p.name for p in (cache_dir / MODEL_CACHE_SUBDIR).glob("*.json"))
        assert after_files == before_files


def test_default_retention_is_digest_only_joint_roots_and_directory(tmp_path: Path) -> None:
    # Joint roots
    joint_file = tmp_path / "JointRet.lean"
    joint_file.write_text(MULTI_LEAN, encoding="utf-8")
    j_decls = [
        _single_decl("rootA", "\u2200 (n : Nat), n \u2264 n"),
        _single_decl("rootB", "\u2200 (n : Nat), n < n + 1"),
    ]
    j_probe = _make_fake_probe(joint_file, j_decls)
    j_cache = tmp_path / "j_cache"
    j_marker = "B2_JOINT_SECRET_MARKER_3344"
    policy = resolve_effective_policy(command="audit", fail_on="high")

    j_def = AuditConfig(
        roots=["rootA", "rootB"],
        run_llm=True,
        run_probes=False,
        cache_dir=j_cache,
        inline_spec=f"spec {j_marker}",
    )
    j_rep = AuditConfig(
        roots=["rootA", "rootB"],
        run_llm=True,
        run_probes=False,
        cache_dir=j_cache,
        inline_spec=f"spec {j_marker}",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    j_dig = AuditConfig(
        roots=["rootA", "rootB"],
        run_llm=True,
        run_probes=False,
        cache_dir=j_cache,
        inline_spec=f"spec {j_marker}",
        retention=RetentionPolicy.DIGEST_ONLY,
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=j_probe),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses(j_marker)) as call,
    ):
        d1, _ = audit_v2_with_v1(AuditRequest(target=joint_file, config=j_def), policy)
        d2, _ = audit_v2_with_v1(AuditRequest(target=joint_file, config=j_def), policy)
        assert call.call_count == 4
        assert d1.provenance.retention == d2.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert not j_cache.exists()
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(d1))
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(d2))
        _assert_no_marker_in_diagnostics(d1, j_marker)

        rc, _ = audit_v2_with_v1(AuditRequest(target=joint_file, config=j_rep), policy)
        rh, _ = audit_v2_with_v1(AuditRequest(target=joint_file, config=j_rep), policy)
        assert call.call_count == 6
        assert rc.provenance.retention == rh.provenance.retention == RetentionPolicy.REPLAY_ALLOWED
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(rc))
        assert all(c.execution_source == ExecutionSource.CACHE for c in _llm_checks(rh))

        rb, _ = audit_v2_with_v1(AuditRequest(target=joint_file, config=j_dig), policy)
        assert call.call_count == 8
        assert rb.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(rb))
        _assert_no_marker_in_diagnostics(rb, j_marker)

    # Directory
    dir_root = tmp_path / "proj_dir"
    dir_root.mkdir()
    f_a = dir_root / "A.lean"
    f_a.write_text(CLEAN, encoding="utf-8")
    d_probe = _make_fake_probe(f_a, [_single_decl("dirTarget")])
    d_cache = tmp_path / "d_cache"
    d_marker = "B2_DIR_SECRET_MARKER_5566"

    def _fake_batch(files, **kwargs):
        return {Path(f).resolve(): d_probe for f in files}

    dir_def = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=d_cache,
        inline_spec=f"spec {d_marker}",
    )
    dir_rep = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=d_cache,
        inline_spec=f"spec {d_marker}",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    dir_dig = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=d_cache,
        inline_spec=f"spec {d_marker}",
        retention=RetentionPolicy.DIGEST_ONLY,
    )
    with (
        patch("lean_faith.pipeline.extract_files_batch", side_effect=_fake_batch),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses(d_marker)) as call,
    ):
        a1, _ = audit_v2_with_v1(AuditRequest(target=dir_root, config=dir_def), policy)
        a2, _ = audit_v2_with_v1(AuditRequest(target=dir_root, config=dir_def), policy)
        assert call.call_count == 4
        assert a1.provenance.retention == a2.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert not d_cache.exists()
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(a1))
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(a2))
        _assert_no_marker_in_diagnostics(a1, d_marker)

        ac, _ = audit_v2_with_v1(AuditRequest(target=dir_root, config=dir_rep), policy)
        ah, _ = audit_v2_with_v1(AuditRequest(target=dir_root, config=dir_rep), policy)
        assert call.call_count == 6
        assert ac.provenance.retention == ah.provenance.retention == RetentionPolicy.REPLAY_ALLOWED
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(ac))
        assert all(c.execution_source == ExecutionSource.CACHE for c in _llm_checks(ah))

        ab, _ = audit_v2_with_v1(AuditRequest(target=dir_root, config=dir_dig), policy)
        assert call.call_count == 8
        assert ab.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(ab))
        _assert_no_marker_in_diagnostics(ab, d_marker)


@pytest.mark.slow
def test_default_retention_is_digest_only_diff_entry(tmp_path: Path) -> None:
    import subprocess

    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init"], cwd=repo, check=True, capture_output=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=repo, check=True, capture_output=True)
    subprocess.run(["git", "config", "user.name", "Tester"], cwd=repo, check=True, capture_output=True)

    lean_file = repo / "DiffTarget.lean"
    lean_file.write_text("theorem diffThm (n : Nat) : n \u2264 n := Nat.le_refl n\n", encoding="utf-8")
    subprocess.run(["git", "add", "DiffTarget.lean"], cwd=repo, check=True, capture_output=True)
    subprocess.run(["git", "commit", "-m", "base"], cwd=repo, check=True, capture_output=True)
    lean_file.write_text("theorem diffThm (n : Nat) : n < n + 1 := Nat.lt_succ_self n\n", encoding="utf-8")
    subprocess.run(["git", "add", "DiffTarget.lean"], cwd=repo, check=True, capture_output=True)
    subprocess.run(["git", "commit", "-m", "head"], cwd=repo, check=True, capture_output=True)

    diff_cache = tmp_path / "diff_cache"
    marker = "B2_DIFF_SECRET_MARKER_7788"
    policy = resolve_effective_policy(command="diff", fail_on="high")

    def _fake_batch(files, **kwargs):
        out = {}
        for f in files:
            p = Path(f).resolve()
            content = p.read_text(encoding="utf-8")
            ptype = "\u2200 (n : Nat), n < n + 1" if "n + 1" in content else "\u2200 (n : Nat), n \u2264 n"
            out[p] = _make_fake_probe(p, [_single_decl("diffThm", ptype)])
        return out

    cfg_def = AuditConfig(
        run_llm=True,
        run_probes=False,
        check_diff_equiv=False,
        cache_dir=diff_cache,
        inline_spec=f"spec {marker}",
    )
    cfg_rep = AuditConfig(
        run_llm=True,
        run_probes=False,
        check_diff_equiv=False,
        cache_dir=diff_cache,
        inline_spec=f"spec {marker}",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    cfg_dig = AuditConfig(
        run_llm=True,
        run_probes=False,
        check_diff_equiv=False,
        cache_dir=diff_cache,
        inline_spec=f"spec {marker}",
        retention=RetentionPolicy.DIGEST_ONLY,
    )

    with (
        patch("lean_faith.git_diff.extract_files_batch", side_effect=_fake_batch),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses(marker)) as call,
    ):
        d1, _ = audit_v2_with_v1(AuditRequest(target=repo, mode="diff", git_base="HEAD~1", config=cfg_def), policy)
        d2, _ = audit_v2_with_v1(AuditRequest(target=repo, mode="diff", git_base="HEAD~1", config=cfg_def), policy)
        assert call.call_count == 4
        assert d1.provenance.retention == d2.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert not (diff_cache / MODEL_CACHE_SUBDIR).exists()
        assert not (diff_cache / "verdicts.json").exists()
        _assert_no_marker_on_disk(diff_cache, marker)
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(d1))
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(d2))
        _assert_no_marker_in_diagnostics(d1, marker)

        dc, _ = audit_v2_with_v1(AuditRequest(target=repo, mode="diff", git_base="HEAD~1", config=cfg_rep), policy)
        dh, _ = audit_v2_with_v1(AuditRequest(target=repo, mode="diff", git_base="HEAD~1", config=cfg_rep), policy)
        assert call.call_count == 6
        assert dc.provenance.retention == dh.provenance.retention == RetentionPolicy.REPLAY_ALLOWED
        assert not (diff_cache / "verdicts.json").exists()
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(dc))
        assert all(c.execution_source == ExecutionSource.CACHE for c in _llm_checks(dh))

        db, _ = audit_v2_with_v1(AuditRequest(target=repo, mode="diff", git_base="HEAD~1", config=cfg_dig), policy)
        assert call.call_count == 8
        assert db.provenance.retention == RetentionPolicy.DIGEST_ONLY
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(db))
        _assert_no_marker_in_diagnostics(db, marker)


def test_incomplete_probe_does_not_cache_under_replay_allowed(tmp_path: Path) -> None:
    lean_file = tmp_path / "Incomplete.lean"
    lean_file.write_text(CLEAN, encoding="utf-8")
    cache_dir = tmp_path / "inc_cache"
    probe = _make_fake_probe(lean_file, [_single_decl()])
    policy = resolve_effective_policy(command="audit", fail_on="high")

    def _incomplete_probes(file_path: Path, decls: list[DeclIR], **kwargs):
        return {
            d.declName: (
                DynamicProbeSummary(
                    ran=True,
                    probe_status="incomplete",
                    incomplete_probes=["plausible"],
                    incomplete_reasons=["timed out"],
                ),
                [],
            )
            for d in decls
        }

    cfg = AuditConfig(
        run_llm=True,
        run_probes=True,
        cache_dir=cache_dir,
        inline_spec="spec",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.pipeline.run_dynamic_probes_batch", side_effect=_incomplete_probes),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("INC", count=4)) as call,
    ):
        r1, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg), policy)
        r2, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg), policy)
    assert call.call_count == 4
    assert not list((cache_dir / MODEL_CACHE_SUBDIR).glob("*.json"))
    assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(r1))
    assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(r2))


def test_direct_cache_and_auditor_defaults_fail_closed(tmp_path: Path) -> None:
    cache_dir = tmp_path / "direct_cache"
    lean_file = tmp_path / "Direct.lean"
    lean_file.write_text(CLEAN, encoding="utf-8")
    decl = _single_decl()

    # ModelCache default is DIGEST_ONLY
    mc_default = ModelCache(cache_dir)
    assert mc_default.retention == RetentionPolicy.DIGEST_ONLY
    req = prepare_request(
        stage=ModelStage.TRANSLATE,
        system_prompt=_BLIND_SYSTEM_PROMPT,
        user_prompt="secret prompt",
        decl=decl,
        spec_text=None,
        prior_findings=[],
        provider="openai",
        model="fake",
    )
    live_res = ModelResult(
        request_digest=req.request_digest,
        stage=ModelStage.TRANSLATE,
        source=ModelSource.LIVE,
        usage=Usage(new_input=5, new_output=2),
        validated_payload=Translation(text="secret translation"),
    )
    assert mc_default.put(req, live_res) is None
    assert mc_default.put(req, live_res, retention=RetentionPolicy.REPLAY_ALLOWED) is None
    assert not cache_dir.exists()

    # get_or_generate default is DIGEST_ONLY even when passed a REPLAY_ALLOWED cache
    mc_replay = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    r_gog = get_or_generate(req, lambda _: live_res, cache=mc_replay)
    assert r_gog.source == ModelSource.LIVE
    assert not cache_dir.exists()

    # run_llm_audit default is DIGEST_ONLY even when passed a REPLAY_ALLOWED cache
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("DIRECT", count=4)) as call,
    ):
        v1, _ = run_llm_audit(decl, lean_file, "spec", [], cache=mc_replay)
        v2, _ = run_llm_audit(decl, lean_file, "spec", [], cache=mc_replay)
    assert call.call_count == 4
    assert v1.cached is False and v2.cached is False
    assert not cache_dir.exists()


# ---------------------------------------------------------------------------
# B2/A2 handoff fixes: joint-root suppressions, incomplete bypass, partial usage
# ---------------------------------------------------------------------------


def test_joint_roots_suppression_parity_and_raw_l3_prior(tmp_path: Path) -> None:
    from lean_faith.audit_result import DispositionAction

    lean_file = tmp_path / "SupJoint.lean"
    lean_file.write_text(
        "-- lean-faith: ignore LSG001, LSG201\n"
        "theorem partA (n : Nat) : n \u2264 n := Nat.le_refl n\n\n"
        "theorem partB (n : Nat) : n < n + 1 := Nat.lt_succ_self n\n",
        encoding="utf-8",
    )
    decls = [
        _single_decl("partA", "\u2200 (n : Nat), n \u2264 n"),
        _single_decl("partB", "\u2200 (n : Nat), n < n + 1"),
    ]
    probe = _make_fake_probe(lean_file, decls)

    def _fake_static(decl: DeclIR, **kwargs) -> list[Finding]:
        return [
            Finding(
                rule_id="LSG001",
                layer="L1-static",
                severity=Severity.HIGH,
                sci_dimension=SCIDimension.SEMANTIC,
                sci_category="S-Test",
                title=f"Static LSG001 for {decl.declName}",
                detail=f"detail {decl.declName}",
            )
        ]

    def _fake_probes(file_path: Path, decls: list[DeclIR], **kwargs):
        return {
            d.declName: (
                DynamicProbeSummary(ran=True, probe_status="complete"),
                [
                    Finding(
                        rule_id="LSG201",
                        layer="L2-probe",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-ProbeTest",
                        title=f"Probe LSG201 for {d.declName}",
                        detail=f"probe detail {d.declName}",
                    )
                ],
            )
            for d in decls
        }

    def _run_mode(*, strict: bool, ignore_inline: bool, run_probes: bool):
        captured_prior: list[list[Finding]] = []

        def _fake_l3(*, prior_findings, **kwargs):
            captured_prior.append(list(prior_findings))
            return (
                LLMVerdict(
                    ran=True,
                    cached=False,
                    model="fake",
                    verdict="MISFORMALIZED",
                    sci_category="S-Test",
                    summary="joint mismatch",
                    prompt_tokens=10,
                    completion_tokens=5,
                ),
                [
                    Finding(
                        rule_id="LSG001",
                        layer="L3-llm",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-Test",
                        title="Joint L3 LSG001",
                        detail="joint l3 detail",
                    ),
                    Finding(
                        rule_id="LSG302",
                        layer="L3-llm",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-Test",
                        title="Joint L3 LSG302",
                        detail="joint l3 witness detail",
                    ),
                ],
            )

        cfg = AuditConfig(
            roots=["partA", "partB"],
            run_probes=run_probes,
            run_llm=True,
            inline_spec="both parts hold",
            strict=strict,
            ignore_inline_suppressions=ignore_inline,
        )
        with (
            patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
            patch("lean_faith.joint_roots.evaluate_static_rules", side_effect=_fake_static),
            patch("lean_faith.joint_roots.run_dynamic_probes_batch", side_effect=_fake_probes),
            patch("lean_faith.pipeline._run_l3_with_cache", side_effect=_fake_l3),
        ):
            v2, v1 = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg))
        return v2, v1, captured_prior[0]

    def _active_titles_v2(v2_rep) -> set[str]:
        sup_ids = {
            d.finding_id
            for d in v2_rep.decision.dispositions
            if d.action == DispositionAction.SUPPRESS
        }
        return {f.title for f in v2_rep.findings if f.finding_id not in sup_ids}

    # 1. Default mode: L1/L2/L3, only partA suppressed, partB & L3 kept, L3 prior unsuppressed
    v2_def, v1_def, prior_def = _run_mode(strict=False, ignore_inline=False, run_probes=True)
    assert {f.title for f in prior_def} == {
        "Static LSG001 for partA",
        "Static LSG001 for partB",
        "Probe LSG201 for partA",
        "Probe LSG201 for partB",
    }
    expected_def_titles = {
        "Static LSG001 for partB",
        "Probe LSG201 for partB",
        "Joint L3 LSG001",
        "Joint L3 LSG302",
    }
    assert {f.title for f in v1_def.results[0].findings} == expected_def_titles
    assert _active_titles_v2(v2_def) == expected_def_titles
    assert any(d.action == DispositionAction.SUPPRESS for d in v2_def.decision.dispositions)

    # 2. strict=True: neither v1 nor v2 suppresses; DENY_SUPPRESSION recorded in v2; L3 prior unsuppressed
    v2_st, v1_st, prior_st = _run_mode(strict=True, ignore_inline=False, run_probes=False)
    assert {f.title for f in prior_st} == {
        "Static LSG001 for partA",
        "Static LSG001 for partB",
    }
    expected_all_l1 = {
        "Static LSG001 for partA",
        "Static LSG001 for partB",
        "Joint L3 LSG001",
        "Joint L3 LSG302",
    }
    assert {f.title for f in v1_st.results[0].findings} == expected_all_l1
    assert _active_titles_v2(v2_st) == expected_all_l1
    denied = [d for d in v2_st.decision.dispositions if d.action == DispositionAction.DENY_SUPPRESSION]
    assert denied
    assert any("strict" in d.reason.lower() for d in denied)

    # 3. ignore_inline_suppressions=True: neither v1 nor v2 suppresses A; no SUPPRESS/DENY_SUPPRESSION
    v2_ign, v1_ign, prior_ign = _run_mode(strict=False, ignore_inline=True, run_probes=False)
    assert {f.title for f in prior_ign} == {
        "Static LSG001 for partA",
        "Static LSG001 for partB",
    }
    assert {f.title for f in v1_ign.results[0].findings} == expected_all_l1
    assert _active_titles_v2(v2_ign) == expected_all_l1
    assert not [
        d for d in v2_ign.decision.dispositions
        if d.action in (DispositionAction.SUPPRESS, DispositionAction.DENY_SUPPRESSION)
    ]


def test_incomplete_extraction_snapshot_and_missing_member_bypass_cache(tmp_path: Path) -> None:
    lean_file = tmp_path / "IncJoint.lean"
    lean_file.write_text(MULTI_LEAN, encoding="utf-8")
    decls = [
        _single_decl("rootA", "\u2200 (n : Nat), n \u2264 n"),
        _single_decl("rootB", "\u2200 (n : Nat), n < n + 1"),
    ]
    good_probe = _make_fake_probe(lean_file, decls)
    bad_ok_probe = good_probe.model_copy(update={"ok": False, "error": "partial elaborate failure"})
    missed_probe = good_probe.model_copy(update={"missedSourceDecls": ["unextracted"]})
    policy = resolve_effective_policy(command="audit", fail_on="high")

    # Single-decl: seed valid cache, then incomplete extraction/snapshot MUST NOT read or write
    s_cache = tmp_path / "s_cache"
    s_cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=s_cache,
        inline_spec="spec",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=good_probe),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("SINC", count=8)) as call,
    ):
        s_cold, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=s_cfg), policy)
        assert call.call_count == 4  # 2 decls x 2 calls
        s_hot, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=s_cfg), policy)
        assert call.call_count == 4
        assert all(c.execution_source == ExecutionSource.CACHE for c in _llm_checks(s_hot))

    s_empty_cache = tmp_path / "s_empty_cache"
    s_empty_cfg = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=s_empty_cache,
        inline_spec="spec",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    for bad_probe in (bad_ok_probe, missed_probe):
        with (
            patch("lean_faith.pipeline.extract_file_ir", return_value=bad_probe),
            patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
            patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("SBAD", count=6)) as call,
        ):
            r_no_read, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=s_cfg), policy)
            assert call.call_count == 4  # MUST NOT hit existing cache
            assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(r_no_read))

        with (
            patch("lean_faith.pipeline.extract_file_ir", return_value=bad_probe),
            patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
            patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("SBADW", count=6)) as call,
        ):
            audit_v2_with_v1(AuditRequest(target=lean_file, config=s_empty_cfg), policy)
            assert call.call_count == 4
            assert not s_empty_cache.exists()  # MUST NOT write reusable cache

    # Joint-root: probe.ok=False with decls, missedSourceDecls, missing member, incomplete snapshot
    j_cache = tmp_path / "j_cache"
    j_cfg = AuditConfig(
        roots=["rootA", "rootB"],
        run_llm=True,
        run_probes=False,
        cache_dir=j_cache,
        inline_spec="joint spec",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=good_probe),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("JOK", count=4)) as call,
    ):
        audit_v2_with_v1(AuditRequest(target=lean_file, config=j_cfg), policy)
        assert call.call_count == 2
        j_hot, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=j_cfg), policy)
        assert call.call_count == 2
        assert all(c.execution_source == ExecutionSource.CACHE for c in _llm_checks(j_hot))

    for bad_probe in (bad_ok_probe, missed_probe):
        with (
            patch("lean_faith.pipeline.extract_file_ir", return_value=bad_probe),
            patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
            patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("JBAD", count=4)) as call,
        ):
            j_res, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=j_cfg), policy)
            assert call.call_count == 2  # MUST NOT read existing joint cache
            assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(j_res))

        j_empty = tmp_path / f"j_empty_{'ok' if bad_probe is bad_ok_probe else 'missed'}"
        j_empty_cfg = AuditConfig(
            roots=["rootA", "rootB"],
            run_llm=True,
            run_probes=False,
            cache_dir=j_empty,
            inline_spec="joint spec",
            retention=RetentionPolicy.REPLAY_ALLOWED,
        )
        with (
            patch("lean_faith.pipeline.extract_file_ir", return_value=bad_probe),
            patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
            patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("JBADW", count=4)) as call,
        ):
            audit_v2_with_v1(AuditRequest(target=lean_file, config=j_empty_cfg), policy)
            assert call.call_count == 2
            assert not j_empty.exists()  # MUST NOT write reusable joint cache

    # Missing member root
    j_miss_cache = tmp_path / "j_miss_cache"
    j_miss_cfg = AuditConfig(
        roots=["rootA", "missingRoot"],
        run_llm=True,
        run_probes=False,
        cache_dir=j_miss_cache,
        inline_spec="joint spec",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=good_probe),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("JMISS", count=4)) as call,
    ):
        j_m1, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=j_miss_cfg), policy)
        j_m2, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=j_miss_cfg), policy)
        assert call.call_count == 4
        assert not j_miss_cache.exists()
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(j_m1))
        assert all(c.execution_source == ExecutionSource.LIVE for c in _llm_checks(j_m2))

    # Incomplete snapshot (snap_ok=False)
    j_snap_cache = tmp_path / "j_snap_cache"
    j_snap_cfg = AuditConfig(
        roots=["rootA", "rootB"],
        run_llm=True,
        run_probes=False,
        cache_dir=j_snap_cache,
        inline_spec="joint spec",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    fake_snap = canonical_digest("incomplete-snap", namespace="snapshot")
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=good_probe),
        patch("lean_faith.pipeline._file_snapshot_digest", return_value=(fake_snap, False)),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_sentinel_responses("JSNAP", count=4)) as call,
    ):
        audit_v2_with_v1(AuditRequest(target=lean_file, config=j_snap_cfg), policy)
        audit_v2_with_v1(AuditRequest(target=lean_file, config=j_snap_cfg), policy)
        assert call.call_count == 4
        assert not j_snap_cache.exists()


def test_partial_cache_hit_usage_in_v2_and_unknown_stays_none(tmp_path: Path) -> None:
    from lean_faith.pipeline import _llm_result_to_check_batch

    ctx = canonical_digest("ctx", namespace="check_ctx")

    # 1. Direct _llm_result_to_check_batch normal + error branches preserve historical usage on partial hit
    partial_ok = LLMVerdict(
        ran=True,
        cached=False,
        model="fake",
        verdict="ALIGNED",
        summary="ok",
        prompt_tokens=120,
        completion_tokens=30,
        historical_prompt_tokens=500,
        historical_completion_tokens=80,
    )
    b_ok = _llm_result_to_check_batch(
        check_id="chk_ok",
        target_id="tgt_1",
        verdict=partial_ok,
        findings=[],
        context_digest=ctx,
        required=True,
        cached=False,
    )
    u_ok = b_ok.checks[0].usage
    assert u_ok is not None
    assert u_ok.new_input == 120 and u_ok.new_output == 30
    assert u_ok.historical_input == 500 and u_ok.historical_output == 80

    partial_err = partial_ok.model_copy(update={"verdict": "INVALID_VERDICT"})
    b_err = _llm_result_to_check_batch(
        check_id="chk_err",
        target_id="tgt_1",
        verdict=partial_err,
        findings=[],
        context_digest=ctx,
        required=True,
        cached=False,
    )
    u_err = b_err.checks[0].usage
    assert b_err.checks[0].status == CheckStatus.ERROR
    assert u_err is not None
    assert u_err.new_input == 120 and u_err.new_output == 30
    assert u_err.historical_input == 500 and u_err.historical_output == 80

    unknown_hist = LLMVerdict(
        ran=True,
        cached=False,
        model="fake",
        verdict="ALIGNED",
        summary="ok",
        prompt_tokens=120,
        completion_tokens=30,
    )
    b_unk = _llm_result_to_check_batch(
        check_id="chk_unk",
        target_id="tgt_1",
        verdict=unknown_hist,
        findings=[],
        context_digest=ctx,
        required=True,
        cached=False,
    )
    u_unk = b_unk.checks[0].usage
    assert u_unk is not None
    assert u_unk.new_input == 120 and u_unk.new_output == 30
    assert u_unk.historical_input is None and u_unk.historical_output is None

    # 2. Real translate hit + judge miss through audit_v2_with_v1
    lean_file = tmp_path / "PartialUsage.lean"
    lean_file.write_text(CLEAN, encoding="utf-8")
    cache_dir = tmp_path / "partial_cache"
    probe = _make_fake_probe(lean_file, [_single_decl()])
    policy = resolve_effective_policy(command="audit", fail_on="high")

    cfg_v1 = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=cache_dir,
        inline_spec="spec v1",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    cfg_v2 = AuditConfig(
        run_llm=True,
        run_probes=False,
        cache_dir=cache_dir,
        inline_spec="spec v2",
        retention=RetentionPolicy.REPLAY_ALLOWED,
    )
    responses = [
        ({"blind_translation": "successor"}, 100, 20),
        ({"verdict": "ALIGNED", "summary": "v1 ok"}, 200, 40),
        ({"verdict": "ALIGNED", "summary": "v2 ok"}, 250, 50),
    ]
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=responses) as call,
    ):
        r1, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg_v1), policy)
        r2, _ = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg_v2), policy)

    assert call.call_count == 3  # translate hit cache, only judge called live
    chk1 = _llm_checks(r1)[0]
    chk2 = _llm_checks(r2)[0]
    assert chk1.usage is not None
    assert chk1.usage.new_input == 300 and chk1.usage.new_output == 60
    assert chk1.usage.historical_input is None and chk1.usage.historical_output is None
    assert chk2.execution_source == ExecutionSource.LIVE
    assert chk2.usage is not None
    assert chk2.usage.new_input == 250 and chk2.usage.new_output == 50
    assert chk2.usage.historical_input == 100 and chk2.usage.historical_output == 20

    # 3. Cached translate entry written by one ModelCache and read by a NEW instance stays None (not 0)
    unk_cache = tmp_path / "unk_hist_cache"
    mc_writer = ModelCache(unk_cache, retention=RetentionPolicy.REPLAY_ALLOWED)
    decl = _single_decl()
    t_user = _build_blind_user_prompt(decl, [], True)
    t_req = prepare_request(
        stage=ModelStage.TRANSLATE,
        system_prompt=_BLIND_SYSTEM_PROMPT,
        user_prompt=t_user,
        decl=decl,
        spec_text=None,
        prior_findings=[],
        provider="openai",
        model="gpt-5.4-mini",
    )
    t_live = ModelResult(
        request_digest=t_req.request_digest,
        stage=ModelStage.TRANSLATE,
        source=ModelSource.LIVE,
        usage=Usage(new_input=None, new_output=None),
        validated_payload=Translation(text="cached unknown usage"),
    )
    assert mc_writer.put(t_req, t_live, retention=RetentionPolicy.REPLAY_ALLOWED) is not None
    mc_reader = ModelCache(unk_cache, retention=RetentionPolicy.REPLAY_ALLOWED)
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "gpt-5.4-mini")),
        patch(
            "lean_faith.llm_auditor._call_openai_json",
            side_effect=[({"verdict": "ALIGNED", "summary": "ok"}, 77, 11)],
        ) as call,
    ):
        v_unk, _ = run_llm_audit(
            decl,
            lean_file,
            "spec",
            [],
            cache=mc_reader,
            retention=RetentionPolicy.REPLAY_ALLOWED,
        )
    assert call.call_count == 1
    assert v_unk.cached is False
    assert v_unk.prompt_tokens == 77 and v_unk.completion_tokens == 11
    assert v_unk.historical_prompt_tokens is None
    assert v_unk.historical_completion_tokens is None


@pytest.mark.parametrize(
    ("hist_in", "hist_out"),
    [
        (None, None),
        (None, 4),
        (3, None),
        (0, 0),
        (33, 9),
    ],
)
def test_model_cache_disk_roundtrip_preserves_historical_usage_none(
    tmp_path: Path,
    hist_in: int | None,
    hist_out: int | None,
) -> None:
    cache_dir = tmp_path / "usage_cache"
    decl = _single_decl()
    req = prepare_request(
        stage=ModelStage.TRANSLATE,
        system_prompt=_BLIND_SYSTEM_PROMPT,
        user_prompt=f"usage roundtrip {hist_in}_{hist_out}",
        decl=decl,
        spec_text=None,
        prior_findings=[],
        provider="openai",
        model="fake",
    )
    live_res = ModelResult(
        request_digest=req.request_digest,
        stage=ModelStage.TRANSLATE,
        source=ModelSource.LIVE,
        usage=Usage(new_input=hist_in, new_output=hist_out),
        validated_payload=Translation(text="usage check"),
    )

    writer = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    assert writer.put(req, live_res, retention=RetentionPolicy.REPLAY_ALLOWED) is not None

    reader = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    loaded = reader.get(req, retention=RetentionPolicy.REPLAY_ALLOWED)
    assert loaded is not None
    assert loaded.source == ModelSource.CACHE
    assert loaded.usage.new_input == 0
    assert loaded.usage.new_output == 0
    assert loaded.usage.historical_input == hist_in
    assert loaded.usage.historical_output == hist_out


def test_model_cache_get_entry_never_backfills_new_usage_into_historical(tmp_path: Path) -> None:
    cache_dir = tmp_path / "no_backfill_cache"
    decl = _single_decl()
    req = prepare_request(
        stage=ModelStage.TRANSLATE,
        system_prompt=_BLIND_SYSTEM_PROMPT,
        user_prompt="no backfill check",
        decl=decl,
        spec_text=None,
        prior_findings=[],
        provider="openai",
        model="fake",
    )
    writer = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    live_res = ModelResult(
        request_digest=req.request_digest,
        stage=ModelStage.TRANSLATE,
        source=ModelSource.LIVE,
        usage=Usage(new_input=None, new_output=7),
        validated_payload=Translation(text="compat check"),
    )
    assert writer.put(req, live_res, retention=RetentionPolicy.REPLAY_ALLOWED) is not None

    # Mutate disk entry to simulate an existing entry carrying non-zero new_* with historical_input=None
    ep = writer.entry_path(req.request_digest)
    raw = json.loads(ep.read_text(encoding="utf-8"))
    raw["historical_usage"] = {
        "new_input": 99,
        "new_output": 88,
        "historical_input": None,
        "historical_output": 7,
    }
    ep.write_text(json.dumps(raw), encoding="utf-8")

    reader = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    loaded = reader.get(req, retention=RetentionPolicy.REPLAY_ALLOWED)
    assert loaded is not None
    assert loaded.usage.new_input == 0
    assert loaded.usage.new_output == 0
    assert loaded.usage.historical_input is None
    assert loaded.usage.historical_output == 7

    # Also verify omitted historical_* fields remain None
    raw["historical_usage"] = {"new_input": 55, "new_output": 66}
    ep.write_text(json.dumps(raw), encoding="utf-8")
    reader2 = ModelCache(cache_dir, retention=RetentionPolicy.REPLAY_ALLOWED)
    loaded2 = reader2.get(req, retention=RetentionPolicy.REPLAY_ALLOWED)
    assert loaded2 is not None
    assert loaded2.usage.new_input == 0
    assert loaded2.usage.new_output == 0
    assert loaded2.usage.historical_input is None
    assert loaded2.usage.historical_output is None
