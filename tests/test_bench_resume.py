"""D2 tests: unified per-case terminal states, atomic checkpointing, safe resume,
recovery from crashes/conflicts, retention redaction, and D3 consumption API.

Includes migrated regressions `test_incomplete` and `test_checkpoint` from
`artifacts/lean-faith-review-bf8f641/test_review.py` with their original inputs
and intent preserved.
"""

from __future__ import annotations

import json
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

import pytest

from lean_faith.bench import (
    _evaluate_external_benchmark_item,
    run_leanreviewbench_full,
    run_mixed_benchmark,
    run_seed_benchmark,
)
from lean_faith.bench_checkpoint import (
    AttemptConflictError,
    CanonicalBenchRun,
    CanonicalCaseResult,
    ExperimentAttemptStore,
    build_attempt_artifact_relpath,
    build_canonical_bench_run,
    build_canonical_case_result,
    classify_terminal_status,
    compute_canonical_run_digest,
    extract_incomplete_reasons,
    load_canonical_run_for_d3,
    load_experiment_state,
    project_legacy_row,
    redact_for_retention,
    resolve_checkpoint_root,
    resolve_experiment_dir,
)
from lean_faith.bench_manifest import (
    build_bench_manifest,
    prepare_benchmark_cases,
    read_bench_manifest,
    read_mode_budget,
    write_bench_manifest,
)
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DynamicProbeSummary,
    Finding,
    LLMVerdict,
    SCIDimension,
    Severity,
)

VAC = "theorem demo (n : Nat) (h : n > 10) (k : n < 5) : n = 42 := by omega\n"
CLEAN = "theorem target (n : Nat) : n < n + 1 := by omega\n"
UNCOMPILABLE = "theorem broken (n : Nat) : n = unknownSymbol := by rfl\n"


def _finding(rule_id: str = "LSG201", severity: Severity = Severity.HIGH, detail: str = "vacuous") -> Finding:
    return Finding(
        rule_id=rule_id,
        layer="L2-probe",
        severity=severity,
        sci_dimension=SCIDimension.CONSTRAINT,
        sci_category="vacuity",
        title="Vacuous hypothesis",
        detail=detail,
    )


def _wrap_v2_pair(v1: AuditReport, req=None, policy=None):
    from lean_faith.audit_policy import resolve_effective_policy
    from lean_faith.pipeline import build_v2_report_from_v1

    eff_pol = policy or resolve_effective_policy("audit")
    return build_v2_report_from_v1(v1, eff_pol, request=req), v1


def _fake_v2_return(v1: AuditReport):
    def _fn(request, policy=None):
        return _wrap_v2_pair(v1, req=request, policy=policy)
    return _fn


def sample(tmp_path: Path, name: str = "demo", code: str = VAC, label: str = "misformalized") -> Path:
    p = tmp_path / "one.json"
    p.write_text(
        json.dumps(
            [
                {
                    "id": "p",
                    "label": label,
                    "informal_spec": "bounds",
                    "decl_root": name,
                    "formal_code": code,
                }
            ]
        ),
        encoding="utf-8",
    )
    return p


def _write_mini_lrb(root: Path, code: str = VAC, status: str = "misaligned", proj_id: str = "p", decl: str = "demo") -> Path:
    ds = root / "datasets" / "mini"
    proj = ds / "projects" / proj_id
    (proj / "formal").mkdir(parents=True, exist_ok=True)
    idx_path = ds / "index.csv"
    row = f"{proj_id},{decl},{status}\n"
    if not idx_path.exists():
        idx_path.write_text("id,root,status\n" + row, encoding="utf-8")
    else:
        idx_path.write_text(idx_path.read_text(encoding="utf-8") + row, encoding="utf-8")
    (proj / "formal" / "Main.lean").write_text(code, encoding="utf-8")
    (proj / "informal.jsonl").write_text('{"text":"bounds"}', encoding="utf-8")
    return proj


def _make_case_record(
    case_id: str = "c1",
    pair_key: str = "pair_001",
    resume_key: str = "rk_001",
    label: str = "misformalized",
    target: str = "demo",
    input_verified: bool = True,
    reusable: bool = True,
) -> dict:
    return {
        "case_id": case_id,
        "pair_key": pair_key,
        "resume_key": resume_key,
        "resume_keys": {"static": resume_key, "kernel": resume_key, "llm": resume_key},
        "project_group": "proj_a",
        "split": "all",
        "target": target,
        "gold_label": label,
        "gold_version": "v1",
        "error_category": "misaligned" if label == "misformalized" else "aligned",
        "expected_rules": ["LSG201"] if label == "misformalized" else [],
        "input_verified": input_verified,
        "reusable": reusable,
    }


def _make_seed_dir(tmp_path: Path, cases: list[tuple[str, str, str, str]]) -> Path:
    """Create a minimal seed directory matching `benchmarks/seed_cases/manifest.json`."""
    seed_dir = tmp_path / "seed_cases"
    seed_dir.mkdir(parents=True, exist_ok=True)
    manifest: list[dict] = []
    for cid, label, target, code in cases:
        fname = f"{cid}.lean"
        (seed_dir / fname).write_text(code, encoding="utf-8")
        manifest.append(
            {
                "id": cid,
                "file": fname,
                "decl": target,
                "label": label,
                "expected_rules": ["LSG201"] if label == "misformalized" else [],
                "informal_spec": f"Spec for {cid}",
                "error_category": "misaligned" if label == "misformalized" else "aligned",
            }
        )
    (seed_dir / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    return seed_dir


# ---------------------------------------------------------------------------
# 1. Migrated regressions from artifacts/lean-faith-review-bf8f641/test_review.py
# ---------------------------------------------------------------------------


@pytest.mark.slow
def test_incomplete(tmp_path: Path) -> None:
    """Migrated from test_review.py: legacy compat keeps `errors == 1` & KERNEL_INCOMPLETE;
    canonical D2 result classifies strictly as `incomplete` once with `outcome is None`."""
    d = DeclAuditResult(
        decl_name="demo",
        file_path="T.lean",
        lifecycle_stage="post-proof",
        fingerprint="a",
        pretty_type="True",
        probe_status="incomplete",
        dynamic_probes=DynamicProbeSummary(probe_status="incomplete", incomplete_reasons=["timeout"]),
    )
    captured: list[CanonicalBenchRun] = []
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_v2_return(AuditReport(target="T", results=[d]))):
        m, rows = run_mixed_benchmark(
            sample(tmp_path),
            total_limit=1,
            ablation="kernel",
            on_canonical_run=captured.append,
        )

    # Legacy compatibility view
    assert m.errors == 1 and rows[0]["verdict"] == "KERNEL_INCOMPLETE"
    assert "timeout" in rows[0]["error"]
    assert "outcome" not in rows[0]

    # Canonical D2 view: strictly one `incomplete` result, no outcome
    assert len(captured) == 1
    run = captured[0]
    assert len(run.results) == 1
    cr = run.results[0]
    assert cr.terminal_status == "incomplete"
    assert cr.outcome is None
    assert "timeout" in cr.reason_codes


@pytest.mark.slow
def test_checkpoint(tmp_path: Path) -> None:
    """Migrated from test_review.py: switching `static` -> `kernel` with the same
    `checkpoint_path` must actually execute kernel, isolate directories, and never
    overwrite a pre-existing legacy checkpoint.jsonl file."""
    _write_mini_lrb(tmp_path, code=VAC, status="misaligned", proj_id="p", decl="demo")
    ck = tmp_path / "checkpoint.jsonl"
    legacy_sentinel = '{"id":"p","execution_mode":"lean_static","outcome":"FN"}\n'
    ck.write_text(legacy_sentinel, encoding="utf-8")

    captured_static: list[CanonicalBenchRun] = []
    captured_kernel: list[CanonicalBenchRun] = []

    m_static, _ = run_leanreviewbench_full(
        tmp_path,
        ablation="static",
        checkpoint_path=ck,
        on_canonical_run=captured_static.append,
    )
    m_kernel, _ = run_leanreviewbench_full(
        tmp_path,
        ablation="kernel",
        checkpoint_path=ck,
        on_canonical_run=captured_kernel.append,
    )

    assert m_static.execution_modes == {"lean_static": 1}
    assert m_kernel.execution_modes == {"lean_kernel": 1} and m_kernel.tp == 1

    # Legacy file untouched and recorded as unusable anomaly
    assert ck.read_text(encoding="utf-8") == legacy_sentinel
    assert any(a["code"] == "legacy_checkpoint_file_unusable" for a in captured_kernel[0].anomalies)

    # Mode-isolated directories exist under resolved root
    root = resolve_checkpoint_root(ck)
    assert (root / "static").is_dir()
    assert (root / "kernel").is_dir()
    assert captured_static[0].experiment_key != captured_kernel[0].experiment_key


@pytest.mark.slow
def test_static_miss_kernel_catch_switches_mode_real_lean(tmp_path: Path) -> None:
    """Controlled temp Lean dataset where static misses vacuous hypotheses and kernel catches LSG201."""
    _write_mini_lrb(tmp_path, code=VAC, status="misaligned", proj_id="vac1", decl="demo")
    ck = tmp_path / "runs" / "ck_dir"

    m_static, d_static = run_leanreviewbench_full(tmp_path, ablation="static", checkpoint_path=ck)
    assert m_static.execution_modes == {"lean_static": 1}
    assert m_static.fn == 1 and m_static.tp == 0
    assert "LSG201" not in d_static[0].get("rules_triggered", [])

    m_kernel, d_kernel = run_leanreviewbench_full(tmp_path, ablation="kernel", checkpoint_path=ck)
    assert m_kernel.execution_modes == {"lean_kernel": 1}
    assert m_kernel.tp == 1 and m_kernel.fn == 0
    assert "LSG201" in d_kernel[0]["rules_triggered"]


# ---------------------------------------------------------------------------
# 2. Mutually exclusive terminal states & priority rules
# ---------------------------------------------------------------------------


def test_five_terminal_states_mutually_exclusive_and_pending_preview() -> None:
    """Each finalized case gets exactly one of error/fallback/incomplete/abstain/scored;
    `pending` appears only when `include_pending=True`."""
    recs = [_make_case_record(f"c{i}", f"pair_{i}", f"rk_{i}") for i in range(6)]

    r_error = build_canonical_case_result(
        case_record=recs[0],
        requested_mode="kernel",
        experiment_key="exp_1",
        flag_threshold=Severity.WARN,
        target_error=True,
        raw_error="target_missing: foo",
    )
    r_fallback = build_canonical_case_result(
        case_record=recs[1],
        requested_mode="kernel",
        experiment_key="exp_1",
        flag_threshold=Severity.WARN,
        fallback_mode="static_text_fallback",
        stage_reasons=["elab_error"],
    )
    r_incomplete = build_canonical_case_result(
        case_record=recs[2],
        requested_mode="kernel",
        experiment_key="exp_1",
        flag_threshold=Severity.WARN,
        report_v1=AuditReport(
            target="T.lean",
            results=[
                DeclAuditResult(
                    decl_name="demo",
                    file_path="T.lean",
                    lifecycle_stage="post-proof",
                    fingerprint="a",
                    pretty_type="True",
                    probe_status="incomplete",
                    dynamic_probes=DynamicProbeSummary(probe_status="incomplete", incomplete_reasons=["timeout"]),
                )
            ],
        ),
    )
    r_abstain = build_canonical_case_result(
        case_record=recs[3],
        requested_mode="llm",
        experiment_key="exp_1",
        flag_threshold=Severity.WARN,
        report_v1=AuditReport(
            target="T.lean",
            results=[
                DeclAuditResult(
                    decl_name="demo",
                    file_path="T.lean",
                    lifecycle_stage="post-proof",
                    fingerprint="a",
                    pretty_type="True",
                    probe_status="complete",
                    dynamic_probes=DynamicProbeSummary(probe_status="complete"),
                    llm_verdict=LLMVerdict(
                        ran=True,
                        verdict="UNDECIDABLE",
                        stage_status="abstained",
                        abstain_reason="no_majority",
                        prompt_tokens=11,
                        completion_tokens=4,
                        model_calls=2,
                    ),
                )
            ],
        ),
    )
    r_scored = build_canonical_case_result(
        case_record=recs[4],
        requested_mode="kernel",
        experiment_key="exp_1",
        flag_threshold=Severity.WARN,
        report_v1=AuditReport(
            target="T.lean",
            results=[
                DeclAuditResult(
                    decl_name="demo",
                    file_path="T.lean",
                    lifecycle_stage="post-proof",
                    fingerprint="a",
                    pretty_type="True",
                    probe_status="complete",
                    dynamic_probes=DynamicProbeSummary(probe_status="complete"),
                    findings=[
                        _finding()
                    ],
                )
            ],
        ),
    )

    statuses = [r.terminal_status for r in (r_error, r_fallback, r_incomplete, r_abstain, r_scored)]
    assert statuses == ["error", "fallback", "incomplete", "abstain", "scored"]
    assert r_error.outcome is None
    assert r_fallback.outcome is None
    assert r_incomplete.outcome is None
    assert r_abstain.outcome is None
    assert r_scored.outcome == "TP"

    by_pair = {r.pair_key: r for r in (r_error, r_fallback, r_incomplete, r_abstain, r_scored)}
    final_run = build_canonical_bench_run(
        dataset="test",
        dataset_kind="mixed",
        mode="kernel",
        experiment_key="exp_1",
        cases_digest="sha256:abc",
        flag_threshold="warn",
        retention="digest_only",
        ordered_case_records=recs,
        results_by_pair=by_pair,
        include_pending=False,
    )
    assert final_run.pending_cases == []
    assert [r.terminal_status for r in final_run.results] == statuses

    preview_run = build_canonical_bench_run(
        dataset="test",
        dataset_kind="mixed",
        mode="kernel",
        experiment_key="exp_1",
        cases_digest="sha256:abc",
        flag_threshold="warn",
        retention="digest_only",
        ordered_case_records=recs,
        results_by_pair=by_pair,
        include_pending=True,
    )
    assert len(preview_run.pending_cases) == 1
    assert preview_run.pending_cases[0]["pair_key"] == "pair_5"
    assert preview_run.pending_cases[0]["terminal_status"] == "pending"


@pytest.mark.slow
def test_incomplete_with_warnings_stays_incomplete(tmp_path: Path) -> None:
    """Required probe timeout MUST stay `incomplete` (not `scored`) even when warnings exist."""
    finding = _finding()
    d = DeclAuditResult(
        decl_name="demo",
        file_path="T.lean",
        lifecycle_stage="post-proof",
        fingerprint="a",
        pretty_type="True",
        probe_status="incomplete",
        dynamic_probes=DynamicProbeSummary(
            probe_status="incomplete",
            incomplete_reasons=["timeout"],
            incomplete_probes=["vacuity"],
        ),
        findings=[finding],
    )
    assert "timeout" in extract_incomplete_reasons(d)
    assert "vacuity" in extract_incomplete_reasons(d)

    captured: list[CanonicalBenchRun] = []
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_v2_return(AuditReport(target="T", results=[d]))):
        m, rows = run_mixed_benchmark(
            sample(tmp_path),
            total_limit=1,
            ablation="kernel",
            on_canonical_run=captured.append,
        )

    assert m.errors == 1
    assert rows[0]["verdict"] == "KERNEL_INCOMPLETE"
    assert rows[0]["rules_triggered"] == ["LSG201"]
    assert "outcome" not in rows[0]

    cr = captured[0].results[0]
    assert cr.terminal_status == "incomplete"
    assert cr.outcome is None
    assert cr.flagged is True
    assert cr.rules_triggered == ["LSG201"]
    assert "timeout" in cr.reason_codes


def test_abstain_preserves_usage_and_omits_outcome() -> None:
    rec = _make_case_record("c_abs", "pair_abs", "rk_abs", label="aligned")
    d = DeclAuditResult(
        decl_name="demo",
        file_path="T.lean",
        lifecycle_stage="post-proof",
        fingerprint="a",
        pretty_type="True",
        probe_status="complete",
        dynamic_probes=DynamicProbeSummary(probe_status="complete"),
        llm_verdict=LLMVerdict(
            ran=True,
            verdict="UNDECIDABLE",
            stage_status="abstained",
            abstain_reason="no_majority",
            prompt_tokens=12,
            completion_tokens=3,
            model_calls=3,
        ),
    )
    cr = build_canonical_case_result(
        case_record=rec,
        requested_mode="llm",
        experiment_key="exp_llm",
        flag_threshold=Severity.WARN,
        report_v1=AuditReport(target="T.lean", results=[d]),
    )
    assert cr.terminal_status == "abstain"
    assert cr.outcome is None
    assert cr.llm_verdict == "UNDECIDABLE"
    assert cr.usage["new_input"] == 12
    assert cr.usage["new_output"] == 3
    assert "no_majority" in cr.reason_codes

    legacy = project_legacy_row(cr, source="mixed")
    assert legacy["verdict"] == "UNDECIDABLE"
    assert "outcome" not in legacy


def test_fallback_canonical_vs_legacy_compat_projection() -> None:
    rec = _make_case_record("c_fb", "pair_fb", "rk_fb", label="aligned")
    cr = build_canonical_case_result(
        case_record=rec,
        requested_mode="llm",
        experiment_key="exp_fb",
        flag_threshold=Severity.WARN,
        fallback_mode="llm_uncompiled_fallback",
        stage_reasons=["elab_error"],
        extra_meta={
            "llm_verdict": "ALIGNED",
            "prompt_tokens": 20,
            "completion_tokens": 5,
            "model_calls": 1,
        },
    )
    assert cr.terminal_status == "fallback"
    assert cr.outcome is None
    assert cr.actual_execution_layer == "llm_uncompiled_fallback"
    assert "elab_error" in cr.stage_reasons
    assert cr.usage["total_new_tokens"] == 25

    legacy = project_legacy_row(cr, source="mixed", elab_error_detail="unknown id")
    assert legacy["execution_mode"] == "llm_uncompiled_fallback"
    assert legacy["outcome"] == "TN"
    assert legacy["elab_error"] == "elab_error"
    assert "unknown id" not in str(legacy["elab_error"])

    cr_replay = build_canonical_case_result(
        case_record=rec,
        requested_mode="llm",
        experiment_key="exp_fb",
        flag_threshold=Severity.WARN,
        retention="replay_allowed",
        fallback_mode="llm_uncompiled_fallback",
        stage_reasons=["elab_error"],
        extra_meta={
            "llm_verdict": "ALIGNED",
            "prompt_tokens": 20,
            "completion_tokens": 5,
            "model_calls": 1,
        },
    )
    legacy_replay = project_legacy_row(cr_replay, source="mixed", elab_error_detail="unknown id")
    assert legacy_replay["elab_error"] == "unknown id"


def test_priority_order_table() -> None:
    assert classify_terminal_status(target_error=True, fallback_succeeded=True, incomplete=True, abstained=True) == "error"
    assert classify_terminal_status(fallback_succeeded=True, incomplete=True, abstained=True) == "fallback"
    assert classify_terminal_status(incomplete=True, abstained=True) == "incomplete"
    assert classify_terminal_status(abstained=True) == "abstain"
    assert classify_terminal_status() == "scored"


# ---------------------------------------------------------------------------
# 3. Single-case error isolation in seed & external
# ---------------------------------------------------------------------------


@pytest.mark.slow
def test_single_case_failure_does_not_abort_remaining_seed_and_mixed(tmp_path: Path) -> None:
    # Mixed
    sample_path = tmp_path / "two.json"
    sample_path.write_text(
        json.dumps(
            [
                {"id": "boom", "label": "misformalized", "informal_spec": "s1", "decl_root": "demo", "formal_code": VAC},
                {"id": "ok", "label": "misformalized", "informal_spec": "s2", "decl_root": "demo", "formal_code": VAC},
            ]
        ),
        encoding="utf-8",
    )
    ok_decl = DeclAuditResult(
        decl_name="demo",
        file_path="T.lean",
        lifecycle_stage="post-proof",
        fingerprint="a",
        pretty_type="True",
        probe_status="complete",
        dynamic_probes=DynamicProbeSummary(probe_status="complete"),
        findings=[_finding()],
    )
    calls = {"n": 0}

    def fake_audit(request, policy=None):
        calls["n"] += 1
        if calls["n"] == 1:
            raise RuntimeError("boom single case")
        return _wrap_v2_pair(AuditReport(target="T.lean", results=[ok_decl]), req=request, policy=policy)

    captured_mixed: list[CanonicalBenchRun] = []
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=fake_audit):
        m_mix, rows_mix = run_mixed_benchmark(
            sample_path,
            total_limit=2,
            ablation="kernel",
            on_canonical_run=captured_mixed.append,
        )
    assert m_mix.errors == 1 and m_mix.tp == 1
    assert len(rows_mix) == 2
    assert {r.terminal_status for r in captured_mixed[0].results} == {"error", "scored"}

    # Seed
    seed_dir = _make_seed_dir(
        tmp_path,
        [
            ("s_boom", "misformalized", "demo", VAC),
            ("s_ok", "misformalized", "demo", VAC),
        ],
    )
    seed_calls = {"n": 0}

    def fake_seed_audit(*args, **kwargs):
        seed_calls["n"] += 1
        if seed_calls["n"] == 1:
            raise RuntimeError("seed case crash")
        return ([ok_decl], 0, [])

    captured_seed: list[CanonicalBenchRun] = []
    with patch("lean_faith.bench._audit_extracted_file", side_effect=fake_seed_audit):
        m_seed, rows_seed = run_seed_benchmark(
            seed_dir=seed_dir,
            ablation="kernel",
            on_canonical_run=captured_seed.append,
        )
    assert m_seed.errors == 1 and m_seed.tp == 1
    assert len(rows_seed) == 2
    assert {r.terminal_status for r in captured_seed[0].results} == {"error", "scored"}


# ---------------------------------------------------------------------------
# 4. Atomic commits, crashes, corruption, duplicates, conflicts, concurrency
# ---------------------------------------------------------------------------


def _mk_store(root: Path, mode: str = "kernel", exp_key: str = "exp_abc1234567890") -> ExperimentAttemptStore:
    store = ExperimentAttemptStore(
        root,
        mode=mode,  # type: ignore[arg-type]
        experiment_key=exp_key,
        dataset="unit",
        dataset_kind="mixed",
        retention="digest_only",
    )
    store.initialize()
    return store


def _mk_result(
    rec: dict,
    *,
    mode: str = "kernel",
    exp_key: str = "exp_abc1234567890",
    status: str = "scored",
    raw_error: str | None = None,
) -> CanonicalCaseResult:
    if status == "error":
        return build_canonical_case_result(
            case_record=rec,
            requested_mode=mode,  # type: ignore[arg-type]
            experiment_key=exp_key,
            flag_threshold=Severity.WARN,
            execution_error=True,
            raw_error=raw_error or "timeout",
        )
    if status == "incomplete":
        return build_canonical_case_result(
            case_record=rec,
            requested_mode=mode,  # type: ignore[arg-type]
            experiment_key=exp_key,
            flag_threshold=Severity.WARN,
            report_v1=AuditReport(
                target="T.lean",
                results=[
                    DeclAuditResult(
                        decl_name=rec["target"],
                        file_path="T.lean",
                        lifecycle_stage="post-proof",
                        fingerprint="a",
                        pretty_type="True",
                        probe_status="incomplete",
                        dynamic_probes=DynamicProbeSummary(probe_status="incomplete", incomplete_reasons=["timeout"]),
                    )
                ],
            ),
        )
    return build_canonical_case_result(
        case_record=rec,
        requested_mode=mode,  # type: ignore[arg-type]
        experiment_key=exp_key,
        flag_threshold=Severity.WARN,
        report_v1=AuditReport(
            target="T.lean",
            results=[
                DeclAuditResult(
                    decl_name=rec["target"],
                    file_path="T.lean",
                    lifecycle_stage="post-proof",
                    fingerprint="a",
                    pretty_type="True",
                    probe_status="complete",
                    dynamic_probes=DynamicProbeSummary(probe_status="complete"),
                    findings=[_finding()],
                )
            ],
        ),
    )


def test_crash_after_artifact_write_orphan_detected_and_recovered(tmp_path: Path) -> None:
    ck_root = tmp_path / "ck"
    rec = _make_case_record("c1", "pair_1", "rk_1")
    store1 = _mk_store(ck_root)

    class SimulatedCrash(RuntimeError):
        pass

    def crash_before_log(_art_path: Path) -> None:
        raise SimulatedCrash("killed after artifact write")

    with pytest.raises(SimulatedCrash):
        store1.commit_attempt(_mk_result(rec), before_log_append=crash_before_log)

    # Restart: orphan detected, NOT accepted as committed
    store2 = _mk_store(ck_root)
    assert store2.state is not None
    assert "pair_1" not in store2.state.latest_by_pair
    assert any(a.code == "orphan_artifact" for a in store2.state.anomalies)

    # Recompute & commit cleanly -> advances to attempt_0002.json without overwriting orphan
    orphan_path = store2.experiment_dir / build_attempt_artifact_relpath("exp_abc1234567890", "c1", "pair_1", 1)
    orphan_before = orphan_path.read_bytes()
    entry = store2.commit_attempt(_mk_result(rec))
    assert entry["attempt_seq"] == 2
    assert orphan_path.read_bytes() == orphan_before

    # Reload via D3 API: summary_allowed is True (no conflict), orphan still noted
    run_d3 = load_canonical_run_for_d3(
        store2.experiment_dir,
        ordered_case_records=[rec],
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
    )
    assert run_d3.summary_allowed is True
    assert len(run_d3.results) == 1
    assert run_d3.results[0].attempt_seq == 2
    assert any(a["code"] == "orphan_artifact" for a in run_d3.anomalies)


def test_crash_during_log_write_truncated_tail_line(tmp_path: Path) -> None:
    ck_root = tmp_path / "ck"
    rec1 = _make_case_record("c1", "pair_1", "rk_1")
    rec2 = _make_case_record("c2", "pair_2", "rk_2")
    store1 = _mk_store(ck_root)
    store1.commit_attempt(_mk_result(rec1))

    def write_torn_line(log_path: Path, line_text: str) -> None:
        with log_path.open("ab") as fh:
            fh.write(line_text[: len(line_text) // 2].encode("utf-8"))

    store1.commit_attempt(_mk_result(rec2), during_log_write=write_torn_line)

    reloaded = load_experiment_state(
        store1.experiment_dir,
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
    )
    assert "pair_1" in reloaded.latest_by_pair
    assert "pair_2" not in reloaded.latest_by_pair
    assert any(a.code == "truncated_tail_line" for a in reloaded.anomalies)


def test_missing_artifact_not_accepted(tmp_path: Path) -> None:
    ck_root = tmp_path / "ck"
    rec = _make_case_record("c1", "pair_1", "rk_1")
    store = _mk_store(ck_root)
    entry = store.commit_attempt(_mk_result(rec))
    (store.experiment_dir / entry["artifact_ref"]).unlink()

    reloaded = load_experiment_state(
        store.experiment_dir,
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
    )
    assert "pair_1" not in reloaded.latest_by_pair
    assert any(a.code == "missing_artifact" for a in reloaded.anomalies)


def test_duplicate_idempotent_and_same_seq_conflict_blocks_summary(tmp_path: Path) -> None:
    ck_root = tmp_path / "ck"
    rec = _make_case_record("c1", "pair_1", "rk_1")
    store = _mk_store(ck_root)
    entry = store.commit_attempt(_mk_result(rec, status="scored"))

    log_path = store.experiment_dir / "attempts.jsonl"
    raw_line = log_path.read_text(encoding="utf-8").splitlines()[0]

    # Append identical duplicate -> idempotent
    with log_path.open("a", encoding="utf-8") as fh:
        fh.write(raw_line + "\n")
    reloaded_dup = load_experiment_state(
        store.experiment_dir,
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
    )
    assert reloaded_dup.duplicate_count == 1
    assert reloaded_dup.summary_allowed is True
    assert len(reloaded_dup.history_by_pair["pair_1"]) == 1

    # Append conflicting digest for same (pair_key, attempt_seq) -> blocks summary
    bad = json.loads(raw_line)
    bad["artifact_sha256"] = "sha256:deadbeef"
    with log_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(bad) + "\n")
    run_d3 = load_canonical_run_for_d3(
        store.experiment_dir,
        ordered_case_records=[rec],
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
    )
    assert run_d3.summary_allowed is False
    assert any(c["code"] == "attempt_digest_conflict" for c in run_d3.conflicts)

    # Attempting to overwrite same explicit attempt_seq with different payload raises AttemptConflictError
    with pytest.raises(AttemptConflictError):
        store.commit_attempt(_mk_result(rec, status="error"), attempt_seq=entry["attempt_seq"])
    assert store.state is not None and store.state.summary_allowed is False


def test_concurrent_commits_single_writer_integrity(tmp_path: Path) -> None:
    ck_root = tmp_path / "ck"
    store = _mk_store(ck_root)
    recs = [_make_case_record(f"c{i}", f"pair_{i}", f"rk_{i}") for i in range(24)]
    barrier = threading.Barrier(8)

    def worker(rec: dict) -> dict:
        if int(rec["case_id"][1:]) < 8:
            barrier.wait(timeout=5)
        return store.commit_attempt(_mk_result(rec))

    with ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(worker, recs))

    assert len(results) == 24
    reloaded = load_experiment_state(
        store.experiment_dir,
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
    )
    assert reloaded.summary_allowed is True
    assert len(reloaded.latest_by_pair) == 24
    assert not reloaded.conflicts
    assert not [a for a in reloaded.anomalies if a.code in ("corrupt_log_line", "truncated_tail_line")]


def test_incompatible_experiment_meta_isolates_without_overwrite(tmp_path: Path) -> None:
    ck_root = tmp_path / "ck"
    exp_dir = resolve_experiment_dir(ck_root, "kernel", "exp_abc1234567890")
    exp_dir.mkdir(parents=True, exist_ok=True)
    old_meta = json.dumps({"protocol_version": "0.1-old", "mode": "kernel", "experiment_key": "exp_abc1234567890"})
    (exp_dir / "experiment.json").write_text(old_meta, encoding="utf-8")

    store = _mk_store(ck_root)
    assert store.experiment_dir != exp_dir
    assert store.experiment_dir.name.endswith("_r2")
    assert (exp_dir / "experiment.json").read_text(encoding="utf-8") == old_meta
    assert any(a.code == "protocol_mismatch" for a in store.init_anomalies)


# ---------------------------------------------------------------------------
# 5. Safe resume, explicit retry (including retry failing again), input drift
# ---------------------------------------------------------------------------


@pytest.mark.slow
def test_resume_skips_committed_and_continuous_equals_resumed(tmp_path: Path) -> None:
    sample_path = tmp_path / "two.json"
    sample_path.write_text(
        json.dumps(
            [
                {"id": "c1", "label": "misformalized", "informal_spec": "s1", "decl_root": "demo", "formal_code": VAC},
                {"id": "c2", "label": "aligned", "informal_spec": "s2", "decl_root": "target", "formal_code": CLEAN},
            ]
        ),
        encoding="utf-8",
    )

    # Continuous reference run
    cont_runs: list[CanonicalBenchRun] = []
    run_mixed_benchmark(
        sample_path,
        total_limit=2,
        ablation="kernel",
        checkpoint_path=tmp_path / "ck_cont",
        on_canonical_run=cont_runs.append,
    )

    # Interrupted run: SAME total_limit=2, simulate process kill (KeyboardInterrupt) on 2nd case
    # after c1 is already atomically committed.
    ck_res = tmp_path / "ck_res"
    res_runs: list[CanonicalBenchRun] = []
    from lean_faith.pipeline import audit_v2_with_v1 as real_audit_v2_with_v1

    interrupt_count = {"n": 0}

    import time as _time

    lock = threading.Lock()

    def crash_on_second(request, policy=None):
        with lock:
            interrupt_count["n"] += 1
            idx = interrupt_count["n"]
        if idx == 2:
            deadline = _time.monotonic() + 30.0
            while _time.monotonic() < deadline:
                logs = list(ck_res.rglob("attempts.jsonl"))
                if logs and any(p.read_text(encoding="utf-8").strip() for p in logs):
                    break
                _time.sleep(0.05)
            raise KeyboardInterrupt("simulated mid-run termination")
        return real_audit_v2_with_v1(request, policy=policy)

    with (
        patch("lean_faith.bench.audit_v2_with_v1", side_effect=crash_on_second),
        pytest.raises(KeyboardInterrupt),
    ):
        run_mixed_benchmark(
            sample_path,
            total_limit=2,
            ablation="kernel",
            checkpoint_path=ck_res,
        )

    # Now resume with total_limit=2 -> already-committed 1st case must NOT be re-audited
    audited_targets: list[str] = []

    def spy_audit(request, policy=None):
        audited_targets.append(str(request.config.decl_name))
        return real_audit_v2_with_v1(request, policy=policy)

    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=spy_audit):
        run_mixed_benchmark(
            sample_path,
            total_limit=2,
            ablation="kernel",
            checkpoint_path=ck_res,
            on_canonical_run=res_runs.append,
        )

    assert len(audited_targets) == 1

    # Compare continuous vs resumed canonical results (ignoring run_id, elapsed_ms, usage, timestamps)
    assert cont_runs[0].canonical_comparable_dict() == res_runs[0].canonical_comparable_dict()
    assert compute_canonical_run_digest(cont_runs[0]) == compute_canonical_run_digest(res_runs[0])


@pytest.mark.slow
def test_default_resume_keeps_error_and_explicit_retry_appends_history(tmp_path: Path) -> None:
    sample_path = sample(tmp_path)
    ck = tmp_path / "ck_retry"

    d_inc = DeclAuditResult(
        decl_name="demo",
        file_path="T.lean",
        lifecycle_stage="post-proof",
        fingerprint="a",
        pretty_type="True",
        probe_status="incomplete",
        dynamic_probes=DynamicProbeSummary(probe_status="incomplete", incomplete_reasons=["timeout"]),
    )

    runs: list[CanonicalBenchRun] = []
    # Run 1: incomplete
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_v2_return(AuditReport(target="T.lean", results=[d_inc]))):
        run_mixed_benchmark(sample_path, total_limit=1, ablation="kernel", checkpoint_path=ck, on_canonical_run=runs.append)
    assert runs[-1].results[0].terminal_status == "incomplete"
    assert runs[-1].results[0].attempt_seq == 1

    # Run 2: default resume must NOT silently retry committed incomplete
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=AssertionError("must not re-run")):
        run_mixed_benchmark(sample_path, total_limit=1, ablation="kernel", checkpoint_path=ck, on_canonical_run=runs.append)
    assert runs[-1].results[0].attempt_seq == 1

    # Run 3: explicit retry fails again -> attempt_seq = 2, history has both attempts
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_v2_return(AuditReport(target="T.lean", results=[d_inc]))):
        run_mixed_benchmark(
            sample_path,
            total_limit=1,
            ablation="kernel",
            checkpoint_path=ck,
            retry_failed=True,
            on_canonical_run=runs.append,
        )
    assert runs[-1].results[0].terminal_status == "incomplete"
    assert runs[-1].results[0].attempt_seq == 2
    pk = runs[-1].results[0].pair_key
    assert [e["attempt_seq"] for e in runs[-1].attempt_history[pk]] == [1, 2]

    # Run 4: explicit retry succeeds -> attempt_seq = 3, history keeps [1, 2, 3]
    d_ok = DeclAuditResult(
        decl_name="demo",
        file_path="T.lean",
        lifecycle_stage="post-proof",
        fingerprint="a",
        pretty_type="True",
        probe_status="complete",
        dynamic_probes=DynamicProbeSummary(probe_status="complete"),
        findings=[_finding()],
    )
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_v2_return(AuditReport(target="T.lean", results=[d_ok]))):
        run_mixed_benchmark(
            sample_path,
            total_limit=1,
            ablation="kernel",
            checkpoint_path=ck,
            retry_statuses=("incomplete",),
            on_canonical_run=runs.append,
        )
    assert runs[-1].results[0].terminal_status == "scored"
    assert runs[-1].results[0].attempt_seq == 3
    assert [e["attempt_seq"] for e in runs[-1].attempt_history[pk]] == [1, 2, 3]


@pytest.mark.slow
def test_input_drift_rejects_reuse_and_recomputes(tmp_path: Path) -> None:
    proj = _write_mini_lrb(tmp_path, code=CLEAN, status="aligned", proj_id="p1", decl="target")
    ck = tmp_path / "ck_drift"

    runs1: list[CanonicalBenchRun] = []
    m1, _ = run_leanreviewbench_full(tmp_path, ablation="kernel", checkpoint_path=ck, on_canonical_run=runs1.append)
    assert m1.tn == 1

    # Mutate real .lean file on disk!
    (proj / "formal" / "Main.lean").write_text(
        "theorem target (n : Nat) (h : n > 10) (k : n < 5) : n = 42 := by omega\n",
        encoding="utf-8",
    )

    runs2: list[CanonicalBenchRun] = []
    m2, _ = run_leanreviewbench_full(tmp_path, ablation="kernel", checkpoint_path=ck, on_canonical_run=runs2.append)
    assert m2.fp == 1 and m2.tn == 0
    assert runs2[0].results[0].resume_key != runs1[0].results[0].resume_key


# ---------------------------------------------------------------------------
# 6. Multi-mode manifest handoff (top-level budget is None)
# ---------------------------------------------------------------------------


@pytest.mark.slow
def test_multi_mode_manifest_budget_handoff(tmp_path: Path) -> None:
    cases = [
        {
            "id": "c1",
            "case_id": "c1",
            "project_group": "g1",
            "label": "misformalized",
            "decl_root": "demo",
            "informal_spec": "bounds",
            "formal_code": VAC,
        }
    ]
    mdir = tmp_path / "manifest"
    prepared, sel_meta = prepare_benchmark_cases(cases, base_dir=tmp_path)
    manifest, recs = build_bench_manifest(
        dataset="mixed(test)",
        dataset_kind="mixed",
        source_meta={"dataset_kind": "mixed", "cases": prepared},
        selection_meta=sel_meta,
        modes=("static", "kernel"),
        requested_ablation="all",
        llm_preference="forbid",
        prepare_only=True,
        requested_limit=None,
        limit_explicit=False,
        effective_limit=None,
        flag_threshold=Severity.WARN,
        workers=3,
    )
    write_bench_manifest(mdir, manifest, recs)
    assert manifest["budget"] is None
    assert read_mode_budget(manifest, "static")["workers"] == 3
    assert read_mode_budget(manifest, "kernel")["workers"] == 3

    loaded_m, loaded_c = read_bench_manifest(mdir)
    assert loaded_m["protocol_version"] == manifest["protocol_version"]
    assert len(loaded_c) == 1


# ---------------------------------------------------------------------------
# 7. Retention redaction (`digest_only` leak scan & `replay_allowed`)
# ---------------------------------------------------------------------------


def test_digest_only_retention_leaks_zero_sentinels(tmp_path: Path) -> None:
    sentinels = {
        "spec": "SENTINEL_SPEC_9f3a2c",
        "code": "SENTINEL_CODE_7b1e4d",
        "trans": "SENTINEL_TRANS_5d8a1e",
        "witness": "SENTINEL_WITNESS_2c4f6a",
        "summary": "SENTINEL_SUMMARY_8e1b3d",
        "sig": "SENTINEL_SIG_4a9c7e",
        "err": "SENTINEL_ERR_6f2d8b",
        "elab": "SENTINEL_ELAB_1c7e5a",
        "api": "SENTINEL_APIKEY_0b3f9d",
    }
    ck = tmp_path / "ck_redact"
    rec = _make_case_record("c_red", "pair_red", "rk_red")
    store = ExperimentAttemptStore(
        ck,
        mode="kernel",
        experiment_key="exp_redact_012345",
        dataset="unit",
        dataset_kind="mixed",
        retention="digest_only",
    )
    store.initialize()

    cr = build_canonical_case_result(
        case_record=rec,
        requested_mode="kernel",
        experiment_key="exp_redact_012345",
        flag_threshold=Severity.WARN,
        retention="digest_only",
        execution_error=True,
        raw_error=f"compile failed: {sentinels['err']} {sentinels['elab']}",
    )
    store.commit_attempt(
        cr,
        extra_artifact_fields={
            "informal_spec": sentinels["spec"],
            "formal_code": sentinels["code"],
            "blind_translation": sentinels["trans"],
            "witness": sentinels["witness"],
            "summary": sentinels["summary"],
            "suggested_lean_signature": sentinels["sig"],
            "elab_error": sentinels["elab"],
            "api_key": sentinels["api"],
            "note": f"nested echo {sentinels['code']}",
        },
        sensitive_texts=list(sentinels.values()),
    )

    for fp in store.experiment_dir.rglob("*"):
        if not fp.is_file():
            continue
        content = fp.read_text(encoding="utf-8")
        for label, tok in sentinels.items():
            assert tok not in content, f"Sentinel {label!r} leaked into {fp.name}!"

    art_files = list((store.experiment_dir / "results").rglob("*.json"))
    assert len(art_files) == 1
    art_data = json.loads(art_files[0].read_text(encoding="utf-8"))
    assert art_data["replay_allowed"] is False
    assert art_data["redaction_applied"] is True
    assert art_data["replay_limitations"]
    assert "informal_spec" not in art_data
    assert "informal_spec_digest" in art_data
    assert "api_key" not in art_data

    # Also verify replay_allowed preserves non-secret fields while STILL stripping secrets
    replay_obj = redact_for_retention(
        {
            "informal_spec": sentinels["spec"],
            "api_key": sentinels["api"],
            "witness": sentinels["witness"],
        },
        retention="replay_allowed",
    )
    assert replay_obj["replay_allowed"] is True
    assert replay_obj["informal_spec"] == sentinels["spec"]
    assert replay_obj["witness"] == sentinels["witness"]
    assert "api_key" not in replay_obj


def test_evaluate_external_passes_retention_digest_only(tmp_path: Path) -> None:
    item = {
        "id": "ext1",
        "label": "misformalized",
        "informal_spec": "UNIQUE_EXT_SPEC_XYZ789",
        "decl_root": "MissingDecl",
        "formal_code": VAC,
    }
    res = _evaluate_external_benchmark_item(
        item=item,
        ablation="kernel",
        flag_threshold=Severity.WARN,
        root_decl="MissingDecl",
        informal_spec="UNIQUE_EXT_SPEC_XYZ789",
        formal_code=VAC,
        formal_sliced=VAC,
        err_cat="misaligned",
        fallback_file_path=tmp_path / "Case.lean",
        retention="digest_only",
        experiment_key="exp_ext_1",
        return_canonical=True,
    )
    assert isinstance(res, tuple)
    legacy_row, c_res, sensitive = res
    assert 'UNIQUE_EXT_SPEC_XYZ789' in sensitive
    assert c_res.terminal_status == "error"
    assert c_res.outcome is None
    assert "outcome" not in legacy_row
    assert "UNIQUE_EXT_SPEC_XYZ789" not in json.dumps(c_res.to_dict())


# ---------------------------------------------------------------------------
# 6. Acceptance-fix regressions (all 6 required items)
# ---------------------------------------------------------------------------


def test_tail_recovery_corrupt_half_line_missing_nl_and_utf8(tmp_path: Path) -> None:
    """Fix #1: committing after truncated JSON, missing trailing newline, or bad UTF-8 preserves all valid records."""
    # Case A: corrupt half-line JSON without newline -> re-init -> commit B -> re-init twice
    ck_a = tmp_path / "ck_a"
    rec1 = _make_case_record("c1", "pair_1", "rk_1")
    rec2 = _make_case_record("c2", "pair_2", "rk_2")
    s1 = _mk_store(ck_a)
    s1.commit_attempt(_mk_result(rec1))
    log_a = s1.experiment_dir / "attempts.jsonl"
    with log_a.open("ab") as fh:
        fh.write(b'{"record_type":"attempt","pair_key":"pair_torn')

    s2 = _mk_store(ck_a)
    assert any(a.code == "truncated_tail_line" for a in s2.state.anomalies)
    s2.commit_attempt(_mk_result(rec2))

    s3 = _mk_store(ck_a)
    assert set(s3.state.latest_by_pair.keys()) == {"pair_1", "pair_2"}
    assert any(a.code == "truncated_tail_line" for a in s3.state.anomalies)
    s4 = _mk_store(ck_a)
    assert set(s4.state.latest_by_pair.keys()) == {"pair_1", "pair_2"}
    assert sum(1 for a in s4.state.anomalies if a.code == "truncated_tail_line") == 1

    # Case B: strip A's trailing newline -> re-init -> commit B -> re-init twice
    ck_b = tmp_path / "ck_b"
    sb1 = _mk_store(ck_b)
    sb1.commit_attempt(_mk_result(rec1))
    log_b = sb1.experiment_dir / "attempts.jsonl"
    log_b.write_bytes(log_b.read_bytes().rstrip(b"\n"))

    sb2 = _mk_store(ck_b)
    assert "pair_1" in sb2.state.latest_by_pair
    sb2.commit_attempt(_mk_result(rec2))

    sb3 = _mk_store(ck_b)
    assert set(sb3.state.latest_by_pair.keys()) == {"pair_1", "pair_2"}
    sb4 = _mk_store(ck_b)
    assert set(sb4.state.latest_by_pair.keys()) == {"pair_1", "pair_2"}

    # Case C: truncated UTF-8 tail + same-case retry after recovery
    ck_c = tmp_path / "ck_c"
    sc1 = _mk_store(ck_c)
    sc1.commit_attempt(_mk_result(rec1))
    log_c = sc1.experiment_dir / "attempts.jsonl"
    with log_c.open("ab") as fh:
        fh.write(b"\xc3")

    sc2 = _mk_store(ck_c)
    assert any(a.code == "truncated_tail_line" for a in sc2.state.anomalies)
    retried = sc2.commit_attempt(_mk_result(rec1, status="scored"))
    assert retried["attempt_seq"] == 2

    sc3 = _mk_store(ck_c)
    assert sc3.state.latest_by_pair["pair_1"]["attempt_seq"] == 2
    assert len(sc3.state.history_by_pair["pair_1"]) == 2
    assert any(a.code == "truncated_tail_line" for a in sc3.state.anomalies)


@pytest.mark.slow
def test_seed_interrupt_commits_prior_case_and_mixed_bad_item_isolated(tmp_path: Path) -> None:
    """Fix #2: seed commits case 1 before case 2 interrupts; mixed bad item becomes error without aborting valid sibling."""
    # Seed KeyboardInterrupt on 2nd case -> 1st case MUST already be on disk
    seed_dir = _make_seed_dir(
        tmp_path,
        [
            ("s1", "misformalized", "demo", VAC),
            ("s2", "misformalized", "demo", VAC),
        ],
    )
    ck_seed = tmp_path / "ck_seed_int"
    ok_decl = DeclAuditResult(
        decl_name="demo",
        file_path="s1.lean",
        lifecycle_stage="post-proof",
        fingerprint="fp1",
        pretty_type="True",
        probe_status="complete",
        dynamic_probes=DynamicProbeSummary(probe_status="complete"),
        findings=[_finding()],
    )
    seen = {"n": 0}

    def fake_seed_interrupt(fp, probe, cfg, pcfg, **kwargs):
        seen["n"] += 1
        if seen["n"] == 2:
            raise KeyboardInterrupt("stop on second seed case")
        return ([ok_decl], 0, [])

    with (
        patch("lean_faith.bench._audit_extracted_file", side_effect=fake_seed_interrupt),
        pytest.raises(KeyboardInterrupt),
    ):
        run_seed_benchmark(seed_dir=seed_dir, ablation="kernel", checkpoint_path=ck_seed)

    logs = list(ck_seed.rglob("attempts.jsonl"))
    assert logs and len(logs[0].read_text(encoding="utf-8").strip().splitlines()) == 1

    # Seed extract_files_batch RuntimeError -> commits per-case error without crashing
    ck_ext = tmp_path / "ck_seed_ext_err"
    captured_ext: list[CanonicalBenchRun] = []
    with patch("lean_faith.bench.extract_files_batch", side_effect=RuntimeError("extract boom")):
        m_ext, rows_ext = run_seed_benchmark(
            seed_dir=seed_dir,
            ablation="kernel",
            checkpoint_path=ck_ext,
            on_canonical_run=captured_ext.append,
        )
    assert m_ext is not None and m_ext.errors == 2 and len(rows_ext) == 2
    assert all(r.terminal_status == "error" for r in captured_ext[0].results)

    # Seed extract_files_batch KeyboardInterrupt MUST NOT be swallowed
    with (
        patch("lean_faith.bench.extract_files_batch", side_effect=KeyboardInterrupt("extract stop")),
        pytest.raises(KeyboardInterrupt),
    ):
        run_seed_benchmark(seed_dir=seed_dir, ablation="kernel", checkpoint_path=tmp_path / "ck_ext_ki")

    # Mixed missing formal_code + valid sibling -> bad item error, valid item scored
    mixed_path = tmp_path / "mixed_bad.json"
    mixed_path.write_text(
        json.dumps(
            [
                {"id": "bad_no_code", "label": "misformalized", "informal_spec": "s", "decl_root": "demo"},
                {"id": "bad_label", "label": "unknown", "informal_spec": "s", "decl_root": "demo", "formal_code": VAC},
                {"id": "good_case", "label": "misformalized", "informal_spec": "s", "decl_root": "demo", "formal_code": VAC},
            ]
        ),
        encoding="utf-8",
    )
    captured_mix: list[CanonicalBenchRun] = []
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_v2_return(AuditReport(target="T.lean", results=[ok_decl]))):
        m_mix, rows_mix = run_mixed_benchmark(
            mixed_path,
            total_limit=3,
            ablation="kernel",
            on_canonical_run=captured_mix.append,
        )
    assert m_mix is not None and m_mix.errors == 2 and m_mix.tp == 1
    assert len(rows_mix) == 3
    by_id = {r.case_id: r.terminal_status for r in captured_mix[0].results}
    assert by_id == {"bad_no_code": "error", "bad_label": "error", "good_case": "scored"}


@pytest.mark.slow
def test_fatal_report_preserves_lsg001_and_missing_layers_not_scored(tmp_path: Path) -> None:
    """Fix #3: fatal AuditReportV2 keeps error + LSG001/high/flagged; empty or missing required layers are never scored."""
    from test_result_contract import build_fatal_failure_report

    rec = _make_case_record("c_fatal", "pair_fatal", "rk_fatal")
    fatal_rep = build_fatal_failure_report()
    cr = build_canonical_case_result(
        case_record=rec,
        requested_mode="kernel",
        experiment_key="exp_fatal",
        flag_threshold=Severity.WARN,
        report_v2=fatal_rep,
    )
    assert cr.terminal_status == "error"
    assert cr.outcome is None
    assert "LSG001" in cr.rules_triggered
    assert cr.max_severity == "high"
    assert cr.flagged is True
    row = project_legacy_row(cr)
    assert "outcome" not in row
    assert "LSG001" in row["rules_triggered"]

    # Empty execution records -> incomplete, NEVER scored
    cr_empty = build_canonical_case_result(
        case_record=rec,
        requested_mode="kernel",
        experiment_key="exp_empty",
        flag_threshold=Severity.WARN,
    )
    assert cr_empty.terminal_status == "incomplete"
    assert cr_empty.outcome is None
    assert "no_execution_records" in cr_empty.reason_codes

    # Missing L3 in llm mode -> incomplete, NEVER scored
    l1_only_decl = DeclAuditResult(
        decl_name="demo",
        file_path="T.lean",
        lifecycle_stage="post-proof",
        fingerprint="fp1",
        pretty_type="True",
        probe_status="complete",
        dynamic_probes=DynamicProbeSummary(ran=True, probe_status="complete"),
    )
    l1_l2_v2, l1_l2_v1 = _wrap_v2_pair(AuditReport(target="T.lean", results=[l1_only_decl]))
    cr_no_l3 = build_canonical_case_result(
        case_record=rec,
        requested_mode="llm",
        experiment_key="exp_nol3",
        flag_threshold=Severity.WARN,
        report_v2=l1_l2_v2,
        report_v1=l1_l2_v1,
        matched_results=[l1_only_decl],
    )
    assert cr_no_l3.terminal_status == "incomplete"
    assert cr_no_l3.outcome is None

    # Explicit abstain in llm mode -> abstain
    abs_decl = DeclAuditResult(
        decl_name="demo",
        file_path="T.lean",
        lifecycle_stage="post-proof",
        fingerprint="fp1",
        pretty_type="True",
        probe_status="complete",
        dynamic_probes=DynamicProbeSummary(ran=True, probe_status="complete"),
        llm_verdict=LLMVerdict(
            ran=True,
            model="local-double",
            verdict="UNDECIDABLE",
            stage_status="abstained",
            abstain_reason="no_majority",
            summary="split vote",
        ),
    )
    from lean_faith.audit_policy import resolve_effective_policy
    from lean_faith.pipeline import AuditConfig, AuditRequest, build_v2_report_from_v1

    abs_req = AuditRequest(
        target=tmp_path / "T.lean",
        config=AuditConfig(decl_name="demo", run_probes=True, run_llm=True, use_cache=False),
        mode="audit",
    )
    abs_v1 = AuditReport(target="T.lean", results=[abs_decl])
    abs_v2 = build_v2_report_from_v1(abs_v1, resolve_effective_policy("audit"), request=abs_req)
    cr_abs = build_canonical_case_result(
        case_record=rec,
        requested_mode="llm",
        experiment_key="exp_abs",
        flag_threshold=Severity.WARN,
        report_v2=abs_v2,
        report_v1=abs_v1,
        matched_results=[abs_decl],
    )
    assert cr_abs.terminal_status == "abstain"
    assert cr_abs.outcome is None

    # Real Lean + local parity: mixed & seed do NOT call build_v2_report_from_v1
    mix_sample = sample(tmp_path, name="demo", code=VAC, label="misformalized")
    seed_dir = _make_seed_dir(tmp_path, [("s_real", "misformalized", "demo", VAC)])
    captured_m: list[CanonicalBenchRun] = []
    captured_s: list[CanonicalBenchRun] = []
    with patch(
        "lean_faith.pipeline.build_v2_report_from_v1",
        side_effect=AssertionError("real bench execution must not call build_v2_report_from_v1"),
    ):
        run_mixed_benchmark(mix_sample, total_limit=1, ablation="kernel", on_canonical_run=captured_m.append)
        run_seed_benchmark(seed_dir=seed_dir, ablation="kernel", on_canonical_run=captured_s.append)
    assert captured_m[0].results[0].terminal_status == "scored"
    assert captured_s[0].results[0].terminal_status == "scored"
    assert captured_m[0].results[0].rules_triggered == captured_s[0].results[0].rules_triggered
    assert captured_m[0].results[0].actual_execution_layer == "lean_kernel"
    assert captured_s[0].results[0].actual_execution_layer == "lean_kernel"


@pytest.mark.slow
def test_cli_redaction_checkpoint_and_retry_failed(tmp_path: Path) -> None:
    """Fix #4: CLI bench wires --checkpoint/--retry-failed across datasets and never leaks raw errors in digest_only."""
    from typer.testing import CliRunner

    from lean_faith.bench_checkpoint import redact_bench_output_payload
    from lean_faith.cli import app

    runner = CliRunner()
    sample_path = sample(tmp_path)
    ck = tmp_path / "ck_cli"
    out_json = tmp_path / "out.json"
    marker = "UNIQUE_RUNTIME_SECRET_MARKER_987654"

    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=RuntimeError(marker)):
        res = runner.invoke(
            app,
            [
                "bench",
                "--dataset",
                "mixed",
                "--sample-file",
                str(sample_path),
                "--ablation",
                "static",
                "--checkpoint",
                str(ck),
                "--out",
                str(out_json),
            ],
        )
    assert res.exit_code == 0, res.output
    assert ck.exists() and list(ck.rglob("attempts.jsonl"))
    assert marker not in res.output
    out_text = out_json.read_text(encoding="utf-8")
    assert marker not in out_text
    out_data = json.loads(out_text)
    assert out_data["retention"] == "digest_only"
    assert out_data["redaction_applied"] is True
    for p_file in ck.rglob("*"):
        if p_file.is_file():
            assert marker not in p_file.read_text(encoding="utf-8", errors="replace")

    # replay_allowed still strips credentials
    replay = redact_bench_output_payload(
        {"informal_spec": "keep me", "api_key": "sk-secret", "details": [{"access_token": "tok"}]},
        retention="replay_allowed",
    )
    assert replay["informal_spec"] == "keep me"
    assert "api_key" not in replay
    assert "access_token" not in replay["details"][0]


def test_d3_loader_rejects_mismatched_keys_and_tracks_missing_cases(tmp_path: Path) -> None:
    """Fix #5: load_canonical_run_for_d3 rejects mismatched resume_key and flags uncommitted missing_cases."""
    ck = tmp_path / "ck_d3"
    rec1 = _make_case_record("c1", "pair_1", "rk_old")
    rec2 = _make_case_record("c2", "pair_2", "rk_2")
    store = _mk_store(ck)
    store.commit_attempt(_mk_result(rec1))

    # Mismatched resume_key for same pair_key -> rejected_reuse, summary_allowed=False
    rec1_new_rk = _make_case_record("c1", "pair_1", "rk_new")
    bad_rk_run = load_canonical_run_for_d3(
        store.experiment_dir,
        ordered_case_records=[rec1_new_rk],
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
    )
    assert bad_rk_run.results == []
    assert bad_rk_run.summary_allowed is False
    assert len(bad_rk_run.rejected_reuse) == 1
    assert "resume_key_mismatch" in bad_rk_run.rejected_reuse[0]["reasons"]

    # Uncommitted record with include_pending=False -> missing_cases populated, summary_allowed=False
    inc_run = load_canonical_run_for_d3(
        store.experiment_dir,
        ordered_case_records=[rec1, rec2],
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
        include_pending=False,
    )
    assert len(inc_run.results) == 1
    assert inc_run.pending_cases == []
    assert len(inc_run.missing_cases) == 1
    assert inc_run.missing_cases[0]["pair_key"] == "pair_2"
    assert inc_run.summary_allowed is False


def test_c1_static_target_error_preserves_lean_static_error() -> None:
    """Fix #6: static mode target_error keeps execution_mode='lean_static_error' and incomplete_batch_scope."""
    from lean_faith.target_resolution import INCOMPLETE_BATCH_SCOPE

    rec = _make_case_record("c_t", "pair_t", "rk_t")
    cr = build_canonical_case_result(
        case_record=rec,
        requested_mode="static",
        experiment_key="exp_t",
        flag_threshold=Severity.WARN,
        target_error=True,
        raw_error=INCOMPLETE_BATCH_SCOPE,
        extra_meta={"target_status": "error"},
    )
    assert cr.actual_execution_layer == "lean_static_error"
    assert cr.outcome is None
    assert INCOMPLETE_BATCH_SCOPE in cr.reason_codes
    row = project_legacy_row(cr)
    assert row["execution_mode"] == "lean_static_error"
    assert row["target_status"] == "error"
    assert "outcome" not in row
    assert INCOMPLETE_BATCH_SCOPE in row["error"]


def test_checkpoint_identity_missing_meta_wrong_mode_dup_case_id_and_conflict(tmp_path: Path) -> None:
    """Follow-up #1: unify identity & conflict checks across load_experiment_state, check_reusable_attempt, and D3."""
    import hashlib

    from lean_faith.bench_checkpoint import check_reusable_attempt

    rec_ok = _make_case_record("c_ok", "pair_ok", "rk_ok", label="aligned")
    rec_target = _make_case_record("c1", "pair_001", "rk_001", label="aligned")

    # 1. Missing experiment.json -> valid_meta=False, summary_allowed=False, D3 refuses summary
    st_miss = _mk_store(tmp_path / "missing_meta")
    st_miss.commit_attempt(_mk_result(rec_target))
    (st_miss.experiment_dir / "experiment.json").unlink()
    loaded_miss = load_experiment_state(
        st_miss.experiment_dir, expected_experiment_key="exp_abc1234567890", expected_mode="kernel"
    )
    assert loaded_miss.valid_meta is False
    assert loaded_miss.summary_allowed is False
    assert loaded_miss.latest_by_pair == {}
    assert any(a.code == "missing_experiment_meta" for a in loaded_miss.anomalies)
    d3_miss = load_canonical_run_for_d3(
        st_miss.experiment_dir,
        ordered_case_records=[rec_target],
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
    )
    assert d3_miss.summary_allowed is False

    # 2. Artifact requested_mode tampered to static (with updated sha) -> rejected from latest_by_pair; unrelated kept
    st_mode = _mk_store(tmp_path / "wrong_mode")
    st_mode.commit_attempt(_mk_result(rec_ok))
    ent_bad = st_mode.commit_attempt(_mk_result(rec_target))
    art_path = st_mode.experiment_dir / ent_bad["artifact_ref"]
    art_obj = json.loads(art_path.read_text(encoding="utf-8"))
    art_obj["requested_mode"] = "static"
    art_bytes = json.dumps(art_obj).encode("utf-8")
    art_path.write_bytes(art_bytes)
    new_sha = "sha256:" + hashlib.sha256(art_bytes).hexdigest()
    log_mode = st_mode.experiment_dir / "attempts.jsonl"
    new_lines = []
    for line in log_mode.read_text(encoding="utf-8").splitlines():
        row = json.loads(line)
        if row.get("pair_key") == "pair_001":
            row["artifact_sha256"] = new_sha
        new_lines.append(json.dumps(row))
    log_mode.write_text("\n".join(new_lines) + "\n", encoding="utf-8")

    loaded_mode = load_experiment_state(
        st_mode.experiment_dir, expected_experiment_key="exp_abc1234567890", expected_mode="kernel"
    )
    assert "pair_001" not in loaded_mode.latest_by_pair
    assert "pair_ok" in loaded_mode.latest_by_pair
    assert any(a.code == "artifact_metadata_mismatch" for a in loaded_mode.anomalies)
    d3_mode = load_canonical_run_for_d3(
        st_mode.experiment_dir,
        ordered_case_records=[rec_ok, rec_target],
        expected_experiment_key="exp_abc1234567890",
        expected_mode="kernel",
    )
    assert d3_mode.summary_allowed is False
    assert [r.pair_key for r in d3_mode.results] == ["pair_ok"]

    # 3. Duplicate line with changed case_id -> NOT idempotent, becomes conflict, excluded from latest_by_pair
    st_dupid = _mk_store(tmp_path / "dup_id")
    st_dupid.commit_attempt(_mk_result(rec_ok))
    st_dupid.commit_attempt(_mk_result(rec_target))
    log_dupid = st_dupid.experiment_dir / "attempts.jsonl"
    target_line = next(
        line for line in log_dupid.read_text(encoding="utf-8").splitlines() if json.loads(line)["pair_key"] == "pair_001"
    )
    dup_changed = json.loads(target_line)
    dup_changed["case_id"] = "fake"
    with log_dupid.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(dup_changed) + "\n")

    loaded_dupid = load_experiment_state(
        st_dupid.experiment_dir, expected_experiment_key="exp_abc1234567890", expected_mode="kernel"
    )
    assert loaded_dupid.duplicate_count == 0
    assert loaded_dupid.summary_allowed is False
    assert "pair_001" not in loaded_dupid.latest_by_pair
    assert "pair_ok" in loaded_dupid.latest_by_pair
    assert any(c["code"] == "attempt_digest_conflict" for c in loaded_dupid.conflicts)
    assert "pair_001" in loaded_dupid.history_by_pair

    # 4. Truly identical duplicate remains idempotent
    st_same = _mk_store(tmp_path / "dup_same")
    st_same.commit_attempt(_mk_result(rec_target))
    log_same = st_same.experiment_dir / "attempts.jsonl"
    orig_line = log_same.read_text(encoding="utf-8").splitlines()[0]
    with log_same.open("a", encoding="utf-8") as fh:
        fh.write(orig_line + "\n")
    loaded_same = load_experiment_state(
        st_same.experiment_dir, expected_experiment_key="exp_abc1234567890", expected_mode="kernel"
    )
    assert loaded_same.duplicate_count == 1
    assert loaded_same.summary_allowed is True
    assert "pair_001" in loaded_same.latest_by_pair

    # 5. Same-seq conflicting digest -> excluded from latest_by_pair, history preserved, unrelated kept
    st_conf = _mk_store(tmp_path / "conflict")
    st_conf.commit_attempt(_mk_result(rec_ok))
    st_conf.commit_attempt(_mk_result(rec_target))
    log_conf = st_conf.experiment_dir / "attempts.jsonl"
    t_line = next(
        line for line in log_conf.read_text(encoding="utf-8").splitlines() if json.loads(line)["pair_key"] == "pair_001"
    )
    bad_row = json.loads(t_line)
    bad_row["artifact_sha256"] = "sha256:" + "0" * 64
    with log_conf.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(bad_row) + "\n")
    loaded_conf = load_experiment_state(
        st_conf.experiment_dir, expected_experiment_key="exp_abc1234567890", expected_mode="kernel"
    )
    assert loaded_conf.summary_allowed is False
    assert "pair_001" not in loaded_conf.latest_by_pair
    assert "pair_ok" in loaded_conf.latest_by_pair
    assert len(loaded_conf.conflicts) == 1
    assert "pair_001" in loaded_conf.history_by_pair

    # 6. check_reusable_attempt enforces case_id, pair_key, and _artifact requested_mode
    good_entry = loaded_same.latest_by_pair["pair_001"]
    bad_art_entry = {**good_entry, "_artifact": {**good_entry["_artifact"], "requested_mode": "static"}}
    assert check_reusable_attempt(
        bad_art_entry, case_record=rec_target, mode="kernel", experiment_key="exp_abc1234567890"
    ) == (False, "mode_mismatch")
    assert check_reusable_attempt(
        good_entry, case_record={**rec_target, "case_id": "other"}, mode="kernel", experiment_key="exp_abc1234567890"
    ) == (False, "case_id_mismatch")


def test_explicit_retry_summary_consistency_across_run_restart_and_d3(tmp_path: Path) -> None:
    """Follow-up #2: explicit retry intent does not poison summary_allowed once committed; matches restart & D3."""
    from rich.console import Console

    def _make_decl(status: str) -> DeclAuditResult:
        return DeclAuditResult(
            decl_name="demo",
            file_path="T.lean",
            lifecycle_stage="post-proof",
            fingerprint="fp",
            pretty_type="True",
            probe_status=status,
            dynamic_probes=DynamicProbeSummary(
                ran=True,
                probe_status=status,
                incomplete_reasons=["timeout"] if status == "incomplete" else [],
            ),
        )

    runs: list[CanonicalBenchRun] = []
    opts = dict(
        console=Console(quiet=True),
        sample_path=sample(tmp_path),
        total_limit=1,
        ablation="kernel",
        checkpoint_path=tmp_path / "ck",
        on_canonical_run=runs.append,
        toolchain={"lean": "fake", "digest": "tc"},
        git_info={"commit": "42"},
        lockfile_info={"digest": "lock"},
        manifest_dir=tmp_path / "manifest",
    )

    # 1. Initial incomplete commit
    with patch(
        "lean_faith.bench.audit_v2_with_v1",
        side_effect=_fake_v2_return(AuditReport(target="T.lean", results=[_make_decl("incomplete")])),
    ) as m1:
        run_mixed_benchmark(**opts, retry_failed=False, implementation_info={"available": True, "digest": "sha256:" + "a" * 64})
    assert m1.call_count == 1
    assert runs[-1].results[0].terminal_status == "incomplete"
    assert runs[-1].results[0].attempt_seq == 1
    assert runs[-1].summary_allowed is True

    # 2. Explicit retry succeeds -> scored seq=2, summary_allowed matches restart & D3, history/anomaly kept
    with patch(
        "lean_faith.bench.audit_v2_with_v1",
        side_effect=_fake_v2_return(AuditReport(target="T.lean", results=[_make_decl("complete")])),
    ) as m2:
        run_mixed_benchmark(**opts, retry_failed=True, implementation_info={"available": True, "digest": "sha256:" + "a" * 64})
    assert m2.call_count == 1
    retry_run = runs[-1]
    pk = retry_run.results[0].pair_key
    assert retry_run.results[0].terminal_status == "scored"
    assert retry_run.results[0].attempt_seq == 2
    assert retry_run.summary_allowed is True
    assert retry_run.rejected_reuse == []
    assert [e["attempt_seq"] for e in retry_run.attempt_history[pk]] == [1, 2]
    assert any(a["code"] == "explicit_retry_requested" for a in retry_run.anomalies)

    # 3. Immediate restart -> zero calls, same scored seq=2, summary_allowed=True
    with patch(
        "lean_faith.bench.audit_v2_with_v1",
        side_effect=AssertionError("must reuse committed scored attempt"),
    ):
        run_mixed_benchmark(**opts, retry_failed=False, implementation_info={"available": True, "digest": "sha256:" + "a" * 64})
    restart_run = runs[-1]
    assert restart_run.results[0].terminal_status == "scored"
    assert restart_run.results[0].attempt_seq == 2
    assert restart_run.summary_allowed is True

    # 4. D3 read-only load matches summary_allowed=True
    _, cases_recs = read_bench_manifest(tmp_path / "manifest")
    exp_dir = resolve_experiment_dir(tmp_path / "ck", "kernel", retry_run.experiment_key)
    d3_run = load_canonical_run_for_d3(
        exp_dir,
        ordered_case_records=cases_recs,
        expected_experiment_key=retry_run.experiment_key,
        expected_mode="kernel",
    )
    assert d3_run.summary_allowed is True
    assert d3_run.results[0].terminal_status == "scored"
    assert d3_run.results[0].attempt_seq == 2

    # 5. Changing implementation digest switches experiment_key and recomputes at seq=1
    with patch(
        "lean_faith.bench.audit_v2_with_v1",
        side_effect=_fake_v2_return(AuditReport(target="T.lean", results=[_make_decl("complete")])),
    ) as m4:
        run_mixed_benchmark(**opts, retry_failed=False, implementation_info={"available": True, "digest": "sha256:" + "b" * 64})
    assert m4.call_count == 1
    assert runs[-1].experiment_key != retry_run.experiment_key
    assert runs[-1].results[0].attempt_seq == 1
    assert runs[-1].summary_allowed is True


def test_multi_decl_terminal_status_order_independent() -> None:
    """Follow-up #3: multi-decl LLM terminal state, verdict, findings, usage, and reason_codes are order-independent."""
    rec = _make_case_record("c_multi", "pair_multi", "rk_multi", label="aligned")

    def _decl(
        name: str,
        verdict: str,
        stage_status: str,
        *,
        ran: bool = True,
        findings: list[Finding] | None = None,
        abstain_reason: str | None = None,
        error_reason: str | None = None,
        tok_in: int = 10,
        tok_out: int = 2,
    ) -> DeclAuditResult:
        return DeclAuditResult(
            decl_name=name,
            file_path="T.lean",
            lifecycle_stage="post-proof",
            fingerprint=f"fp_{name}",
            pretty_type="True",
            probe_status="complete",
            dynamic_probes=DynamicProbeSummary(ran=True, probe_status="complete"),
            findings=list(findings or []),
            llm_verdict=LLMVerdict(
                ran=ran,
                verdict=verdict,
                stage_status=stage_status,
                abstain_reason=abstain_reason,
                error_reason=error_reason,
                prompt_tokens=tok_in if ran else 0,
                completion_tokens=tok_out if ran else 0,
                model_calls=1 if ran else 0,
            ),
        )

    for status, expected_term, expected_reason in (
        ("abstained", "abstain", "llm_undecidable"),
        ("error", "error", "model_error"),
    ):
        ds = [
            _decl("a", "ALIGNED", "completed", findings=[_finding("LSG201")]),
            _decl("b", "UNDECIDABLE", status),
        ]
        # Direct matched_results path in both orders
        r_fwd = build_canonical_case_result(
            case_record=rec, requested_mode="llm", experiment_key="E", flag_threshold=Severity.WARN, matched_results=ds
        )
        r_rev = build_canonical_case_result(
            case_record=rec,
            requested_mode="llm",
            experiment_key="E",
            flag_threshold=Severity.WARN,
            matched_results=ds[::-1],
        )
        for cr in (r_fwd, r_rev):
            assert cr.terminal_status == expected_term
            assert cr.llm_verdict == "UNDECIDABLE"
            assert cr.outcome is None
            assert cr.rules_triggered == ["LSG201"]
            assert cr.usage["total_new_tokens"] == 24
            assert expected_reason in cr.reason_codes
        assert r_fwd.canonical_comparable_dict() == r_rev.canonical_comparable_dict()

        # Sealed report_v1 -> build_v2_report_from_v1 path in both orders
        v1_fwd = AuditReport(target="T.lean", results=ds)
        v1_rev = AuditReport(target="T.lean", results=ds[::-1])
        s_fwd = build_canonical_case_result(
            case_record=rec, requested_mode="llm", experiment_key="E", flag_threshold=Severity.WARN, report_v1=v1_fwd
        )
        s_rev = build_canonical_case_result(
            case_record=rec, requested_mode="llm", experiment_key="E", flag_threshold=Severity.WARN, report_v1=v1_rev
        )
        for cr in (s_fwd, s_rev):
            assert cr.terminal_status == expected_term
            assert cr.llm_verdict == "UNDECIDABLE"
            assert cr.outcome is None
            assert cr.rules_triggered == ["LSG201"]
            assert cr.usage["total_new_tokens"] == 24
        assert s_fwd.canonical_comparable_dict() == s_rev.canonical_comparable_dict()

    # Unexecuted decl paired with ALIGNED decl must NOT become scored (both orders)
    ds_unrun = [
        _decl("a", "ALIGNED", "completed", ran=True),
        _decl("b", "ALIGNED", "skipped", ran=False),
    ]
    for ordered in (ds_unrun, ds_unrun[::-1]):
        cr = build_canonical_case_result(
            case_record=rec,
            requested_mode="llm",
            experiment_key="E",
            flag_threshold=Severity.WARN,
            report_v1=AuditReport(target="T.lean", results=ordered),
        )
        assert cr.terminal_status == "incomplete"
        assert cr.outcome is None
        assert "llm_not_run" in cr.reason_codes


def test_seed_fallback_legacy_projection_redacted_and_excluded_from_scoring() -> None:
    """Follow-up #4: seed fallback rows keep verdict/elab_error, omit outcome, and do not enter main scoring."""
    from lean_faith.bench_checkpoint import project_legacy_metrics

    rec = _make_case_record("c_sfb", "pair_sfb", "rk_sfb", label="aligned")
    cr_static = build_canonical_case_result(
        case_record=rec,
        requested_mode="static",
        experiment_key="E",
        flag_threshold=Severity.WARN,
        fallback_mode="static_text_fallback",
        stage_reasons=["elab_error"],
    )
    assert cr_static.terminal_status == "fallback"
    row_digest = project_legacy_row(cr_static, is_seed=True, elab_error_detail="unknown id SECRET")
    assert row_digest["execution_mode"] == "static_text_fallback"
    assert row_digest["verdict"] == "STATIC_CLEAN"
    assert row_digest["probe_status"] == "skipped"
    assert row_digest["elab_error"] == "elab_error"
    assert "unknown id" not in str(row_digest["elab_error"])
    assert "outcome" not in row_digest
    assert "error" not in row_digest

    m = project_legacy_metrics(
        dataset="seed_v0",
        total=1,
        legacy_rows=[row_digest],
        ablation_mode="static",
        project_split="all",
        flag_threshold="warn",
    )
    assert (m.tp, m.fp, m.tn, m.fn, m.errors) == (0, 0, 0, 0, 0)

    # replay_allowed keeps explicit elab_error_detail while still omitting outcome
    cr_replay = build_canonical_case_result(
        case_record=rec,
        requested_mode="static",
        experiment_key="E",
        flag_threshold=Severity.WARN,
        retention="replay_allowed",
        fallback_mode="static_text_fallback",
        stage_reasons=["elab_error"],
    )
    row_replay = project_legacy_row(cr_replay, is_seed=True, elab_error_detail="unknown id")
    assert row_replay["elab_error"] == "unknown id"
    assert "outcome" not in row_replay


@pytest.mark.slow
def test_recover_again_missing_corrupt_conflict_and_wrongmode(tmp_path: Path) -> None:
    """Re-run durability: missing artifact skips reserved seq, corrupt isolates to _r2, conflict blocks rerun."""
    import hashlib

    from rich.console import Console

    def _mk_sample(subdir: str, name: str = "demo") -> Path:
        d = tmp_path / subdir
        d.mkdir(parents=True, exist_ok=True)
        return sample(d, name=name, code=VAC, label="misformalized")

    def _run_mixed(
        *,
        sample_path: Path,
        checkpoint_dir: Path,
        manifest_dir: Path,
        total_limit: int,
    ) -> tuple[CanonicalBenchRun, Path, int]:
        runs: list[CanonicalBenchRun] = []

        def _fake_audit(req, policy=None):
            target_decl = getattr(req.config, "decl_name", None) or "demo"
            d = DeclAuditResult(
                decl_name=target_decl,
                file_path="T.lean",
                lifecycle_stage="post-proof",
                fingerprint=f"fp_{target_decl}",
                pretty_type="True",
                probe_status="complete",
                dynamic_probes=DynamicProbeSummary(ran=True, probe_status="complete"),
            )
            return _wrap_v2_pair(AuditReport(target="T.lean", results=[d]), req=req, policy=policy)

        with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_audit) as mocked:
            run_mixed_benchmark(
                sample_path,
                console=Console(quiet=True),
                total_limit=total_limit,
                ablation="kernel",
                checkpoint_path=checkpoint_dir,
                on_canonical_run=runs.append,
                toolchain={"lean": "fake", "digest": "tc"},
                git_info={"commit": "42"},
                lockfile_info={"digest": "lock"},
                implementation_info={"available": True, "digest": "sha256:" + "a" * 64},
                manifest_dir=manifest_dir,
            )
        run = runs[-1]
        exp_dir = resolve_experiment_dir(checkpoint_dir, "kernel", run.experiment_key)
        if run.experiment_dir:
            exp_dir = checkpoint_dir / "kernel" / run.experiment_dir
        return run, exp_dir, mocked.call_count

    def _d3(exp_dir: Path, manifest_dir: Path, run: CanonicalBenchRun) -> CanonicalBenchRun:
        _, case_recs = read_bench_manifest(manifest_dir)
        return load_canonical_run_for_d3(
            exp_dir,
            ordered_case_records=case_recs,
            expected_experiment_key=run.experiment_key,
            expected_mode="kernel",
        )

    # 1. missing_art: delete attempt_0001.json while keeping log -> recompute allocates seq=2, restart reuses seq=2
    sp_miss = _mk_sample("miss_src")
    ck_miss = tmp_path / "miss_ck"
    mf_miss = tmp_path / "miss_mf"
    r0, dir0, c0 = _run_mixed(sample_path=sp_miss, checkpoint_dir=ck_miss, manifest_dir=mf_miss, total_limit=1)
    assert c0 == 1 and r0.summary_allowed is True and [r.attempt_seq for r in r0.results] == [1]
    log_miss = dir0 / "attempts.jsonl"
    line1_before = log_miss.read_text(encoding="utf-8").splitlines()[0]
    art1_ref = json.loads(line1_before)["artifact_ref"]
    (dir0 / art1_ref).unlink()

    r1, dir1, c1 = _run_mixed(sample_path=sp_miss, checkpoint_dir=ck_miss, manifest_dir=mf_miss, total_limit=1)
    assert dir1 == dir0
    assert c1 == 1
    assert r1.summary_allowed is True
    assert [r.attempt_seq for r in r1.results] == [2]
    log_lines = log_miss.read_text(encoding="utf-8").splitlines()
    assert log_lines[0] == line1_before
    assert "attempt_0002.json" in json.loads(log_lines[1])["artifact_ref"]
    d3_1 = _d3(dir1, mf_miss, r1)
    assert d3_1.summary_allowed is True and [r.attempt_seq for r in d3_1.results] == [2]
    assert any(a["code"] == "missing_artifact" for a in d3_1.anomalies)

    r2, dir2, c2 = _run_mixed(sample_path=sp_miss, checkpoint_dir=ck_miss, manifest_dir=mf_miss, total_limit=1)
    assert dir2 == dir0 and c2 == 0 and r2.summary_allowed is True and [r.attempt_seq for r in r2.results] == [2]
    d3_2 = _d3(dir2, mf_miss, r2)
    assert d3_2.summary_allowed is True and [r.attempt_seq for r in d3_2.results] == [2]

    # 2a. corrupt_art (tampered bytes -> artifact_sha256_mismatch): isolates to _r2, original untouched
    sp_cor = _mk_sample("cor_src")
    ck_cor = tmp_path / "cor_ck"
    mf_cor = tmp_path / "cor_mf"
    r0, dir0, c0 = _run_mixed(sample_path=sp_cor, checkpoint_dir=ck_cor, manifest_dir=mf_cor, total_limit=1)
    assert c0 == 1 and [r.attempt_seq for r in r0.results] == [1]
    log_cor = dir0 / "attempts.jsonl"
    art_cor = dir0 / json.loads(log_cor.read_text(encoding="utf-8").splitlines()[0])["artifact_ref"]
    art_cor.write_bytes(b"invalid")
    orig_log_bytes = log_cor.read_bytes()
    orig_art_bytes = art_cor.read_bytes()

    r1, dir1, c1 = _run_mixed(sample_path=sp_cor, checkpoint_dir=ck_cor, manifest_dir=mf_cor, total_limit=1)
    assert dir1.name == f"{dir0.name}_r2"
    assert log_cor.read_bytes() == orig_log_bytes
    assert art_cor.read_bytes() == orig_art_bytes
    assert c1 == 1 and r1.summary_allowed is True and [r.attempt_seq for r in r1.results] == [1]
    assert any(a["code"] == "artifact_sha256_mismatch" for a in r1.anomalies)
    d3_1 = _d3(dir1, mf_cor, r1)
    assert d3_1.summary_allowed is True and [r.attempt_seq for r in d3_1.results] == [1]

    r2, dir2, c2 = _run_mixed(sample_path=sp_cor, checkpoint_dir=ck_cor, manifest_dir=mf_cor, total_limit=1)
    assert dir2 == dir1 and c2 == 0 and r2.summary_allowed is True and [r.attempt_seq for r in r2.results] == [1]
    d3_2 = _d3(dir2, mf_cor, r2)
    assert d3_2.summary_allowed is True and [r.attempt_seq for r in d3_2.results] == [1]

    # 2b. corrupt_art (invalid JSON with matching sha -> corrupt_artifact): also isolates to _r2
    sp_jcor = _mk_sample("jcor_src")
    ck_jcor = tmp_path / "jcor_ck"
    mf_jcor = tmp_path / "jcor_mf"
    _, jdir0, jc0 = _run_mixed(sample_path=sp_jcor, checkpoint_dir=ck_jcor, manifest_dir=mf_jcor, total_limit=1)
    assert jc0 == 1
    jlog = jdir0 / "attempts.jsonl"
    jrow = json.loads(jlog.read_text(encoding="utf-8").splitlines()[0])
    jart = jdir0 / jrow["artifact_ref"]
    bad_json_bytes = b"{not valid json"
    jart.write_bytes(bad_json_bytes)
    jrow["artifact_sha256"] = "sha256:" + hashlib.sha256(bad_json_bytes).hexdigest()
    jlog.write_text(json.dumps(jrow) + "\n", encoding="utf-8")
    jorig_log = jlog.read_bytes()
    jorig_art = jart.read_bytes()

    jr1, jdir1, jc1 = _run_mixed(sample_path=sp_jcor, checkpoint_dir=ck_jcor, manifest_dir=mf_jcor, total_limit=1)
    assert jdir1.name == f"{jdir0.name}_r2"
    assert jlog.read_bytes() == jorig_log and jart.read_bytes() == jorig_art
    assert jc1 == 1 and jr1.summary_allowed is True and [r.attempt_seq for r in jr1.results] == [1]
    assert any(a["code"] == "corrupt_artifact" for a in jr1.anomalies)
    jd3_1 = _d3(jdir1, mf_jcor, jr1)
    assert jd3_1.summary_allowed is True and [r.attempt_seq for r in jd3_1.results] == [1]
    jr2, jdir2, jc2 = _run_mixed(sample_path=sp_jcor, checkpoint_dir=ck_jcor, manifest_dir=mf_jcor, total_limit=1)
    assert jdir2 == jdir1 and jc2 == 0 and jr2.summary_allowed is True

    # 3. wrongmode control: rejects seq=1, allocates seq=2 in same dir, D3 allows summary, restart 0 calls
    sp_wm = _mk_sample("wm_src")
    ck_wm = tmp_path / "wm_ck"
    mf_wm = tmp_path / "wm_mf"
    _, wdir0, wc0 = _run_mixed(sample_path=sp_wm, checkpoint_dir=ck_wm, manifest_dir=mf_wm, total_limit=1)
    assert wc0 == 1
    wlog = wdir0 / "attempts.jsonl"
    wrow = json.loads(wlog.read_text(encoding="utf-8").splitlines()[0])
    wart = wdir0 / wrow["artifact_ref"]
    wobj = json.loads(wart.read_text(encoding="utf-8"))
    wobj["requested_mode"] = "static"
    wbytes = json.dumps(wobj).encode("utf-8")
    wart.write_bytes(wbytes)
    wrow["artifact_sha256"] = "sha256:" + hashlib.sha256(wbytes).hexdigest()
    wlog.write_text(json.dumps(wrow) + "\n", encoding="utf-8")

    wr1, wdir1, wc1 = _run_mixed(sample_path=sp_wm, checkpoint_dir=ck_wm, manifest_dir=mf_wm, total_limit=1)
    assert wdir1 == wdir0 and wc1 == 1 and wr1.summary_allowed is True and [r.attempt_seq for r in wr1.results] == [2]
    wd3_1 = _d3(wdir1, mf_wm, wr1)
    assert wd3_1.summary_allowed is True and [r.attempt_seq for r in wd3_1.results] == [2]
    wr2, wdir2, wc2 = _run_mixed(sample_path=sp_wm, checkpoint_dir=ck_wm, manifest_dir=mf_wm, total_limit=1)
    assert wdir2 == wdir0 and wc2 == 0 and wr2.summary_allowed is True and [r.attempt_seq for r in wr2.results] == [2]

    # 4. conflict: blocks rerun with 0 audit calls, does not append log, keeps unrelated valid case
    sp_cf = tmp_path / "cf_src" / "two.json"
    sp_cf.parent.mkdir(parents=True, exist_ok=True)
    cf_items = [
        {
            "id": "ok_case",
            "label": "misformalized",
            "informal_spec": "spec ok",
            "decl_root": "ok_decl",
            "formal_code": VAC,
        },
        {
            "id": "bad_case",
            "label": "misformalized",
            "informal_spec": "spec bad",
            "decl_root": "bad_decl",
            "formal_code": VAC,
        },
    ]
    sp_cf.write_text(json.dumps(cf_items), encoding="utf-8")
    ck_cf = tmp_path / "cf_ck"
    mf_cf = tmp_path / "cf_mf"
    cr0, cdir0, cc0 = _run_mixed(sample_path=sp_cf, checkpoint_dir=ck_cf, manifest_dir=mf_cf, total_limit=2)
    assert cc0 == 2 and cr0.summary_allowed is True and len(cr0.results) == 2
    clog = cdir0 / "attempts.jsonl"
    orig_lines = clog.read_text(encoding="utf-8").splitlines()
    bad_line = next(line for line in orig_lines if json.loads(line)["case_id"] == "bad_case")
    bad_dup = json.loads(bad_line)
    bad_dup["artifact_sha256"] = "sha256:" + "0" * 64
    with clog.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(bad_dup) + "\n")
    expected_log_lines = len(orig_lines) + 1

    for _step in range(2):
        cr, cdir, cc = _run_mixed(sample_path=sp_cf, checkpoint_dir=ck_cf, manifest_dir=mf_cf, total_limit=2)
        assert cdir == cdir0
        assert cc == 0
        assert len(clog.read_text(encoding="utf-8").splitlines()) == expected_log_lines
        assert cr.summary_allowed is False
        assert [r.case_id for r in cr.results] == ["ok_case"]
        assert any(c["code"] == "attempt_digest_conflict" for c in cr.conflicts)
        assert any(
            rr["case_id"] == "bad_case" and "attempt_digest_conflict" in rr["reasons"]
            for rr in cr.rejected_reuse
        )
        cd3 = _d3(cdir, mf_cf, cr)
        assert cd3.summary_allowed is False
        assert [r.case_id for r in cd3.results] == ["ok_case"]
        assert any(c["code"] == "attempt_digest_conflict" for c in cd3.conflicts)


def test_usage_counts_only_active_model_checks(tmp_path: Path) -> None:
    """D3 item #1: usage counts only active L3 model checks (llm.audit / numeric.falsify) while preserving check attempts."""
    from test_result_contract import _make_default_policy, _make_provenance

    from lean_faith.audit_result import (
        AlignmentStatus,
        AuditReportV2,
        CheckLayer,
        CheckRun,
        CheckStatus,
        CompletenessStatus,
        Decision,
        ExecutionSource,
        TargetRef,
        TargetResult,
        Usage,
    )
    from lean_faith.audit_result import (
        TargetKind as TargetKindV2,
    )
    from lean_faith.audit_result import (
        VerificationStatus as VerifV2,
    )
    from lean_faith.bench_checkpoint import _summarize_check_runs

    def _non_model_checks() -> list[CheckRun]:
        return [
            CheckRun(
                check_id="chk_static",
                check_kind="static.rules",
                target_ids=["t1"],
                layer=CheckLayer.L1_STATIC,
                required=True,
                status=CheckStatus.COMPLETED,
                execution_source=ExecutionSource.LIVE,
                attempts=1,
            ),
            CheckRun(
                check_id="chk_probe",
                check_kind="probe.dynamic",
                target_ids=["t1"],
                layer=CheckLayer.L2_PROBE,
                required=True,
                status=CheckStatus.COMPLETED,
                execution_source=ExecutionSource.LIVE,
                attempts=2,
            ),
            CheckRun(
                check_id="chk_diff",
                check_kind="diff.equiv",
                target_ids=["t1"],
                layer=CheckLayer.L2_PROBE,
                required=False,
                status=CheckStatus.COMPLETED,
                execution_source=ExecutionSource.LIVE,
                attempts=1,
            ),
            CheckRun(
                check_id="chk_ext_axiom",
                check_kind="external.axiom_audit",
                target_ids=["t1"],
                layer=CheckLayer.EXTERNAL,
                required=False,
                status=CheckStatus.COMPLETED,
                execution_source=ExecutionSource.LIVE,
                attempts=1,
            ),
            CheckRun(
                check_id="chk_ext_sv",
                check_kind="external.safeverify",
                target_ids=["t1"],
                layer=CheckLayer.EXTERNAL,
                required=False,
                status=CheckStatus.COMPLETED,
                execution_source=ExecutionSource.LIVE,
                attempts=1,
            ),
            CheckRun(
                check_id="chk_wit",
                check_kind="verify_negation",
                target_ids=["t1"],
                layer=CheckLayer.L3_WITNESS,
                required=False,
                status=CheckStatus.COMPLETED,
                execution_source=ExecutionSource.LIVE,
                attempts=5,
            ),
        ]

    # 1. Offline checks + disabled llm.audit -> model_calls=0, per-check attempts preserved in checkpoint artifact
    offline_checks = _non_model_checks() + [
        CheckRun(
            check_id="chk_llm_off",
            check_kind="llm.audit",
            target_ids=["t1"],
            layer=CheckLayer.L3_LLM,
            required=False,
            status=CheckStatus.DISABLED,
            execution_source=ExecutionSource.NONE,
            reason_code="disabled",
            attempts=0,
        )
    ]
    summaries, exec_src, usage = _summarize_check_runs(offline_checks)
    assert exec_src == "live"
    assert usage == {
        "historical_input": None,
        "historical_output": None,
        "model_calls": 0,
        "new_input": 0,
        "new_output": 0,
        "total_new_tokens": 0,
    }
    assert [(s["check_kind"], s["attempts"]) for s in summaries] == [
        ("static.rules", 1),
        ("probe.dynamic", 2),
        ("diff.equiv", 1),
        ("external.axiom_audit", 1),
        ("external.safeverify", 1),
        ("verify_negation", 5),
        ("llm.audit", 0),
    ]

    snap = "sha256:" + "0" * 64
    rep_offline = AuditReportV2(
        run_id="run_off",
        provenance=_make_provenance(),
        targets=[
            TargetRef(
                target_id="t1",
                stable_key=snap,
                kind=TargetKindV2.DECLARATION,
                path="T.lean",
                project="p",
                full_name="demo",
                snapshot=snap,
                snapshot_complete=True,
            )
        ],
        checks=offline_checks,
        results=[
            TargetResult(
                target_id="t1",
                alignment=AlignmentStatus.ALIGNED,
                verification=VerifV2.UNVERIFIED,
                completeness=CompletenessStatus.COMPLETE,
                check_ids=[c.check_id for c in offline_checks],
            )
        ],
        policy=_make_default_policy(),
        decision=Decision(
            completeness=CompletenessStatus.COMPLETE,
            alignment=AlignmentStatus.ALIGNED,
            threshold_hit=False,
            exit_code=0,
        ),
    )
    rec = _make_case_record("c_off", "pair_off", "rk_off", label="aligned")
    cr_off = build_canonical_case_result(
        case_record=rec,
        requested_mode="kernel",
        experiment_key="exp_abc1234567890",
        flag_threshold=Severity.WARN,
        report_v2=rep_offline,
    )
    store = _mk_store(tmp_path / "ck_usage")
    ent = store.commit_attempt(cr_off)
    art = json.loads((store.experiment_dir / ent["artifact_ref"]).read_text(encoding="utf-8"))
    assert art["usage"]["model_calls"] == 0
    assert art["usage"]["total_new_tokens"] == 0
    assert [(c["check_kind"], c["attempts"]) for c in art["checks"]] == [
        ("static.rules", 1),
        ("probe.dynamic", 2),
        ("diff.equiv", 1),
        ("external.axiom_audit", 1),
        ("external.safeverify", 1),
        ("verify_negation", 5),
        ("llm.audit", 0),
    ]

    # 2. Live llm.audit + numeric.falsify -> sums only model checks (excludes static/probe/external/witness)
    live_checks = _non_model_checks() + [
        CheckRun(
            check_id="chk_llm",
            check_kind="llm.audit",
            target_ids=["t1"],
            layer=CheckLayer.L3_LLM,
            required=True,
            status=CheckStatus.COMPLETED,
            execution_source=ExecutionSource.LIVE,
            attempts=2,
            usage=Usage(new_input=50, new_output=12),
        ),
        CheckRun(
            check_id="chk_num",
            check_kind="numeric.falsify",
            target_ids=["t1"],
            layer=CheckLayer.L3_LLM,
            required=False,
            status=CheckStatus.COMPLETED,
            execution_source=ExecutionSource.LIVE,
            attempts=1,
            usage=Usage(new_input=30, new_output=7),
        ),
    ]
    _, _, usage_live = _summarize_check_runs(live_checks)
    assert usage_live == {
        "historical_input": None,
        "historical_output": None,
        "model_calls": 3,
        "new_input": 80,
        "new_output": 19,
        "total_new_tokens": 99,
    }

    # 3. Partial cache hit: llm.audit from cache + live numeric.falsify -> counts only live calls/new tokens, keeps hist
    partial_checks = _non_model_checks() + [
        CheckRun(
            check_id="chk_llm",
            check_kind="llm.audit",
            target_ids=["t1"],
            layer=CheckLayer.L3_LLM,
            required=True,
            status=CheckStatus.COMPLETED,
            execution_source=ExecutionSource.CACHE,
            attempts=0,
            usage=Usage(new_input=0, new_output=0, historical_input=30, historical_output=11),
        ),
        CheckRun(
            check_id="chk_num",
            check_kind="numeric.falsify",
            target_ids=["t1"],
            layer=CheckLayer.L3_LLM,
            required=False,
            status=CheckStatus.COMPLETED,
            execution_source=ExecutionSource.LIVE,
            attempts=1,
            usage=Usage(new_input=30, new_output=7),
        ),
    ]
    _, exec_partial, usage_partial = _summarize_check_runs(partial_checks)
    assert exec_partial == "mixed"
    assert usage_partial == {
        "historical_input": 30,
        "historical_output": 11,
        "model_calls": 1,
        "new_input": 30,
        "new_output": 7,
        "total_new_tokens": 37,
    }

    # 4. Pure cache replay with known historical usage -> zero requests, historical preserved
    cache_known = _non_model_checks() + [
        CheckRun(
            check_id="chk_llm",
            check_kind="llm.audit",
            target_ids=["t1"],
            layer=CheckLayer.L3_LLM,
            required=True,
            status=CheckStatus.COMPLETED,
            execution_source=ExecutionSource.CACHE,
            attempts=0,
            usage=Usage(new_input=0, new_output=0, historical_input=40, historical_output=15),
        ),
    ]
    _, _, usage_ck = _summarize_check_runs(cache_known)
    assert usage_ck == {
        "historical_input": 40,
        "historical_output": 15,
        "model_calls": 0,
        "new_input": 0,
        "new_output": 0,
        "total_new_tokens": 0,
    }

    # 5. Pure cache replay with unknown historical usage (or mixed known+unknown) -> historical is None
    cache_unknown = _non_model_checks() + [
        CheckRun(
            check_id="chk_llm",
            check_kind="llm.audit",
            target_ids=["t1"],
            layer=CheckLayer.L3_LLM,
            required=True,
            status=CheckStatus.COMPLETED,
            execution_source=ExecutionSource.CACHE,
            attempts=0,
            usage=Usage(new_input=0, new_output=0, historical_input=None, historical_output=None),
        ),
    ]
    _, _, usage_cu = _summarize_check_runs(cache_unknown)
    assert usage_cu == {
        "historical_input": None,
        "historical_output": None,
        "model_calls": 0,
        "new_input": 0,
        "new_output": 0,
        "total_new_tokens": 0,
    }
    cache_mixed_hist = cache_known + [
        CheckRun(
            check_id="chk_llm_2",
            check_kind="llm.audit",
            target_ids=["t2"],
            layer=CheckLayer.L3_LLM,
            required=True,
            status=CheckStatus.COMPLETED,
            execution_source=ExecutionSource.CACHE,
            attempts=0,
            usage=Usage(new_input=0, new_output=0, historical_input=None, historical_output=None),
        ),
    ]
    _, _, usage_cmh = _summarize_check_runs(cache_mixed_hist)
    assert usage_cmh["historical_input"] is None
    assert usage_cmh["historical_output"] is None
    assert usage_cmh["model_calls"] == 0

    # 6. Failed live model call still counts attempted call and new tokens
    err_checks = [
        CheckRun(
            check_id="chk_llm_err",
            check_kind="llm.audit",
            target_ids=["t1"],
            layer=CheckLayer.L3_LLM,
            required=True,
            status=CheckStatus.ERROR,
            execution_source=ExecutionSource.LIVE,
            reason_code="model_error",
            attempts=1,
            usage=Usage(new_input=15, new_output=0),
        ),
    ]
    _, _, usage_err = _summarize_check_runs(err_checks)
    assert usage_err["model_calls"] == 1
    assert usage_err["new_input"] == 15
    assert usage_err["new_output"] == 0
    assert usage_err["total_new_tokens"] == 15

    # 7. Duplicate check_id is not double-counted
    dup_llm = CheckRun(
        check_id="chk_llm_dup",
        check_kind="llm.audit",
        target_ids=["t1"],
        layer=CheckLayer.L3_LLM,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=2,
        usage=Usage(new_input=20, new_output=5),
    )
    _, _, usage_dup = _summarize_check_runs([dup_llm, dup_llm])
    assert usage_dup["model_calls"] == 2
    assert usage_dup["new_input"] == 20
    assert usage_dup["new_output"] == 5


@pytest.mark.slow
def test_short_error_strings_redacted_case_insensitively_under_digest_only(tmp_path: Path) -> None:
    """D3 redaction fix: arbitrary short identifiers are never trusted as reason codes under digest_only."""
    from typer.testing import CliRunner

    from lean_faith.bench_checkpoint import (
        _is_already_safe_error_text,
        redact_bench_output_payload,
        redact_for_retention,
        sanitize_error_info,
        sanitize_reason_code,
    )
    from lean_faith.cli import app
    from lean_faith.target_resolution import INCOMPLETE_BATCH_SCOPE

    untrusted_markers = (
        "ALPHA_TOKEN_9012",
        "private_note_7781",
        "BETA-SEG.44",
        "plain error with spaces!",
    )

    # 1. Direct helper boundary: untrusted short strings fall back; valid protocol codes remain intact.
    for marker in untrusted_markers:
        assert marker.casefold() not in sanitize_reason_code(marker, fallback="execution_error").casefold()
        assert sanitize_reason_code(marker, fallback="execution_error") == "execution_error"
        cat, codes, digest = sanitize_error_info(marker, default_category="execution_error")
        assert cat == "execution_error"
        assert codes == ["execution_error"]
        assert digest and digest.startswith("sha256:")
        assert _is_already_safe_error_text(marker) is False
        assert _is_already_safe_error_text(f"Kernel probes incomplete: {marker}") is False
        assert _is_already_safe_error_text(f"Lean kernel elaboration failed: {marker}") is False

        red_out = redact_bench_output_payload(
            {
                "details": [{"error": marker, "elab_error": marker}],
                "reason_codes": [marker],
                "stage_reasons": [marker],
            },
            retention="digest_only",
        )
        assert red_out["details"][0]["error"] == "execution_error"
        assert red_out["details"][0]["elab_error"] == "execution_error"
        assert red_out["details"][0]["error_digest"] == digest
        assert red_out["reason_codes"] == ["unspecified_reason"]
        assert red_out["stage_reasons"] == ["unspecified_reason"]
        assert marker.casefold() not in json.dumps(red_out).casefold()
        assert "error" in red_out["redacted_fields"]
        assert "reason_codes" in red_out["redacted_fields"]
        assert "stage_reasons" in red_out["redacted_fields"]

        red_persist = redact_for_retention(
            {"reason_codes": [marker], "stage_reasons": [marker], "note": f"Mixed {marker.lower()}"},
            retention="digest_only",
            sensitive_texts=[marker],
        )
        assert red_persist["reason_codes"] == ["unspecified_reason"]
        assert red_persist["stage_reasons"] == ["unspecified_reason"]
        assert marker.casefold() not in json.dumps(red_persist).casefold()

    # Valid protocol reason codes and safe prefixed texts are preserved without false fallback.
    for valid_code in (
        "timeout",
        INCOMPLETE_BATCH_SCOPE,
        "roundtrip_type_mismatch",
        "elab_error",
        "no_majority",
        "llm_not_run",
        "probe_incomplete",
        "missing_required_layer:L3-llm",
        "layer_error:L2-probe",
        "contract:fatal",
    ):
        assert sanitize_reason_code(valid_code, fallback="execution_error") == valid_code.lower()
        assert _is_already_safe_error_text(valid_code) is True

    assert sanitize_reason_code("TIMEOUT", fallback="execution_error") == "timeout"
    assert sanitize_reason_code("command timed out after 5s", fallback="execution_error") == "timeout"
    assert _is_already_safe_error_text("Kernel probes incomplete: timeout; roundtrip_type_mismatch") is True
    assert _is_already_safe_error_text("Lean kernel elaboration failed: elab_error") is True

    # Untrusted mixed-case token inside build_canonical_case_result & project_legacy_row (mixed + seed)
    rec = _make_case_record("c_red", "pair_red", "rk_red")
    bad_short = "SECRET_IDENT_5512"
    cr = build_canonical_case_result(
        case_record=rec,
        requested_mode="static",
        experiment_key="exp_red",
        flag_threshold=Severity.WARN,
        retention="digest_only",
        execution_error=True,
        raw_error=bad_short,
        stage_reasons=["elab_error", bad_short],
    )
    assert cr.reason_codes == ["execution_error"]
    assert cr.stage_reasons == ["elab_error"]
    for is_seed in (False, True):
        proj = project_legacy_row(cr, is_seed=is_seed, error_detail=bad_short, elab_error_detail=bad_short)
        assert bad_short.casefold() not in json.dumps(proj).casefold()

    # Defense-in-depth: pre-constructed unredacted CanonicalCaseResult is still scrubbed by project_legacy_row
    cr_raw = CanonicalCaseResult.from_dict(
        {
            **cr.to_dict(),
            "reason_codes": [bad_short, "timeout"],
            "stage_reasons": [bad_short],
            "error_category": bad_short,
        }
    )
    for is_seed in (False, True):
        proj_raw = project_legacy_row(cr_raw, is_seed=is_seed)
        assert bad_short.casefold() not in json.dumps(proj_raw).casefold()
        assert "timeout" in json.dumps(proj_raw).casefold()

    # 2. End-to-end CLI check (digest_only): stdout, out.json, attempts.jsonl, and attempt_*.json stay clean.
    runner = CliRunner()
    for idx, marker in enumerate(untrusted_markers):
        case_dir = tmp_path / f"cli_red_{idx}"
        case_dir.mkdir(parents=True, exist_ok=True)
        sample_path = sample(case_dir, name="demo", code=VAC, label="misformalized")
        ck_dir = case_dir / "ck"
        out_path = case_dir / "out.json"
        with patch("lean_faith.bench.audit_v2_with_v1", side_effect=RuntimeError(marker)):
            res = runner.invoke(
                app,
                [
                    "bench",
                    "--dataset",
                    "mixed",
                    "--sample-file",
                    str(sample_path),
                    "--ablation",
                    "static",
                    "--checkpoint",
                    str(ck_dir),
                    "--out",
                    str(out_path),
                ],
            )
        assert res.exit_code == 0, res.output
        assert marker.casefold() not in res.output.casefold(), (marker, res.output)
        out_text = out_path.read_text(encoding="utf-8")
        assert marker.casefold() not in out_text.casefold(), (marker, out_text)
        out_json = json.loads(out_text)
        assert out_json["details"][0]["error"] == "execution_error"
        for log_file in ck_dir.rglob("attempts.jsonl"):
            txt = log_file.read_text(encoding="utf-8")
            assert marker.casefold() not in txt.casefold(), (marker, txt)
            assert json.loads(txt.splitlines()[0])["reason_codes"] == ["execution_error"]
        for art_file in ck_dir.rglob("attempt_*.json"):
            txt = art_file.read_text(encoding="utf-8")
            assert marker.casefold() not in txt.casefold(), (marker, txt)
            assert json.loads(txt)["reason_codes"] == ["execution_error"]

    # 3. replay_allowed retains non-secret fields while still stripping credentials.
    replay = redact_bench_output_payload(
        {
            "details": [{"error": "PRIVATE-TRACE.12", "api_key": "sk-secret", "access_token": "tok-1"}],
            "reason_codes": ["PRIVATE-TRACE.12"],
        },
        retention="replay_allowed",
    )
    assert replay["details"][0]["error"] == "PRIVATE-TRACE.12"
    assert "api_key" not in replay["details"][0]
    assert "access_token" not in replay["details"][0]
    assert replay["reason_codes"] == ["PRIVATE-TRACE.12"]
