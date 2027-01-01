"""D3 tests: Canonical benchmark scoring, validation, paired comparison,
project-cluster bootstrap, expected_rules replay, and CLI integration.
"""

from __future__ import annotations

import json
import shutil
from io import StringIO
from pathlib import Path
from typing import Any
from unittest.mock import patch

import pytest
from rich.console import Console
from typer.testing import CliRunner

from lean_faith.bench import (
    CanonicalBenchRun,
    CanonicalCaseResult,
    FormalSummaryRejectedError,
    compare_canonical_runs,
    compute_paired_project_bootstrap,
    compute_project_bootstrap_ci,
    format_metric_rate,
    print_canonical_bench_summary,
    run_seed_benchmark,
    summarize_canonical_run,
    summarize_canonical_run_from_checkpoint,
)
from lean_faith.bench_checkpoint import (
    ExperimentAttemptStore,
    build_canonical_bench_run,
    project_legacy_metrics,
    project_legacy_row,
)
from lean_faith.cli import app
from lean_faith.ir import Severity


def _make_manifest_record(
    case_id: str,
    *,
    pair_key: str | None = None,
    project_group: str = "proj_a",
    gold_label: str = "aligned",
    error_category: str | None = None,
    expected_rules: list[str] | None = None,
    target: str | None = None,
    resume_key: str | None = None,
    mode: str = "kernel",
    split: str = "test",
) -> dict[str, Any]:
    pk = pair_key or f"pair_{case_id}"
    rk = resume_key or f"rk_{mode}_{case_id}"
    cat = error_category or ("misaligned" if gold_label == "misformalized" else "aligned")
    return {
        "case_id": case_id,
        "pair_key": pk,
        "project_group": project_group,
        "split": split,
        "target": target or f"thm_{case_id}",
        "gold_label": gold_label,
        "gold_version": "v1",
        "error_category": cat,
        "expected_rules": list(expected_rules or []),
        "resume_keys": {mode: rk},
        "input_verified": True,
        "reusable": True,
    }


def _make_case_result(
    rec: dict[str, Any],
    *,
    terminal_status: str = "scored",
    mode: str = "kernel",
    experiment_key: str = "exp_test_001",
    flagged: bool | None = None,
    outcome: str | None = None,
    rules_triggered: list[str] | None = None,
    max_severity: str | None = None,
    llm_verdict: str | None = None,
    certified_count: int = 0,
    error_category: str | None = None,
    reason_codes: list[str] | None = None,
    stage_reasons: list[str] | None = None,
    actual_execution_layer: str | None = None,
    attempt_seq: int = 1,
    artifact_ref: str | None = None,
    artifact_sha256: str | None = None,
    resume_key_override: str | None = None,
    experiment_key_override: str | None = None,
    case_id_override: str | None = None,
    gold_label_override: str | None = None,
    usage: dict[str, Any] | None = None,
) -> CanonicalCaseResult:
    gold = gold_label_override if gold_label_override is not None else str(rec["gold_label"])
    eff_flagged = flagged
    eff_outcome = outcome
    if terminal_status == "scored":
        if eff_flagged is None:
            eff_flagged = False
        if eff_outcome is None:
            if gold == "misformalized":
                eff_outcome = "TP" if eff_flagged else "FN"
            else:
                eff_outcome = "FP" if eff_flagged else "TN"
    rk_map = rec.get("resume_keys") or {}
    eff_rk = resume_key_override if resume_key_override is not None else str(rk_map.get(mode) or f"rk_{mode}_{rec['case_id']}")
    eff_layer = actual_execution_layer or {
        "scored": f"lean_{mode}" if mode != "llm" else "lean_full",
        "incomplete": "lean_kernel_incomplete",
        "error": f"lean_{mode}_error",
        "fallback": "llm_uncompiled_fallback",
        "abstain": "lean_full",
    }[terminal_status]
    return CanonicalCaseResult(
        case_id=case_id_override if case_id_override is not None else str(rec["case_id"]),
        pair_key=str(rec["pair_key"]),
        experiment_key=experiment_key_override if experiment_key_override is not None else experiment_key,
        resume_key=eff_rk,
        project_group=str(rec["project_group"]),
        split=str(rec.get("split") or "test"),
        target=str(rec["target"]),
        gold_label=gold,
        gold_version=str(rec.get("gold_version") or "v1"),
        gold_error_category=str(rec.get("error_category") or "aligned"),
        expected_rules=list(rec.get("expected_rules") or []),
        requested_mode=mode,  # type: ignore[arg-type]
        terminal_status=terminal_status,  # type: ignore[arg-type]
        actual_execution_layer=eff_layer,
        execution_source="live",
        probe_status=("complete" if terminal_status == "scored" and mode != "static" else ("incomplete" if terminal_status == "incomplete" else "skipped")),
        flagged=eff_flagged,
        outcome=eff_outcome,  # type: ignore[arg-type]
        rules_triggered=list(rules_triggered or []),
        max_severity=max_severity,
        llm_verdict=llm_verdict,
        certified_count=certified_count,
        error_category=error_category,
        reason_codes=list(reason_codes or []),
        stage_reasons=list(stage_reasons or []),
        checks=[],
        usage=dict(usage or {"new_input": 0, "new_output": 0, "total_new_tokens": 0, "model_calls": 0, "historical_input": None, "historical_output": None}),
        elapsed_ms=5,
        attempt_seq=attempt_seq,
        retention="digest_only",
        replay_allowed=False,
        replay_limitations=[],
        input_verified=True,
        reusable=True,
        artifact_ref=artifact_ref,
        artifact_sha256=artifact_sha256,
    )


def _make_run(
    records: list[dict[str, Any]],
    results: list[CanonicalCaseResult],
    *,
    mode: str = "kernel",
    experiment_key: str = "exp_test_001",
    dataset: str = "fixture",
    dataset_kind: str = "mixed",
    flag_threshold: str = "warn",
    include_pending: bool = False,
    conflicts: list[dict[str, Any]] | None = None,
    rejected_reuse: list[dict[str, Any]] | None = None,
    attempt_history: dict[str, list[dict[str, Any]]] | None = None,
    experiment_dir: str | None = None,
    cases_digest: str | None = None,
) -> CanonicalBenchRun:
    by_pair = {r.pair_key: r for r in results}
    run = build_canonical_bench_run(
        dataset=dataset,
        dataset_kind=dataset_kind,
        mode=mode,  # type: ignore[arg-type]
        experiment_key=experiment_key,
        cases_digest=cases_digest,
        flag_threshold=flag_threshold,
        retention="digest_only",
        ordered_case_records=records,
        results_by_pair=by_pair,
        include_pending=include_pending,
        conflicts=conflicts or (),
        rejected_reuse=rejected_reuse or (),
        attempt_history=attempt_history,
        experiment_dir=experiment_dir,
    )
    return run


def test_100_case_fixture_exact_rates_and_invariants() -> None:
    """D3 spec example: 10 error, 5 fallback, 3 incomplete, 2 abstain, 72 correct, 8 wrong."""
    records: list[dict[str, Any]] = []
    results: list[CanonicalCaseResult] = []
    idx = 0

    def _add(count: int, *, status: str, gold: str = "aligned", flagged: bool | None = None, rules: list[str] | None = None, extra_kw: dict[str, Any] | None = None) -> None:
        nonlocal idx
        for _ in range(count):
            idx += 1
            grp = f"proj_{idx % 5}"
            rec = _make_manifest_record(f"c_{idx:03d}", project_group=grp, gold_label=gold, expected_rules=(["LSG001"] if gold == "misformalized" else []))
            res = _make_case_result(rec, terminal_status=status, flagged=flagged, rules_triggered=rules, **(extra_kw or {}))
            records.append(rec)
            results.append(res)

    _add(10, status="error", extra_kw={"error_category": "target_missing", "reason_codes": ["target_missing"]})
    _add(5, status="fallback", flagged=False, extra_kw={"stage_reasons": ["elab_error"]})
    _add(3, status="incomplete", flagged=True, rules=["LSG001"], extra_kw={"reason_codes": ["timeout"], "max_severity": "warn"})
    _add(2, status="abstain", flagged=False, extra_kw={"llm_verdict": "UNDECIDABLE", "reason_codes": ["llm_undecidable"]})
    _add(40, status="scored", gold="misformalized", flagged=True, rules=["LSG001"], extra_kw={"max_severity": "warn"})  # TP=40
    _add(32, status="scored", gold="aligned", flagged=False)  # TN=32
    _add(5, status="scored", gold="aligned", flagged=True, rules=["LSG002"], extra_kw={"max_severity": "warn"})  # FP=5
    _add(3, status="scored", gold="misformalized", flagged=False)  # FN=3

    assert len(records) == 100
    run = _make_run(records, results)
    summary = summarize_canonical_run(run, ordered_case_records=records, expected_flag_threshold="warn", bootstrap_resamples=400, bootstrap_seed=42)

    assert summary.summary_allowed is True
    assert summary.diagnostics["invariants"]["all_ok"] is True
    mt = summary.main_table
    assert mt is not None
    assert mt["n"] == 100
    assert mt["state_counts"] == {"error": 10, "fallback": 5, "incomplete": 3, "abstain": 2, "scored": 80}
    assert mt["scored"] == 80
    assert mt["confusion_matrix"] == {"tp": 40, "fp": 5, "tn": 32, "fn": 3}
    assert mt["coverage_rate"] == 0.8
    assert mt["abstain_rate"] == 0.02
    assert mt["scored_accuracy"] == 0.9
    assert mt["all_sample_accuracy"] == 0.72
    assert mt["display"]["coverage_rate"] == "80.00%"
    assert mt["display"]["abstain_rate"] == "2.00%"
    assert mt["display"]["scored_accuracy"] == "90.00%"
    assert mt["display"]["all_sample_accuracy"] == "72.00%"
    assert mt["bootstrap_ci"]["descriptive_only"] is False
    assert mt["bootstrap_ci"]["n_projects"] == 5

    # Ensure supplementary tables capture non-main records without polluting main_table
    supp = summary.supplementary_tables
    assert supp is not None
    assert supp["fallbacks"]["count"] == 5
    assert supp["incomplete_and_errors"]["incomplete_with_findings_count"] == 3
    assert supp["model_verdicts"]["undecidable_count"] == 2


def test_5_case_minimal_fixture_and_legacy_compat_isolation() -> None:
    """Five cases: timeout+warning, fallback, missing target, abstain, normal TN -> main table has ONLY TN=1."""
    r_timeout = _make_manifest_record("t1", gold_label="misformalized", expected_rules=["LSG201"], mode="llm")
    r_fallback = _make_manifest_record("f1", gold_label="aligned", mode="llm")
    r_missing = _make_manifest_record("m1", gold_label="misformalized", mode="llm")
    r_abstain = _make_manifest_record("a1", gold_label="aligned", mode="llm")
    r_tn = _make_manifest_record("n1", gold_label="aligned", mode="llm")
    records = [r_timeout, r_fallback, r_missing, r_abstain, r_tn]

    c_timeout = _make_case_result(
        r_timeout,
        mode="llm",
        terminal_status="incomplete",
        flagged=True,
        rules_triggered=["LSG001"],
        max_severity="high",
        reason_codes=["timeout"],
        stage_reasons=["timeout"],
    )
    c_fallback = _make_case_result(
        r_fallback,
        mode="llm",
        terminal_status="fallback",
        flagged=False,
        stage_reasons=["elab_error"],
        actual_execution_layer="llm_uncompiled_fallback",
        llm_verdict="ALIGNED",
    )
    c_missing = _make_case_result(
        r_missing,
        mode="llm",
        terminal_status="error",
        error_category="target_missing",
        reason_codes=["target_missing"],
    )
    c_abstain = _make_case_result(
        r_abstain,
        mode="llm",
        terminal_status="abstain",
        flagged=False,
        llm_verdict="UNDECIDABLE",
        reason_codes=["llm_undecidable"],
    )
    c_tn = _make_case_result(r_tn, mode="llm", terminal_status="scored", flagged=False, outcome="TN")

    results = [c_timeout, c_fallback, c_missing, c_abstain, c_tn]
    legacy_rows = [project_legacy_row(r) for r in results]
    legacy_metrics = project_legacy_metrics(
        dataset="five_case",
        total=5,
        legacy_rows=legacy_rows,
        ablation_mode="llm",
        project_split="test",
        flag_threshold="warn",
    )
    # In legacy compatibility projection ONLY, fallback contributes a second TN
    assert legacy_metrics.tn == 2

    run = _make_run(records, results, mode="llm")
    summary = summarize_canonical_run(
        run,
        ordered_case_records=records,
        expected_flag_threshold="warn",
        legacy_metrics=legacy_metrics.to_dict(),
    )

    assert summary.summary_allowed is True
    mt = summary.main_table
    assert mt is not None
    assert mt["n"] == 5
    assert mt["state_counts"] == {"error": 1, "fallback": 1, "incomplete": 1, "abstain": 1, "scored": 1}
    assert mt["confusion_matrix"] == {"tp": 0, "fp": 0, "tn": 1, "fn": 0}
    assert mt["coverage_rate"] == 0.2
    assert mt["abstain_rate"] == 0.2
    assert mt["scored_accuracy"] == 1.0
    assert mt["all_sample_accuracy"] == 0.2
    assert mt["precision"] is None
    assert mt["recall"] is None
    assert mt["f1"] is None
    assert mt["fp_rate"] == 0.0
    assert mt["display"]["precision"] == "N/A"
    assert mt["display"]["recall"] == "N/A"
    assert mt["display"]["f1"] == "N/A"

    # Legacy compatibility table is isolated and marked non-main
    lc = summary.legacy_compatibility
    assert lc is not None
    assert lc["projection_only"] is True
    assert lc["not_main_table"] is True
    assert lc["metrics"]["tn"] == 2

    # Terminal rendering shows N/A and separates main vs supplementary
    buf = StringIO()
    print_canonical_bench_summary(summary, Console(file=buf, force_terminal=False))
    rendered = buf.getvalue()
    assert "N/A" in rendered
    assert "20.00%" in rendered
    assert "100.00%" in rendered


def test_all_fail_and_zero_denominator_outputs_null_and_na() -> None:
    """All-failed run and empty manifest emit null (None) ratios and N/A display strings."""
    records = [_make_manifest_record(f"e_{i}") for i in range(4)]
    results = [_make_case_result(r, terminal_status="error", error_category="execution_error") for r in records]
    run = _make_run(records, results)
    summary = summarize_canonical_run(run, ordered_case_records=records)

    assert summary.summary_allowed is True
    mt = summary.main_table
    assert mt is not None
    assert mt["n"] == 4
    assert mt["scored"] == 0
    assert mt["coverage_rate"] == 0.0
    assert mt["abstain_rate"] == 0.0
    assert mt["scored_accuracy"] is None
    assert mt["all_sample_accuracy"] == 0.0
    assert mt["precision"] is None
    assert mt["recall"] is None
    assert mt["f1"] is None
    assert mt["fp_rate"] is None
    assert mt["display"]["scored_accuracy"] == "N/A"
    assert mt["trivial_baselines"]["all_misaligned"]["accuracy"] is None
    assert mt["bootstrap_ci"]["descriptive_only"] is True
    assert mt["bootstrap_ci"]["accuracy_ci"] is None
    assert format_metric_rate(None, percent=True) == "N/A"

    # Empty manifest (N=0)
    empty_run = _make_run([], [])
    empty_summary = summarize_canonical_run(empty_run, ordered_case_records=[])
    assert empty_summary.summary_allowed is True
    emt = empty_summary.main_table
    assert emt is not None
    assert emt["n"] == 0
    assert emt["coverage_rate"] is None
    assert emt["abstain_rate"] is None
    assert emt["scored_accuracy"] is None
    assert emt["all_sample_accuracy"] is None
    assert emt["display"]["coverage_rate"] == "N/A"
    assert emt["display"]["all_sample_accuracy"] == "N/A"

    # JSON serialization uses null
    dumped = json.dumps(empty_summary.to_dict())
    parsed = json.loads(dumped)
    assert parsed["main_table"]["coverage_rate"] is None
    assert parsed["main_table"]["scored_accuracy"] is None


def test_formal_summary_rejections_and_pending_preview() -> None:
    """Reject summary_allowed=False, conflicts, missing, pending, duplicates, unmatched, bad identity/outcome."""
    r1 = _make_manifest_record("c1", gold_label="aligned")
    r2 = _make_manifest_record("c2", gold_label="misformalized")
    c1 = _make_case_result(r1, terminal_status="scored", flagged=False)
    _make_case_result(r2, terminal_status="scored", flagged=True)

    # 1. summary_allowed=False
    bad_flag_run = _make_run([r1], [c1])
    bad_flag_run.summary_allowed = False
    s = summarize_canonical_run(bad_flag_run, ordered_case_records=[r1])
    assert s.summary_allowed is False and s.main_table is None
    assert "run_summary_not_allowed" in s.rejection_reasons
    with pytest.raises(FormalSummaryRejectedError):
        summarize_canonical_run(bad_flag_run, ordered_case_records=[r1], strict=True)

    # 2. Conflicts
    conf_run = _make_run([r1], [c1], conflicts=[{"code": "attempt_digest_conflict", "pair_key": r1["pair_key"]}])
    s_conf = summarize_canonical_run(conf_run, ordered_case_records=[r1])
    assert s_conf.summary_allowed is False and s_conf.main_table is None
    assert "run_has_conflicts" in s_conf.rejection_reasons

    # 3. Missing case with include_pending=True -> preview only, NOT final report
    miss_run = _make_run([r1, r2], [c1], include_pending=True)
    s_prev = summarize_canonical_run(miss_run, ordered_case_records=[r1, r2], include_pending=True)
    assert s_prev.summary_allowed is False
    assert s_prev.is_preview is True
    assert s_prev.main_table is None
    assert s_prev.preview is not None
    assert s_prev.preview["not_final_report"] is True
    assert s_prev.preview["pending_count"] == 1
    assert s_prev.preview["state_counts_with_pending"]["pending"] == 1

    # 4. Unmatched / no-source result
    r_extra = _make_manifest_record("c_extra")
    c_extra = _make_case_result(r_extra, terminal_status="scored", flagged=False)
    extra_run = _make_run([r1], [c1, c_extra])
    extra_run.results.append(c_extra)
    s_extra = summarize_canonical_run(extra_run, ordered_case_records=[r1])
    assert s_extra.summary_allowed is False and s_extra.main_table is None
    assert "unmatched_result_pair_key" in s_extra.rejection_reasons

    # 5. Duplicate pair_key & duplicate case_id in manifest and results
    s_dup_m = summarize_canonical_run(_make_run([r1], [c1]), ordered_case_records=[r1, dict(r1)])
    assert s_dup_m.summary_allowed is False
    assert "duplicate_manifest_pair_key" in s_dup_m.rejection_reasons

    dup_res_run = _make_run([r1], [c1])
    dup_res_run.results = [c1, _make_case_result(r1, terminal_status="scored", flagged=False)]
    s_dup_r = summarize_canonical_run(dup_res_run, ordered_case_records=[r1])
    assert s_dup_r.summary_allowed is False
    assert "duplicate_result_pair_key" in s_dup_r.rejection_reasons

    # 6. Identity mismatches: resume_key, experiment_key, case_id, mode, protocol_version
    bad_rk_run = _make_run([r1], [_make_case_result(r1, resume_key_override="wrong_rk")])
    assert "resume_key_mismatch" in summarize_canonical_run(bad_rk_run, ordered_case_records=[r1]).rejection_reasons

    bad_exp_run = _make_run([r1], [_make_case_result(r1, experiment_key_override="wrong_exp")])
    assert "experiment_key_mismatch" in summarize_canonical_run(bad_exp_run, ordered_case_records=[r1]).rejection_reasons

    bad_cid_run = _make_run([r1], [_make_case_result(r1, case_id_override="wrong_cid")])
    assert "case_id_mismatch" in summarize_canonical_run(bad_cid_run, ordered_case_records=[r1]).rejection_reasons

    bad_proto_run = _make_run([r1], [c1])
    bad_proto_run.protocol_version = "1.0"
    assert "unsupported_protocol_version" in summarize_canonical_run(bad_proto_run, ordered_case_records=[r1]).rejection_reasons

    # 7. Non-scored with outcome & scored outcome mismatch
    bad_non_scored = _make_run([r1], [_make_case_result(r1, terminal_status="fallback", flagged=False, outcome="TN")])
    assert "non_scored_has_outcome" in summarize_canonical_run(bad_non_scored, ordered_case_records=[r1]).rejection_reasons

    bad_outcome = _make_run([r1], [_make_case_result(r1, terminal_status="scored", flagged=True, outcome="TN")])
    assert "outcome_mismatch" in summarize_canonical_run(bad_outcome, ordered_case_records=[r1]).rejection_reasons

    # 8. Missing frozen manifest
    assert "missing_frozen_manifest" in summarize_canonical_run(_make_run([r1], [c1]), ordered_case_records=None).rejection_reasons

    # 9. Wrong flag threshold
    assert "flag_threshold_mismatch" in summarize_canonical_run(
        _make_run([r1], [c1], flag_threshold="warn"),
        ordered_case_records=[r1],
        expected_flag_threshold="high",
    ).rejection_reasons


def _attach_d1_basis_fields(rec: dict[str, Any]) -> dict[str, Any]:
    out = dict(rec)
    cid = str(out["case_id"])
    for key in (
        "canonical_source_digest",
        "execution_files_digest",
        "gold_digest",
        "informal_spec_digest",
    ):
        out.setdefault(key, f"sha256:{key}_{cid}")
    return out


def test_multiple_attempts_and_checkpoint_handoff_via_load_for_d3(tmp_path: Path) -> None:
    """D3 consumes D2's unique latest valid attempt via load_canonical_run_for_d3 without re-selecting logs."""
    from lean_faith.bench_manifest import compute_cases_digest

    r1_raw = _make_manifest_record("c1", gold_label="misformalized", expected_rules=["LSG001"])
    r2_raw = _make_manifest_record("c2", gold_label="aligned")
    r1 = _attach_d1_basis_fields(r1_raw)
    r2 = _attach_d1_basis_fields(r2_raw)
    cases_digest = compute_cases_digest([r1, r2])
    exp_key = "exp_d3_handoff_001"
    store = ExperimentAttemptStore(
        tmp_path / "ckpt",
        mode="kernel",
        experiment_key=exp_key,
        dataset="unit",
        dataset_kind="mixed",
        cases_digest=cases_digest,
        retention="digest_only",
        flag_threshold="warn",
    )
    store.initialize()

    # Attempt 1 for c1 was incomplete; attempt 2 succeeded scored
    store.commit_attempt(_make_case_result(r1, experiment_key=exp_key, terminal_status="incomplete", reason_codes=["timeout"]), attempt_seq=1)
    store.commit_attempt(_make_case_result(r1, experiment_key=exp_key, terminal_status="scored", flagged=True, rules_triggered=["LSG001"]), attempt_seq=2)
    store.commit_attempt(_make_case_result(r2, experiment_key=exp_key, terminal_status="scored", flagged=False), attempt_seq=1)

    run, summary = summarize_canonical_run_from_checkpoint(
        store.experiment_dir,
        ordered_case_records=[r1, r2],
        expected_experiment_key=exp_key,
        expected_mode="kernel",
        dataset="unit",
        dataset_kind="mixed",
        flag_threshold="warn",
        expected_cases_digest=cases_digest,
    )
    # Missing D1 basis keys with expected_cases_digest is rejected
    _, no_basis_summary = summarize_canonical_run_from_checkpoint(
        store.experiment_dir,
        ordered_case_records=[r1_raw, r2_raw],
        expected_experiment_key=exp_key,
        expected_mode="kernel",
        dataset="unit",
        dataset_kind="mixed",
        flag_threshold="warn",
        expected_cases_digest=cases_digest,
    )
    assert no_basis_summary.summary_allowed is False
    assert "manifest_missing_basis_field" in no_basis_summary.rejection_reasons
    assert run.summary_allowed is True
    assert summary.summary_allowed is True
    mt = summary.main_table
    assert mt is not None
    assert mt["n"] == 2
    assert mt["scored"] == 2
    assert mt["confusion_matrix"] == {"tp": 1, "fp": 0, "tn": 1, "fn": 0}
    assert summary.diagnostics["attempt_summary"]["total_committed_attempts"] == 3
    assert summary.diagnostics["attempt_summary"]["retried_case_count"] == 1

    # Tampered artifact provenance check: wrong resume_key blocks summary
    r1_bad = _make_manifest_record("c1", gold_label="misformalized", resume_key="rk_drifted")
    _, bad_summary = summarize_canonical_run_from_checkpoint(
        store.experiment_dir,
        ordered_case_records=[r1_bad, r2],
        expected_experiment_key=exp_key,
        expected_mode="kernel",
    )
    assert bad_summary.summary_allowed is False
    assert bad_summary.main_table is None


def test_paired_comparison_partial_overlap_bootstrap_and_incomparable() -> None:
    """Generic comparator: pair_key join, partial overlap, repeatability, single-project descriptive-only, incomparable."""
    # Multi-project full overlap (different resume_keys across modes must still pair on pair_key!)
    shared_recs = [
        _make_manifest_record(f"p{g}_{i}", project_group=f"proj_{g}", gold_label=("misformalized" if i % 2 == 0 else "aligned"), mode="static")
        for g in range(4)
        for i in range(4)
    ]
    # Add kernel resume_keys distinct from static
    kernel_recs = []
    for r in shared_recs:
        kr = dict(r)
        kr["resume_keys"] = {"kernel": f"kernel_rk_diff_{r['case_id']}"}
        kernel_recs.append(kr)

    left_results = []
    right_results = []
    for idx, (sr, kr) in enumerate(zip(shared_recs, kernel_recs, strict=True)):
        is_mis = sr["gold_label"] == "misformalized"
        # Static misses half of misformalized cases; kernel catches all
        s_flag = is_mis and (idx % 4 == 0)
        k_flag = is_mis
        left_results.append(_make_case_result(sr, mode="static", experiment_key="exp_s", flagged=s_flag))
        right_results.append(_make_case_result(kr, mode="kernel", experiment_key="exp_k", flagged=k_flag))

    left_run = _make_run(shared_recs, left_results, mode="static", experiment_key="exp_s")
    right_run = _make_run(kernel_recs, right_results, mode="kernel", experiment_key="exp_k")

    c1 = compare_canonical_runs(left_run, right_run, left_cases=shared_recs, right_cases=kernel_recs, n_resamples=500, seed=42)
    c2 = compare_canonical_runs(left_run, right_run, left_cases=shared_recs, right_cases=kernel_recs, n_resamples=500, seed=42)
    assert c1.comparable is True
    assert c1.full_set_comparable is True
    assert c1.to_dict() == c2.to_dict()  # Exact deterministic repeatability
    assert c1.overlap["full_overlap"] is True
    assert c1.common_scored_comparison is not None
    assert c1.common_scored_comparison["deltas"]["accuracy"] > 0
    assert c1.common_scored_comparison["contingency"]["right_only_correct"] > 0
    assert c1.paired_bootstrap is not None
    assert c1.paired_bootstrap["descriptive_only"] is False
    assert c1.paired_bootstrap["seed"] == 42
    assert c1.paired_bootstrap["n_resamples"] == 500
    assert c1.paired_bootstrap["confidence_level"] == 0.95
    assert len(c1.paired_bootstrap["sample_ids_digest"]) > 10
    assert c1.paired_bootstrap["accuracy_delta_ci"] is not None

    # Partial overlap: left has extra L-only case, right has extra R-only case
    l_only = _make_manifest_record("only_left", project_group="proj_x", gold_label="aligned", mode="static")
    r_only = _make_manifest_record("only_right", project_group="proj_y", gold_label="aligned", mode="kernel")
    p_left_recs = [*shared_recs, l_only]
    p_right_recs = [*kernel_recs, r_only]
    p_left_res = [*left_results, _make_case_result(l_only, mode="static", experiment_key="exp_s", flagged=False)]
    p_right_res = [*right_results, _make_case_result(r_only, mode="kernel", experiment_key="exp_k", flagged=False)]
    p_comp = compare_canonical_runs(
        _make_run(p_left_recs, p_left_res, mode="static", experiment_key="exp_s"),
        _make_run(p_right_recs, p_right_res, mode="kernel", experiment_key="exp_k"),
        left_cases=p_left_recs,
        right_cases=p_right_recs,
        n_resamples=200,
        seed=42,
    )
    assert p_comp.comparable is True
    assert p_comp.full_set_comparable is False
    assert p_comp.overlap["left_only_count"] == 1
    assert p_comp.overlap["right_only_count"] == 1
    assert p_comp.full_coverage is not None
    assert p_comp.full_coverage["coverage_delta"] is None
    assert p_comp.full_coverage["all_sample_accuracy_delta"] is None
    assert {e["side"] for e in p_comp.exclusion_reasons} >= {"left_only", "right_only"}

    # Single project -> descriptive_only (no bootstrap CI)
    sp_recs = [_make_manifest_record(f"sp_{i}", project_group="solo_proj", gold_label=("misformalized" if i == 0 else "aligned")) for i in range(4)]
    for _r in sp_recs:
        _r["resume_keys"]["static"] = f"rk_static_{_r['case_id']}"
    sp_l = [_make_case_result(r, mode="static", experiment_key="exp_s", flagged=False) for r in sp_recs]
    sp_r = [_make_case_result(r, mode="kernel", experiment_key="exp_k", flagged=(r["gold_label"] == "misformalized")) for r in sp_recs]
    sp_comp = compare_canonical_runs(
        _make_run(sp_recs, sp_l, mode="static", experiment_key="exp_s"),
        _make_run(sp_recs, sp_r, mode="kernel", experiment_key="exp_k"),
        ordered_case_records=sp_recs,
        n_resamples=200,
        seed=42,
    )
    assert sp_comp.comparable is True
    assert sp_comp.paired_bootstrap is not None
    assert sp_comp.paired_bootstrap["descriptive_only"] is True
    assert sp_comp.paired_bootstrap["accuracy_delta_ci"] is None
    assert sp_comp.paired_bootstrap["f1_delta_ci"] is None

    # Direct single-run bootstrap with 1 project is also descriptive_only
    single_boot = compute_project_bootstrap_ci(
        [{"pair_key": "p1", "project_group": "solo", "outcome": "TP"}],
        n_resamples=100,
        seed=7,
    )
    assert single_boot["descriptive_only"] is True and single_boot["accuracy_ci"] is None

    # Incomparable: missing run, mismatched threshold, empty common scored, gold mismatch
    assert compare_canonical_runs(left_run, None).comparable is False
    thr_run = _make_run(kernel_recs, right_results, mode="kernel", experiment_key="exp_k", flag_threshold="high")
    thr_comp = compare_canonical_runs(left_run, thr_run, left_cases=shared_recs, right_cases=kernel_recs)
    assert thr_comp.comparable is False
    assert any("flag_threshold_mismatch" in x for x in thr_comp.incomparable_reasons)

    err_right = [_make_case_result(r, mode="kernel", experiment_key="exp_k", terminal_status="error") for r in kernel_recs]
    empty_cs = compare_canonical_runs(
        left_run,
        _make_run(kernel_recs, err_right, mode="kernel", experiment_key="exp_k"),
        left_cases=shared_recs,
        right_cases=kernel_recs,
    )
    assert empty_cs.comparable is False
    assert "empty_common_scored_intersection" in empty_cs.incomparable_reasons


def test_model_verdict_and_expected_rules_supplementary_separation() -> None:
    """Model verdict & certifications stay in supplementary tables and never override main threshold scoring."""
    r1 = _make_manifest_record("v1", gold_label="misformalized", expected_rules=["LSG001", "LSG202"], mode="llm")
    r2 = _make_manifest_record("v2", gold_label="aligned", expected_rules=[], mode="llm")
    c1 = _make_case_result(
        r1,
        mode="llm",
        terminal_status="scored",
        flagged=True,
        rules_triggered=["LSG001"],
        max_severity="warn",
        llm_verdict="ALIGNED",  # disagrees with threshold-based TP!
        certified_count=1,
    )
    c2 = _make_case_result(
        r2,
        mode="llm",
        terminal_status="scored",
        flagged=False,
        llm_verdict="ALIGNED",
    )
    summary = summarize_canonical_run(_make_run([r1, r2], [c1, c2], mode="llm"), ordered_case_records=[r1, r2])
    assert summary.main_table is not None
    assert summary.main_table["confusion_matrix"] == {"tp": 1, "fp": 0, "tn": 1, "fn": 0}
    supp = summary.supplementary_tables
    assert supp is not None
    assert supp["model_verdicts"]["confusion_matrix"] == {"tp": 0, "fp": 0, "tn": 1, "fn": 1}
    assert supp["certifications"]["total_certified_count"] == 1
    assert supp["expected_rules_recall"]["total_expected_rule_instances"] == 2
    assert supp["expected_rules_recall"]["matched_expected_rule_instances"] == 1
    assert supp["expected_rules_recall"]["rule_instance_recall"] == 0.5
    assert supp["expected_rules_recall"]["by_rule"]["LSG001"]["recall"] == 1.0
    assert supp["expected_rules_recall"]["by_rule"]["LSG202"]["recall"] == 0.0


def test_paired_bootstrap_raises_on_invalid_params() -> None:
    with pytest.raises(ValueError):
        compute_paired_project_bootstrap([], confidence_level=1.5)
    with pytest.raises(ValueError):
        compute_project_bootstrap_ci([], n_resamples=0)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_replay_26_seed_cases_and_expected_rules(tmp_path: Path) -> None:
    """Replay all 26 offline seed cases in static and kernel modes and verify expected_rules & D3 comparison."""
    seed_dir = Path(__file__).resolve().parent.parent / "benchmarks" / "seed_cases"
    con = Console(file=StringIO(), force_terminal=False)
    static_runs: list[CanonicalBenchRun] = []
    kernel_runs: list[CanonicalBenchRun] = []

    m_s, _ = run_seed_benchmark(
        seed_dir=seed_dir,
        ablation="static",
        manifest_dir=tmp_path / "m_seed_static",
        console=con,
        on_canonical_run=static_runs.append,
    )
    m_k, _ = run_seed_benchmark(
        seed_dir=seed_dir,
        ablation="kernel",
        manifest_dir=tmp_path / "m_seed_kernel",
        console=con,
        on_canonical_run=kernel_runs.append,
    )
    assert m_s is not None and m_k is not None
    assert len(static_runs) == 1 and len(kernel_runs) == 1

    from lean_faith.bench_manifest import read_bench_manifest

    _, s_cases = read_bench_manifest(tmp_path / "m_seed_static")
    _, k_cases = read_bench_manifest(tmp_path / "m_seed_kernel")

    s_sum = summarize_canonical_run(static_runs[0], ordered_case_records=s_cases, expected_flag_threshold="warn")
    k_sum = summarize_canonical_run(kernel_runs[0], ordered_case_records=k_cases, expected_flag_threshold="warn")
    assert s_sum.summary_allowed is True and k_sum.summary_allowed is True
    assert s_sum.main_table is not None and k_sum.main_table is not None
    assert s_sum.main_table["n"] == 26 and k_sum.main_table["n"] == 26
    assert s_sum.main_table["scored"] == 26 and k_sum.main_table["scored"] == 26
    assert k_sum.main_table["confusion_matrix"] == {"tp": 16, "fp": 0, "tn": 10, "fn": 0}
    assert k_sum.main_table["scored_accuracy"] == 1.0
    assert s_sum.main_table["confusion_matrix"]["tp"] < 16

    k_exp = k_sum.supplementary_tables["expected_rules_recall"]  # type: ignore[index]
    s_exp = s_sum.supplementary_tables["expected_rules_recall"]  # type: ignore[index]
    assert k_exp["cases_with_expected_rules"] == 16
    assert k_exp["all_expected_matched"] == 16
    assert k_exp["rule_instance_recall"] == 1.0
    assert s_exp["rule_instance_recall"] < k_exp["rule_instance_recall"]

    comp = compare_canonical_runs(static_runs[0], kernel_runs[0], left_cases=s_cases, right_cases=k_cases, n_resamples=300, seed=42)
    assert comp.comparable is True
    assert comp.full_set_comparable is True
    assert comp.common_scored_comparison is not None
    assert comp.common_scored_comparison["n_common_scored"] == 26
    assert comp.common_scored_comparison["deltas"]["accuracy"] > 0


@pytest.mark.slow
def test_cli_all_three_datasets_single_all_prepare_only_and_redaction(tmp_path: Path) -> None:
    """Verify real CLI wiring for seed, mixed, and leanreviewbench (single, all, prepare-only, digest_only)."""
    runner = CliRunner()
    secret_marker = "D3_CLI_SECRET_SENTINEL_XYZ_98765"

    # --- Prepare-only across all 3 datasets ---
    mixed_sample = tmp_path / "mixed.json"
    mixed_sample.write_text(
        json.dumps(
            [
                {
                    "id": "m1",
                    "source": "MechMath/LeanReviewBench/datasets/pA/projects/c1",
                    "dataset": "pA",
                    "decl_root": "thm_ok",
                    "label": "aligned",
                    "informal_spec": "True holds.",
                    "formal_code": "theorem thm_ok : True := trivial\n",
                }
            ]
        ),
        encoding="utf-8",
    )
    lrb_repo = tmp_path / "LRB"
    ds_dir = lrb_repo / "datasets" / "pA"
    (ds_dir / "projects" / "c1" / "formal").mkdir(parents=True)
    (ds_dir / "index.csv").write_text("id,root,status,mismatch_type\nc1,thm_ok,aligned,none\n", encoding="utf-8")
    (ds_dir / "projects" / "c1" / "informal.jsonl").write_text(json.dumps({"text": "True holds."}) + "\n", encoding="utf-8")
    (ds_dir / "projects" / "c1" / "formal" / "Main.lean").write_text("theorem thm_ok : True := trivial\n", encoding="utf-8")

    for ds_name, extra_args in (
        ("seed", []),
        ("mixed", ["--sample-file", str(mixed_sample)]),
        ("leanreviewbench", ["--repo-dir", str(lrb_repo)]),
    ):
        prep_dir = tmp_path / f"prep_{ds_name}"
        res_prep = runner.invoke(
            app,
            ["bench", "--dataset", ds_name, "--prepare-only", "--manifest-dir", str(prep_dir), *extra_args],
        )
        assert res_prep.exit_code == 0, res_prep.output
        assert (prep_dir / "manifest.json").is_file()
        assert (prep_dir / "cases.jsonl").is_file()

    # --- Mixed single mode & digest_only redaction when execution fails ---
    out_mixed_single = tmp_path / "out_mixed_single.json"
    ck_mixed = tmp_path / "ck_mixed"
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=RuntimeError(secret_marker)):
        res_ms = runner.invoke(
            app,
            [
                "bench",
                "--dataset",
                "mixed",
                "--sample-file",
                str(mixed_sample),
                "--ablation",
                "static",
                "--checkpoint",
                str(ck_mixed),
                "--out",
                str(out_mixed_single),
            ],
        )
    assert res_ms.exit_code == 0, res_ms.output
    assert secret_marker not in res_ms.output
    ms_text = out_mixed_single.read_text(encoding="utf-8")
    assert secret_marker not in ms_text
    ms_data = json.loads(ms_text)
    assert ms_data["retention"] == "digest_only"
    assert ms_data["redaction_applied"] is True
    assert ms_data["canonical_summary"]["summary_allowed"] is True
    assert ms_data["canonical_summary"]["main_table"]["state_counts"]["error"] == 1
    assert isinstance(ms_data["canonical_summary"]["main_table"]["state_counts"]["error"], int)
    assert "error_digest" not in ms_data["canonical_summary"]["main_table"]["state_counts"]
    assert ms_data["canonical_summary"]["main_table"]["scored_accuracy"] is None
    assert ms_data["legacy_compatibility"]["not_main_table"] is True

    # --- Mixed --ablation all ---
    from lean_faith.ir import AuditReport, DeclAuditResult, DynamicProbeSummary, LLMVerdict

    def _fake_audit_v2_with_v1(request, policy=None):
        from lean_faith.audit_policy import resolve_effective_policy
        from lean_faith.pipeline import build_v2_report_from_v1

        cfg = request.config
        d_name = cfg.decl_name or "thm_ok"
        ps = "complete" if cfg.run_probes else "skipped"
        dr = DeclAuditResult(
            file_path=str(request.target),
            decl_name=d_name,
            kind="theorem",
            lifecycle_stage="post-proof",
            fingerprint="fp_ok",
            pretty_type="True",
            probe_status=ps,
            dynamic_probes=DynamicProbeSummary(probe_status=ps),
            llm_verdict=LLMVerdict(ran=False),
            findings=[],
        )
        rep1 = AuditReport(lean_version="4.24.0", target=str(request.target), results=[dr], errors=[])
        eff_policy = policy if policy is not None else resolve_effective_policy("audit", fail_on=Severity.WARN)
        rep2 = build_v2_report_from_v1(rep1, eff_policy, request=request)
        return rep2, rep1

    out_mixed_all = tmp_path / "out_mixed_all.json"
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_audit_v2_with_v1):
        res_ma = runner.invoke(
            app,
            [
                "bench",
                "--dataset",
                "mixed",
                "--sample-file",
                str(mixed_sample),
                "--ablation",
                "all",
                "--no-llm",
                "--out",
                str(out_mixed_all),
            ],
        )
    assert res_ma.exit_code == 0, res_ma.output
    ma_data = json.loads(out_mixed_all.read_text(encoding="utf-8"))
    assert set(ma_data["ablation"].keys()) == {"static", "kernel"}
    assert "static_vs_kernel" in ma_data["comparisons"]
    assert ma_data["comparisons"]["static_vs_kernel"]["comparable"] is True
    assert ma_data["ablation"]["static"]["canonical_summary"]["main_table"]["confusion_matrix"]["tn"] == 1
    assert ma_data["ablation"]["kernel"]["canonical_summary"]["main_table"]["confusion_matrix"]["tn"] == 1

    # --- LeanReviewBench single & all ---
    out_lrb_single = tmp_path / "out_lrb_single.json"
    out_lrb_all = tmp_path / "out_lrb_all.json"
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_audit_v2_with_v1):
        res_ls = runner.invoke(
            app,
            [
                "bench",
                "--dataset",
                "leanreviewbench",
                "--repo-dir",
                str(lrb_repo),
                "--ablation",
                "static",
                "--out",
                str(out_lrb_single),
            ],
        )
        res_la = runner.invoke(
            app,
            [
                "bench",
                "--dataset",
                "leanreviewbench",
                "--repo-dir",
                str(lrb_repo),
                "--ablation",
                "all",
                "--no-llm",
                "--out",
                str(out_lrb_all),
            ],
        )
    assert res_ls.exit_code == 0, res_ls.output
    assert res_la.exit_code == 0, res_la.output
    ls_data = json.loads(out_lrb_single.read_text(encoding="utf-8"))
    la_data = json.loads(out_lrb_all.read_text(encoding="utf-8"))
    assert ls_data["canonical_summary"]["summary_allowed"] is True
    assert la_data["comparisons"]["static_vs_kernel"]["comparable"] is True

    # --- Seed single & all (with stubbed batch extraction/audit so test stays fast & offline) ---
    from lean_faith.ir import DeclIR, ProbeOutput

    def _fake_extract(files: list[Path], timeout_s: float = 180.0) -> dict[Path, ProbeOutput]:
        out: dict[Path, ProbeOutput] = {}
        manifest_path = files[0].parent / "manifest.json"
        by_file = {e["file"]: e["decl"] for e in json.loads(manifest_path.read_text(encoding="utf-8"))}
        for fp in files:
            dname = by_file.get(fp.name, "unknown")
            out[fp] = ProbeOutput(
                ok=True,
                lean_version="4.24.0",
                declarations=[DeclIR(declName=dname, kind="theorem", prettyType="True")],
            )
        return out

    def _fake_audit_extracted(file_path, probe, cfg, project_cfg, **kwargs):
        dname = cfg.decl_name or probe.declarations[0].declName
        ps = "complete" if cfg.run_probes else "skipped"
        return (
            [
                DeclAuditResult(
                    file_path=str(file_path),
                    decl_name=dname,
                    kind="theorem",
                    lifecycle_stage="post-proof",
                    fingerprint="fp_ok",
                    pretty_type="True",
                    probe_status=ps,
                    dynamic_probes=DynamicProbeSummary(probe_status=ps),
                    llm_verdict=LLMVerdict(ran=False),
                    findings=[],
                )
            ],
            0,
            [],
        )

    out_seed_single = tmp_path / "out_seed_single.json"
    out_seed_all = tmp_path / "out_seed_all.json"
    with (
        patch("lean_faith.bench.extract_files_batch", side_effect=_fake_extract),
        patch("lean_faith.bench._audit_extracted_file", side_effect=_fake_audit_extracted),
    ):
        res_ss = runner.invoke(
            app,
            ["bench", "--dataset", "seed", "--ablation", "static", "--out", str(out_seed_single)],
        )
        res_sa = runner.invoke(
            app,
            ["bench", "--dataset", "seed", "--ablation", "all", "--no-llm", "--out", str(out_seed_all)],
        )
    assert res_ss.exit_code == 0, res_ss.output
    assert res_sa.exit_code == 0, res_sa.output
    ss_data = json.loads(out_seed_single.read_text(encoding="utf-8"))
    sa_data = json.loads(out_seed_all.read_text(encoding="utf-8"))
    assert ss_data["canonical_summary"]["summary_allowed"] is True
    assert ss_data["canonical_summary"]["main_table"]["n"] == 26
    assert sa_data["comparisons"]["static_vs_kernel"]["comparable"] is True
    assert sa_data["comparisons"]["static_vs_kernel"]["common_scored_comparison"]["n_common_scored"] == 26


@pytest.mark.slow
def test_frozen_manifest_tamper_cases_rejected(tmp_path: Path) -> None:
    """Acceptance-fix #2: all 7 single-field manifest/checkpoint tampers block main_table."""
    from copy import deepcopy

    from lean_faith.bench import run_mixed_benchmark
    from lean_faith.bench_manifest import read_bench_manifest
    from lean_faith.ir import AuditReport, DeclAuditResult, DynamicProbeSummary
    from lean_faith.pipeline import build_v2_report_from_v1

    sample = tmp_path / "sample.json"
    items = [
        {
            "id": f"x{n}",
            "source": f"fixture/proj{n}/foo",
            "project_group": f"proj{n}",
            "dataset": f"proj{n}",
            "decl_root": "ok",
            "label": "aligned",
            "informal_spec": "True holds.",
            "formal_code": "theorem ok : True := trivial\n",
        }
        for n in range(2)
    ]
    sample.write_text(json.dumps(items), encoding="utf-8")

    def _fake_audit(request, policy=None):
        ps = "complete" if request.config.run_probes else "skipped"
        dr = DeclAuditResult(
            file_path=str(request.target),
            decl_name=request.config.decl_name or "ok",
            kind="theorem",
            lifecycle_stage="post-proof",
            fingerprint="fp_ok",
            pretty_type="True",
            probe_status=ps,
            dynamic_probes=DynamicProbeSummary(probe_status=ps, ran=(ps == "complete")),
            findings=[],
        )
        rep = AuditReport(target=str(request.target), results=[dr])
        return build_v2_report_from_v1(rep, policy, request=request), rep

    runs: list[CanonicalBenchRun] = []
    ck_dir = tmp_path / "ck"
    mf_dir = tmp_path / "mf"
    with (
        patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_audit),
        patch("lean_faith.providers.ProviderLLMClient.create", side_effect=AssertionError("no LLM")),
    ):
        run_mixed_benchmark(
            sample,
            ablation="static",
            checkpoint_path=ck_dir,
            manifest_dir=mf_dir,
            on_canonical_run=runs.append,
            console=Console(file=StringIO(), force_terminal=False),
        )

    assert len(runs) == 1
    run = runs[0]
    md, records = read_bench_manifest(mf_dir)
    exp_dir = ck_dir / "static" / str(run.experiment_dir)

    expected_reasons = {
        "group": "manifest_cases_digest_mismatch",
        "target": "manifest_cases_digest_mismatch",
        "rules": "expected_rules_mismatch",
        "order": "manifest_cases_digest_mismatch",
        "inputdigest": "manifest_cases_digest_mismatch",
        "nokey": "missing_manifest_resume_key",
        "missingdigest": "missing_cases_digest",
    }

    for edit in ("none", "group", "target", "rules", "order", "inputdigest", "nokey", "missingdigest"):
        cases = deepcopy(records)
        if edit == "group":
            cases[1]["project_group"] = cases[0]["project_group"]
        elif edit == "target":
            cases[1]["target"] = "another_decl"
        elif edit == "rules":
            cases[1]["expected_rules"] = ["LSG201"]
        elif edit == "order":
            cases.reverse()
        elif edit == "inputdigest":
            cases[1]["execution_files_digest"] = "sha256:" + "5" * 64
        elif edit == "nokey":
            cases[1]["resume_keys"] = {}
        elif edit == "missingdigest":
            meta_p = exp_dir / "experiment.json"
            meta = json.loads(meta_p.read_text(encoding="utf-8"))
            meta.pop("cases_digest", None)
            meta_p.write_text(json.dumps(meta), encoding="utf-8")

        _, summary = summarize_canonical_run_from_checkpoint(
            exp_dir,
            ordered_case_records=cases,
            expected_experiment_key=run.experiment_key,
            expected_mode="static",
            expected_cases_digest=md["cases_digest"],
            bootstrap_resamples=20,
        )
        if edit == "none":
            assert summary.summary_allowed is True
            assert summary.main_table is not None
            assert summary.main_table["bootstrap_ci"]["n_projects"] == 2
            assert summary.supplementary_tables is not None
            assert summary.supplementary_tables["expected_rules_recall"]["rule_instance_recall"] is None
        else:
            assert summary.summary_allowed is False, edit
            assert summary.main_table is None, edit
            assert summary.supplementary_tables is None, edit
            assert expected_reasons[edit] in summary.rejection_reasons, (edit, summary.rejection_reasons)


def test_compare_canonical_runs_rejects_tampered_manifest_and_identity() -> None:
    """Comparator must not bypass D1 cases_digest, experiment_key, expected_rules, or error_category checks."""
    from lean_faith.bench_manifest import compute_cases_digest

    s_recs = [
        _attach_d1_basis_fields(_make_manifest_record(f"c{i}", project_group=f"p{i}", gold_label="misformalized", expected_rules=["LSG001"], mode="static"))
        for i in range(2)
    ]
    k_recs = []
    for r in s_recs:
        kr = dict(r)
        kr["resume_keys"] = {"kernel": f"rk_kernel_{r['case_id']}"}
        k_recs.append(kr)
    digest = compute_cases_digest(s_recs)
    s_res = [_make_case_result(r, mode="static", experiment_key="exp_s", flagged=True) for r in s_recs]
    k_res = [_make_case_result(r, mode="kernel", experiment_key="exp_k", flagged=True) for r in k_recs]
    s_run = _make_run(s_recs, s_res, mode="static", experiment_key="exp_s", cases_digest=digest)
    k_run = _make_run(k_recs, k_res, mode="kernel", experiment_key="exp_k", cases_digest=digest)

    # Matching digest & identities pass
    ok_comp = compare_canonical_runs(
        s_run,
        k_run,
        left_cases=s_recs,
        right_cases=k_recs,
        left_experiment_key="exp_s",
        right_experiment_key="exp_k",
        left_cases_digest=digest,
        right_cases_digest=digest,
        left_flag_threshold="warn",
        right_flag_threshold="warn",
        n_resamples=50,
    )
    assert ok_comp.comparable is True

    # Full-overlap differing cases_digest rejected
    bad_k_run = _make_run(k_recs, k_res, mode="kernel", experiment_key="exp_k", cases_digest="sha256:other")
    bad_d = compare_canonical_runs(s_run, bad_k_run, left_cases=s_recs, right_cases=k_recs, n_resamples=50)
    assert bad_d.comparable is False
    assert any("manifest_cases_digest_mismatch" in x or "cases_digest_mismatch" in x for x in bad_d.incomparable_reasons)

    # Wrong expected_experiment_key rejected
    bad_ek = compare_canonical_runs(s_run, k_run, left_cases=s_recs, right_cases=k_recs, left_experiment_key="wrong_ek")
    assert bad_ek.comparable is False
    assert any("experiment_key_mismatch" in x for x in bad_ek.incomparable_reasons)

    # Tampered manifest order rejected
    rev_k = list(reversed(k_recs))
    bad_ord = compare_canonical_runs(s_run, k_run, left_cases=s_recs, right_cases=rev_k)
    assert bad_ord.comparable is False
    assert any("manifest_cases_digest_mismatch" in x for x in bad_ord.incomparable_reasons)

    # Disagreed expected_rules / gold_error_category on shared pair_key rejected
    r_left = _make_manifest_record("z1", project_group="p0", gold_label="misformalized", error_category="cat_a", expected_rules=["LSG001"], mode="static")
    r_right = _make_manifest_record("z1", project_group="p0", gold_label="misformalized", error_category="cat_b", expected_rules=["LSG202"], mode="kernel")
    bad_pair = compare_canonical_runs(
        _make_run([r_left], [_make_case_result(r_left, mode="static", experiment_key="es", flagged=True)], mode="static", experiment_key="es"),
        _make_run([r_right], [_make_case_result(r_right, mode="kernel", experiment_key="ek", flagged=True)], mode="kernel", experiment_key="ek"),
        left_cases=[r_left],
        right_cases=[r_right],
    )
    assert bad_pair.comparable is False
    assert any("expected_rules_mismatch" in x and "gold_error_category_mismatch" in x for x in bad_pair.incomparable_reasons)


@pytest.mark.slow
def test_cli_all_without_out_or_manifest_emits_paired_comparison(tmp_path: Path) -> None:
    """Acceptance-fix #3: --ablation all --no-llm prints paired comparison even without --out or --manifest-dir."""
    from lean_faith.ir import (
        AuditReport,
        DeclAuditResult,
        DeclIR,
        DynamicProbeSummary,
        LLMVerdict,
        ProbeOutput,
    )
    from lean_faith.pipeline import build_v2_report_from_v1

    runner = CliRunner()
    mixed_sample = tmp_path / "mixed.json"
    mixed_sample.write_text(
        json.dumps(
            [
                {
                    "id": f"m{i}",
                    "source": f"MechMath/LeanReviewBench/datasets/p{i}/projects/c{i}",
                    "dataset": f"p{i}",
                    "project_group": f"p{i}",
                    "decl_root": "thm_ok",
                    "label": "aligned",
                    "informal_spec": "True holds.",
                    "formal_code": "theorem thm_ok : True := trivial\n",
                }
                for i in range(2)
            ]
        ),
        encoding="utf-8",
    )
    lrb_repo = tmp_path / "LRB"
    for i in range(2):
        ds_dir = lrb_repo / "datasets" / f"p{i}"
        (ds_dir / "projects" / f"c{i}" / "formal").mkdir(parents=True)
        (ds_dir / "index.csv").write_text(f"id,root,status,mismatch_type\nc{i},thm_ok,aligned,none\n", encoding="utf-8")
        (ds_dir / "projects" / f"c{i}" / "informal.jsonl").write_text(json.dumps({"text": "True holds."}) + "\n", encoding="utf-8")
        (ds_dir / "projects" / f"c{i}" / "formal" / "Main.lean").write_text("theorem thm_ok : True := trivial\n", encoding="utf-8")

    def _fake_audit_v2_with_v1(request, policy=None):
        ps = "complete" if request.config.run_probes else "skipped"
        dr = DeclAuditResult(
            file_path=str(request.target),
            decl_name=request.config.decl_name or "thm_ok",
            kind="theorem",
            lifecycle_stage="post-proof",
            fingerprint="fp_ok",
            pretty_type="True",
            probe_status=ps,
            dynamic_probes=DynamicProbeSummary(probe_status=ps, ran=(ps == "complete")),
            llm_verdict=LLMVerdict(ran=False),
            findings=[],
        )
        rep1 = AuditReport(lean_version="4.24.0", target=str(request.target), results=[dr], errors=[])
        return build_v2_report_from_v1(rep1, policy, request=request), rep1

    def _fake_extract(files: list[Path], decl_name: str | None = None, timeout_s: float = 180.0) -> dict[Path, ProbeOutput]:
        manifest_path = files[0].parent / "manifest.json"
        by_file = (
            {e["file"]: e["decl"] for e in json.loads(manifest_path.read_text(encoding="utf-8"))}
            if manifest_path.is_file()
            else {}
        )
        return {
            fp: ProbeOutput(
                ok=True,
                lean_version="4.24.0",
                declarations=[DeclIR(declName=by_file.get(fp.name, "thm_ok"), kind="theorem", prettyType="True")],
            )
            for fp in files
        }

    def _fake_audit_extracted(file_path, probe, cfg, project_cfg, **kwargs):
        dname = cfg.decl_name or probe.declarations[0].declName
        ps = "complete" if cfg.run_probes else "skipped"
        return (
            [
                DeclAuditResult(
                    file_path=str(file_path),
                    decl_name=dname,
                    kind="theorem",
                    lifecycle_stage="post-proof",
                    fingerprint="fp_ok",
                    pretty_type="True",
                    probe_status=ps,
                    dynamic_probes=DynamicProbeSummary(probe_status=ps, ran=(ps == "complete")),
                    llm_verdict=LLMVerdict(ran=False),
                    findings=[],
                )
            ],
            0,
            [],
        )

    with (
        patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_audit_v2_with_v1),
        patch("lean_faith.bench.extract_files_batch", side_effect=_fake_extract),
        patch("lean_faith.bench._audit_extracted_file", side_effect=_fake_audit_extracted),
        patch("lean_faith.providers.ProviderLLMClient.create", side_effect=AssertionError("no LLM")),
    ):
        for ds_name, extra_args, expected_n in (
            ("mixed", ["--sample-file", str(mixed_sample)], "2"),
            ("mixed", ["--sample-file", str(mixed_sample), "--checkpoint", str(tmp_path / "ck_mixed")], "2"),
            ("leanreviewbench", ["--repo-dir", str(lrb_repo)], "2"),
            ("seed", [], "26"),
        ):
            res = runner.invoke(
                app,
                ["bench", "--dataset", ds_name, "--ablation", "all", "--no-llm", *extra_args],
            )
            assert res.exit_code == 0, (ds_name, res.output)
            assert "D3 Paired Comparison: static vs kernel" in res.output, (ds_name, res.output)
            assert "common_scored_n" in res.output, (ds_name, res.output)
            assert expected_n in res.output, (ds_name, res.output)

        # Verify custom --seed consistency between terminal output and --out JSON
        out_seed7 = tmp_path / "mixed_seed7.json"
        res_s7 = runner.invoke(
            app,
            [
                "bench",
                "--dataset",
                "mixed",
                "--sample-file",
                str(mixed_sample),
                "--ablation",
                "all",
                "--no-llm",
                "--seed",
                "7",
                "--out",
                str(out_seed7),
            ],
        )
        assert res_s7.exit_code == 0, res_s7.output
        assert "seed=7" in res_s7.output
        s7_data = json.loads(out_seed7.read_text(encoding="utf-8"))
        assert s7_data["ablation"]["static"]["canonical_summary"]["main_table"]["bootstrap_ci"]["seed"] == 7
        assert s7_data["comparisons"]["static_vs_kernel"]["paired_bootstrap"]["seed"] == 7


def test_cross_review_form_provenance_and_live_non_reusable() -> None:
    """Cross-review #1: strict bool flagged, empty experiment_key mismatch, input_verified/reusable consistency, keep live error."""
    r = _make_manifest_record("c0", mode="kernel", gold_label="misformalized")

    # 1. String "false" for flagged must NOT be coerced to True/TP
    res_str_flag = _make_case_result(r, mode="kernel", terminal_status="scored", flagged=True)
    res_str_flag.flagged = "false"  # type: ignore[assignment]
    s_nonbool = summarize_canonical_run(_make_run([r], [res_str_flag], mode="kernel"), ordered_case_records=[r])
    assert s_nonbool.summary_allowed is False and s_nonbool.main_table is None
    assert "invalid_flagged_type" in s_nonbool.rejection_reasons

    # Non-scored with non-bool flagged also rejected
    res_ns_bad = _make_case_result(r, mode="kernel", terminal_status="incomplete", flagged=False)
    res_ns_bad.flagged = "false"  # type: ignore[assignment]
    s_ns_bad = summarize_canonical_run(_make_run([r], [res_ns_bad], mode="kernel"), ordered_case_records=[r])
    assert s_ns_bad.summary_allowed is False
    assert "invalid_flagged_type" in s_ns_bad.rejection_reasons

    # 2. Empty run.experiment_key paired with non-empty result.experiment_key rejected
    res_bad_ek = _make_case_result(r, mode="kernel", experiment_key_override="bad_ek", flagged=True)
    run_empty_ek = _make_run([r], [res_bad_ek], mode="kernel", experiment_key="")
    s_ek = summarize_canonical_run(run_empty_ek, ordered_case_records=[r])
    assert s_ek.summary_allowed is False and s_ek.main_table is None
    assert "experiment_key_mismatch" in s_ek.rejection_reasons

    # Both empty experiment_key stays allowed for ephemeral in-memory fixtures
    res_both_empty = _make_case_result(r, mode="kernel", experiment_key_override="", flagged=True)
    s_both_empty = summarize_canonical_run(
        _make_run([r], [res_both_empty], mode="kernel", experiment_key=""),
        ordered_case_records=[r],
    )
    assert s_both_empty.summary_allowed is True

    # 3. Manifest says input_verified=True & reusable=True, result says False/False -> rejected
    res_unv = _make_case_result(r, mode="kernel", flagged=True)
    res_unv.input_verified = False
    res_unv.reusable = False
    s_unv = summarize_canonical_run(_make_run([r], [res_unv], mode="kernel"), ordered_case_records=[r])
    assert s_unv.summary_allowed is False and s_unv.main_table is None
    assert "input_verified_mismatch" in s_unv.rejection_reasons
    assert "reusable_mismatch" in s_unv.rejection_reasons

    # Cache execution with unverified/non-reusable record rejected even if manifest agrees
    r_unv = _make_manifest_record("c_unv", mode="kernel", gold_label="misformalized")
    r_unv["input_verified"] = False
    r_unv["reusable"] = False
    res_cache_unv = _make_case_result(r_unv, mode="kernel", terminal_status="error", error_category="execution_error")
    res_cache_unv.input_verified = False
    res_cache_unv.reusable = False
    res_cache_unv.execution_source = "cache"
    s_cache_unv = summarize_canonical_run(
        _make_run([r_unv], [res_cache_unv], mode="kernel"),
        ordered_case_records=[r_unv],
    )
    assert s_cache_unv.summary_allowed is False
    assert "cache_reuse_unverified" in s_cache_unv.rejection_reasons

    # 4. Live non-reusable error sample (both manifest & result False) stays in execution denominator N
    res_live_err = _make_case_result(r_unv, mode="kernel", terminal_status="error", error_category="execution_error")
    res_live_err.input_verified = False
    res_live_err.reusable = False
    res_live_err.execution_source = "live"
    s_live_err = summarize_canonical_run(
        _make_run([r_unv], [res_live_err], mode="kernel"),
        ordered_case_records=[r_unv],
    )
    assert s_live_err.summary_allowed is True
    assert s_live_err.main_table is not None
    assert s_live_err.main_table["n"] == 1
    assert s_live_err.main_table["state_counts"]["error"] == 1


def test_cross_review_comparator_eligibility_and_exact_ratio_deltas() -> None:
    """Cross-review #2 & #3: case_id / dataset_kind / cases_digest eligibility and unrounded ratio deltas."""

    def _pair_fixture(n: int = 3, l_limit: int = 1, r_limit: int = 2, *, all_scored: bool = False):
        lc = [_make_manifest_record(str(i), mode="static", project_group=f"p{i}", gold_label="misformalized") for i in range(n)]
        rc = [_make_manifest_record(str(i), mode="kernel", project_group=f"p{i}", gold_label="misformalized") for i in range(n)]
        lr = [
            _make_case_result(
                rec,
                mode="static",
                experiment_key="es",
                flagged=(i < l_limit),
                terminal_status=("scored" if (all_scored or i < l_limit) else "incomplete"),
            )
            for i, rec in enumerate(lc)
        ]
        rr = [
            _make_case_result(
                rec,
                mode="kernel",
                experiment_key="ek",
                flagged=(i < r_limit),
                terminal_status=("scored" if (all_scored or i < r_limit) else "incomplete"),
            )
            for i, rec in enumerate(rc)
        ]
        return (
            _make_run(lc, lr, mode="static", experiment_key="es"),
            lc,
            _make_run(rc, rr, mode="kernel", experiment_key="ek"),
            rc,
        )

    # 1. Shared pair_key with different case_id -> incomparable
    l_id, lc_id, r_id, rc_id = _pair_fixture()
    rc_id[0]["case_id"] = "other"
    r_id.results[0].case_id = "other"
    c_id = compare_canonical_runs(l_id, r_id, left_cases=lc_id, right_cases=rc_id, n_resamples=20)
    assert c_id.comparable is False
    assert any("case_id_mismatch" in x for x in c_id.incomparable_reasons)

    # 2. One-sided missing dataset_kind -> incomparable; both empty -> allowed
    l_dk, lc_dk, r_dk, rc_dk = _pair_fixture()
    r_dk.dataset_kind = ""
    c_dk = compare_canonical_runs(l_dk, r_dk, left_cases=lc_dk, right_cases=rc_dk, n_resamples=20)
    assert c_dk.comparable is False
    assert any("missing_dataset_kind" in x for x in c_dk.incomparable_reasons)

    l_dk.dataset_kind = ""
    c_dk_both_empty = compare_canonical_runs(l_dk, r_dk, left_cases=lc_dk, right_cases=rc_dk, n_resamples=20)
    assert c_dk_both_empty.comparable is True

    # 3. Full-overlap one-sided missing cases_digest -> incomparable
    l_dg, lc_dg, r_dg, rc_dg = _pair_fixture()
    r_dg.cases_digest = "sha256:" + "1" * 64
    c_dg = compare_canonical_runs(l_dg, r_dg, left_cases=lc_dg, right_cases=rc_dg, n_resamples=20)
    assert c_dg.comparable is False
    assert any("missing_cases_digest" in x for x in c_dg.incomparable_reasons)

    # 4. Exact unrounded ratio deltas (forward & reverse)
    l_cov, lc_cov, r_cov, rc_cov = _pair_fixture(n=3, l_limit=1, r_limit=2, all_scored=False)
    c_cov_fwd = compare_canonical_runs(l_cov, r_cov, left_cases=lc_cov, right_cases=rc_cov, n_resamples=20)
    c_cov_rev = compare_canonical_runs(r_cov, l_cov, left_cases=rc_cov, right_cases=lc_cov, n_resamples=20)
    assert c_cov_fwd.full_coverage is not None and c_cov_rev.full_coverage is not None
    assert c_cov_fwd.full_coverage["coverage_delta"] == 0.3333
    assert c_cov_rev.full_coverage["coverage_delta"] == -0.3333
    assert c_cov_fwd.full_coverage["all_sample_accuracy_delta"] == 0.3333
    assert c_cov_rev.full_coverage["all_sample_accuracy_delta"] == -0.3333
    assert c_cov_fwd.common_coverage is not None and c_cov_rev.common_coverage is not None
    assert c_cov_fwd.common_coverage["coverage_delta"] == 0.3333
    assert c_cov_rev.common_coverage["coverage_delta"] == -0.3333

    l_acc, lc_acc, r_acc, rc_acc = _pair_fixture(n=3, l_limit=1, r_limit=2, all_scored=True)
    c_acc_fwd = compare_canonical_runs(l_acc, r_acc, left_cases=lc_acc, right_cases=rc_acc, n_resamples=20)
    c_acc_rev = compare_canonical_runs(r_acc, l_acc, left_cases=rc_acc, right_cases=lc_acc, n_resamples=20)
    assert c_acc_fwd.common_scored_comparison is not None and c_acc_rev.common_scored_comparison is not None
    assert c_acc_fwd.common_scored_comparison["deltas"]["accuracy"] == 0.3333
    assert c_acc_rev.common_scored_comparison["deltas"]["accuracy"] == -0.3333
    assert c_acc_fwd.common_scored_comparison["deltas"]["recall"] == 0.3333
    assert c_acc_rev.common_scored_comparison["deltas"]["recall"] == -0.3333
    assert c_acc_fwd.common_scored_comparison["deltas"]["fp_rate"] is None

    # F1 delta without pre-rounding: left TP=1, FP=4 -> F1=2/6=1/3; right TP=1, FP=1 -> F1=2/3
    f1_lc = [
        _make_manifest_record(f"f{i}", mode="static", project_group=f"p{i}", gold_label=("misformalized" if i == 0 else "aligned"))
        for i in range(5)
    ]
    f1_rc = [
        _make_manifest_record(f"f{i}", mode="kernel", project_group=f"p{i}", gold_label=("misformalized" if i == 0 else "aligned"))
        for i in range(5)
    ]
    f1_lr = [_make_case_result(rec, mode="static", experiment_key="es", flagged=True) for rec in f1_lc]
    f1_rr = [_make_case_result(rec, mode="kernel", experiment_key="ek", flagged=(i < 2)) for i, rec in enumerate(f1_rc)]
    f1_fwd = compare_canonical_runs(
        _make_run(f1_lc, f1_lr, mode="static", experiment_key="es"),
        _make_run(f1_rc, f1_rr, mode="kernel", experiment_key="ek"),
        left_cases=f1_lc,
        right_cases=f1_rc,
        n_resamples=20,
    )
    f1_rev = compare_canonical_runs(
        _make_run(f1_rc, f1_rr, mode="kernel", experiment_key="ek"),
        _make_run(f1_lc, f1_lr, mode="static", experiment_key="es"),
        left_cases=f1_rc,
        right_cases=f1_lc,
        n_resamples=20,
    )
    assert f1_fwd.common_scored_comparison is not None and f1_rev.common_scored_comparison is not None
    assert f1_fwd.common_scored_comparison["deltas"]["f1"] == 0.3333
    assert f1_rev.common_scored_comparison["deltas"]["f1"] == -0.3333


@pytest.mark.slow
def test_cli_digest_only_clean_run_vs_real_error_redaction(tmp_path: Path) -> None:
    """Cross-review #4: integer state_counts.error does not trigger redacted_fields=['error']; real errors still do."""
    from lean_faith.ir import AuditReport, DeclAuditResult, DynamicProbeSummary, LLMVerdict
    from lean_faith.pipeline import build_v2_report_from_v1

    runner = CliRunner()
    sample = tmp_path / "sample.json"
    sample.write_text(
        json.dumps(
            [
                {
                    "id": "m0",
                    "source": "MechMath/LeanReviewBench/datasets/p0/projects/c0",
                    "dataset": "p0",
                    "project_group": "p0",
                    "decl_root": "ok",
                    "label": "aligned",
                    "informal_spec": "True holds.",
                    "formal_code": "theorem ok : True := trivial\n",
                }
            ]
        ),
        encoding="utf-8",
    )

    def _fake_ok(request, policy=None):
        ps = "complete" if request.config.run_probes else "skipped"
        dr = DeclAuditResult(
            file_path=str(request.target),
            decl_name=request.config.decl_name or "ok",
            kind="theorem",
            lifecycle_stage="post-proof",
            fingerprint="fp_ok",
            pretty_type="True",
            probe_status=ps,
            dynamic_probes=DynamicProbeSummary(probe_status=ps, ran=(ps == "complete")),
            llm_verdict=LLMVerdict(ran=False),
            findings=[],
        )
        rep1 = AuditReport(lean_version="4.24.0", target=str(request.target), results=[dr], errors=[])
        return build_v2_report_from_v1(rep1, policy, request=request), rep1

    out_clean = tmp_path / "clean.json"
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_ok):
        res_clean = runner.invoke(
            app,
            ["bench", "--dataset", "mixed", "--sample-file", str(sample), "--ablation", "all", "--no-llm", "--out", str(out_clean)],
        )
    assert res_clean.exit_code == 0, res_clean.output
    clean_data = json.loads(out_clean.read_text(encoding="utf-8"))
    assert clean_data["redacted_fields"] == []
    assert clean_data["ablation"]["static"]["canonical_summary"]["main_table"]["state_counts"]["error"] == 0
    assert isinstance(clean_data["ablation"]["static"]["canonical_summary"]["main_table"]["state_counts"]["error"], int)

    # 2. Normal CLI execution error: raw message never leaks, integer state_counts.error stays int
    secret = "CROSS_REVIEW_SECRET_ERR: boom 4242!"
    out_err = tmp_path / "err.json"
    with patch("lean_faith.bench.audit_v2_with_v1", side_effect=RuntimeError(secret)):
        res_err = runner.invoke(
            app,
            ["bench", "--dataset", "mixed", "--sample-file", str(sample), "--ablation", "static", "--out", str(out_err)],
        )
    assert res_err.exit_code == 0, res_err.output
    err_text = out_err.read_text(encoding="utf-8")
    assert secret not in res_err.output
    assert secret not in err_text
    err_data = json.loads(err_text)
    assert err_data["details"][0]["error"] == "execution_error"
    assert err_data["canonical_summary"]["main_table"]["state_counts"]["error"] == 1
    assert isinstance(err_data["canonical_summary"]["main_table"]["state_counts"]["error"], int)

    # 3. Unsanitized raw "error" string reaching CLI _write_redacted_out is still redacted & recorded in redacted_fields
    def _raw_legacy_row(*args, **kwargs):
        row = project_legacy_row(*args, **kwargs)
        row["error"] = secret
        return row

    out_raw_err = tmp_path / "raw_err.json"
    with (
        patch("lean_faith.bench.audit_v2_with_v1", side_effect=RuntimeError(secret)),
        patch("lean_faith.bench.project_legacy_row", side_effect=_raw_legacy_row),
    ):
        res_raw = runner.invoke(
            app,
            ["bench", "--dataset", "mixed", "--sample-file", str(sample), "--ablation", "static", "--out", str(out_raw_err)],
        )
    assert res_raw.exit_code == 0, res_raw.output
    raw_text = out_raw_err.read_text(encoding="utf-8")
    assert secret not in raw_text
    raw_data = json.loads(raw_text)
    assert "error" in raw_data["redacted_fields"]
    assert raw_data["redaction_applied"] is True
    assert raw_data["canonical_summary"]["main_table"]["state_counts"]["error"] == 1
    assert isinstance(raw_data["canonical_summary"]["main_table"]["state_counts"]["error"], int)
