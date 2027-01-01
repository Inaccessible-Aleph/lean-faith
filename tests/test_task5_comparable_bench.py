"""Task 5 tests: Comparable benchmarks (trivial baselines, per-category recall, bootstrap CIs,
project-level dev/test split with zero leakage, and layer-by-layer ablation).
"""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from lean_faith.bench import (
    BenchMetrics,
    compute_bootstrap_ci,
    compute_per_category_recall,
    compute_trivial_baselines,
    run_seed_benchmark,
    split_items_by_project,
)


def test_trivial_baselines_match_leanreviewbench_math() -> None:
    """Task 5A: All-misaligned & all-aligned trivial baselines (110 mis / 87 aligned -> 55.8% Acc, 71.7% F1)."""
    # Example with 110 misaligned (74 TP + 36 FN) and 87 aligned (12 FP + 75 TN)
    baselines = compute_trivial_baselines(tp=74, fp=12, tn=75, fn=36)
    all_mis = baselines["all_misaligned"]
    all_ok = baselines["all_aligned"]

    assert abs(all_mis["accuracy"] - (110 / 197)) < 1e-3
    assert abs(all_mis["f1"] - (220 / 307)) < 1e-3
    assert all_mis["recall"] == 1.0
    assert all_mis["fp_rate"] == 1.0

    assert abs(all_ok["accuracy"] - (87 / 197)) < 1e-3
    assert all_ok["f1"] == 0.0
    assert all_ok["recall"] == 0.0
    assert all_ok["fp_rate"] == 0.0

    m = BenchMetrics(dataset="LeanReviewBench(197)", total=197, tp=74, fp=12, tn=75, fn=36)
    d = m.to_dict()
    assert "trivial_baselines" in d
    assert "all_misaligned" in d["trivial_baselines"]
    assert "all_aligned" in d["trivial_baselines"]


def test_per_category_recall_and_bootstrap_ci() -> None:
    """Task 5B: Per-category recall and deterministic 95% bootstrap confidence intervals."""
    details = [
        {"id": "1", "gold": "misformalized", "error_category": "vacuity", "outcome": "TP"},
        {"id": "2", "gold": "misformalized", "error_category": "vacuity", "outcome": "TP"},
        {"id": "3", "gold": "misformalized", "error_category": "bounds", "outcome": "TP"},
        {"id": "4", "gold": "misformalized", "error_category": "bounds", "outcome": "FN"},
        {"id": "5", "gold": "aligned", "error_category": "aligned", "outcome": "TN"},
        {"id": "6", "gold": "aligned", "error_category": "aligned", "outcome": "FP"},
    ]
    rec = compute_per_category_recall(details)
    assert rec["vacuity"] == {"tp": 2, "total": 2, "recall": 1.0}
    assert rec["bounds"] == {"tp": 1, "total": 2, "recall": 0.5}
    assert "aligned" not in rec

    ci1 = compute_bootstrap_ci([d["outcome"] for d in details], n_resamples=1000, seed=42)
    ci2 = compute_bootstrap_ci([d["outcome"] for d in details], n_resamples=1000, seed=42)
    assert ci1 == ci2  # Deterministic with fixed seed
    lo_acc, hi_acc = ci1["accuracy_ci_95"]
    lo_f1, hi_f1 = ci1["f1_ci_95"]
    assert 0.0 <= lo_acc <= hi_acc <= 1.0
    assert 0.0 <= lo_f1 <= hi_f1 <= 1.0


def test_project_level_dev_test_split_has_zero_project_leakage() -> None:
    """Task 5C: Splitting by project ensures no project appears in both dev and test."""
    items = [
        {"id": f"c_{proj}_{i}", "source": f"MechMath/LeanReviewBench/datasets/{proj}/projects/case_{i}", "label": "aligned"}
        for proj in ("apap", "arklib", "pnt", "carleson", "etp", "sphere")
        for i in range(4)
    ]
    dev = split_items_by_project(items, split="dev", dev_ratio=0.33, seed=42)
    test = split_items_by_project(items, split="test", dev_ratio=0.33, seed=42)

    assert len(dev) > 0 and len(test) > 0
    assert len(dev) + len(test) == len(items)

    dev_projects = {it["project_group"] for it in dev}
    test_projects = {it["project_group"] for it in test}
    assert dev_projects.isdisjoint(test_projects), f"Project leakage: {dev_projects & test_projects}"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_seed_layer_by_layer_ablation_static_vs_kernel() -> None:
    """Task 5D: Layer-by-layer ablation on identical seed data compares static-only vs static+kernel."""
    from io import StringIO

    from rich.console import Console

    seed_dir = Path(__file__).resolve().parent.parent / "benchmarks" / "seed_cases"
    buf = StringIO()
    con = Console(file=buf, force_terminal=False)

    m_static, _ = run_seed_benchmark(seed_dir=seed_dir, ablation="static", console=con)
    m_kernel, _ = run_seed_benchmark(seed_dir=seed_dir, ablation="kernel", console=con)

    # Same dataset, static-only misses kernel-only cases (LSG201/LSG202/LSG203/LSG205/LSG206),
    # while static+kernel catches all 16/16 misformalized with 0 FP!
    assert m_static.total == m_kernel.total == 26
    assert m_static.tp < m_kernel.tp
    assert m_kernel.tp == 16 and m_kernel.fp == 0
    assert m_kernel.bootstrap_ci_95["accuracy_ci_95"] == [1.0, 1.0]
    assert len(m_kernel.per_category_recall) >= 5
