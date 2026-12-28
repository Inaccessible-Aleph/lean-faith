"""Benchmark metrics, statistical confidence intervals, trivial baselines, project splits,
unified flagging/config helpers, and terminal summary rendering.
"""

from __future__ import annotations

import random
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

from rich.console import Console
from rich.table import Table

from lean_faith import __version__
from lean_faith.ir import Finding, Severity
from lean_faith.pipeline import AuditConfig


def is_findings_flagged(findings: list[Finding], flag_threshold: Severity) -> bool:
    """Canonical severity-threshold check shared by official `audit` and all benchmark suites."""
    return any(f.severity.rank() >= flag_threshold.rank() for f in findings)


def build_benchmark_audit_config(
    *,
    ablation: Literal["static", "kernel", "llm"],
    decl_name: str | None = None,
    inline_spec: str | None = None,
    model: str = "gpt-5.4-mini",
    judge_model: str | None = None,
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    base_url: str | None = None,
    samples: int = 1,
    dealias: bool = True,
    verify_witness: bool = False,
) -> AuditConfig:
    """Build a canonical `AuditConfig` for reproducible benchmark runs across all datasets."""
    return AuditConfig(
        decl_name=decl_name or None,
        inline_spec=inline_spec or None,
        run_probes=(ablation in ("kernel", "llm")),
        run_llm=(ablation == "llm"),
        model=model,
        judge_model=judge_model,
        escalate_model=escalate_model,
        provider=provider,
        judge_provider=judge_provider,
        base_url=base_url,
        samples=samples,
        dealias=dealias,
        verify_witness=verify_witness,
        use_cache=False,
    )


def _tally_execution_modes(details: list[dict[str, Any]]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for d in details:
        mode = str(d.get("execution_mode") or "").strip()
        if mode:
            counts[mode] = counts.get(mode, 0) + 1
    return dict(sorted(counts.items()))


def compute_trivial_baselines(tp: int, fp: int, tn: int, fn: int) -> dict[str, dict[str, float]]:
    """Compute exact 'always-misaligned' and 'always-aligned' trivial baselines for a dataset."""
    pos = tp + fn
    neg = fp + tn
    n = pos + neg
    if n == 0:
        zero = {"accuracy": 0.0, "precision": 0.0, "recall": 0.0, "f1": 0.0, "fp_rate": 0.0}
        return {"all_misaligned": dict(zero), "all_aligned": dict(zero)}

    all_mis_acc = pos / n
    all_mis_f1 = (2 * pos / (2 * pos + neg)) if pos else 0.0
    return {
        "all_misaligned": {
            "accuracy": round(all_mis_acc, 4),
            "precision": round(all_mis_acc, 4),
            "recall": 1.0 if pos else 0.0,
            "f1": round(all_mis_f1, 4),
            "fp_rate": 1.0 if neg else 0.0,
        },
        "all_aligned": {
            "accuracy": round(neg / n, 4),
            "precision": 0.0,
            "recall": 0.0,
            "f1": 0.0,
            "fp_rate": 0.0,
        },
    }


def compute_bootstrap_ci(
    outcomes: list[str],
    n_resamples: int = 2000,
    alpha: float = 0.05,
    seed: int = 42,
) -> dict[str, list[float]]:
    """Compute deterministic percentile bootstrap 95% CIs for Accuracy and F1."""
    valid = [o for o in outcomes if o in ("TP", "FP", "TN", "FN")]
    if not valid:
        return {"accuracy_ci_95": [0.0, 0.0], "f1_ci_95": [0.0, 0.0]}

    rng = random.Random(seed)
    n = len(valid)
    accs: list[float] = []
    f1s: list[float] = []
    for _ in range(n_resamples):
        sample = rng.choices(valid, k=n)
        tp = sample.count("TP")
        fp = sample.count("FP")
        tn = sample.count("TN")
        fn = sample.count("FN")
        accs.append((tp + tn) / n)
        denom = 2 * tp + fp + fn
        f1s.append((2 * tp / denom) if denom else 0.0)

    accs.sort()
    f1s.sort()
    lo_idx = max(0, int((alpha / 2.0) * n_resamples))
    hi_idx = min(n_resamples - 1, int((1.0 - alpha / 2.0) * n_resamples))
    return {
        "accuracy_ci_95": [round(accs[lo_idx], 4), round(accs[hi_idx], 4)],
        "f1_ci_95": [round(f1s[lo_idx], 4), round(f1s[hi_idx], 4)],
    }


def compute_per_category_recall(details: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Compute per-error-category recall across all gold-misformalized items."""
    counts: dict[str, list[int]] = {}
    for d in details:
        if d.get("gold") != "misformalized":
            continue
        outcome = d.get("outcome")
        if outcome not in ("TP", "FN"):
            continue
        cat = str(
            d.get("error_category")
            or d.get("sci_gold")
            or d.get("category")
            or d.get("dataset")
            or "unknown"
        ).strip()
        if not cat or cat.lower() == "aligned":
            cat = "unknown"
        pair = counts.setdefault(cat, [0, 0])
        pair[1] += 1
        if outcome == "TP":
            pair[0] += 1

    return {
        cat: {
            "tp": tp_c,
            "total": tot_c,
            "recall": round(tp_c / tot_c, 4) if tot_c else 0.0,
        }
        for cat, (tp_c, tot_c) in sorted(counts.items())
    }


def _extract_project_group(item: dict[str, Any]) -> str:
    """Derive a stable project-level group key to prevent cross-split leakage."""
    for key in ("project_group", "project", "dataset"):
        val = str(item.get(key) or "").strip()
        if val:
            return val
    src = str(item.get("source") or "").strip()
    if "/datasets/" in src:
        tail = src.split("/datasets/", 1)[1]
        return tail.split("/", 1)[0]
    if src:
        if src.startswith("LARK-Lab/FormalRx"):
            return f"formalrx:{item.get('id', 'unknown')}"
        return src
    if item.get("file"):
        return f"seed:{Path(str(item['file'])).stem}"
    return str(item.get("id") or "unknown")


def split_items_by_project(
    items: list[dict[str, Any]],
    split: str = "all",
    dev_ratio: float = 0.3,
    seed: int = 42,
) -> list[dict[str, Any]]:
    """Partition benchmark items by project group so no project crosses dev/test splits."""
    annotated: list[dict[str, Any]] = []
    for it in items:
        copy = dict(it)
        copy["project_group"] = _extract_project_group(it)
        annotated.append(copy)

    norm_split = split.strip().lower()
    if norm_split == "all" or not annotated:
        return annotated

    groups = sorted({it["project_group"] for it in annotated})
    rng = random.Random(seed)
    rng.shuffle(groups)
    if len(groups) == 1:
        dev_groups = set(groups) if norm_split == "dev" else set()
    else:
        n_dev = max(1, min(len(groups) - 1, round(len(groups) * dev_ratio)))
        dev_groups = set(groups[:n_dev])

    if norm_split == "dev":
        return [it for it in annotated if it["project_group"] in dev_groups]
    if norm_split == "test":
        return [it for it in annotated if it["project_group"] not in dev_groups]
    raise ValueError(f"Unsupported split `{split}` (expected `all`, `dev`, or `test`).")


@dataclass
class BenchMetrics:
    dataset: str
    total: int
    tp: int
    fp: int
    tn: int
    fn: int
    total_tokens: int = 0
    errors: int = 0
    ablation_mode: str = "full"
    project_split: str = "all"
    flag_threshold: str = "warn"
    execution_modes: dict[str, int] = field(default_factory=dict)
    bootstrap_ci_95: dict[str, list[float]] = field(default_factory=dict)
    per_category_recall: dict[str, dict[str, Any]] = field(default_factory=dict)

    @property
    def accuracy(self) -> float:
        denom = self.tp + self.fp + self.tn + self.fn
        return (self.tp + self.tn) / denom if denom else 0.0

    @property
    def precision(self) -> float:
        return self.tp / (self.tp + self.fp) if (self.tp + self.fp) else 0.0

    @property
    def recall(self) -> float:
        return self.tp / (self.tp + self.fn) if (self.tp + self.fn) else 0.0

    @property
    def f1(self) -> float:
        p, r = self.precision, self.recall
        return (2 * p * r / (p + r)) if (p + r) else 0.0

    @property
    def fp_rate(self) -> float:
        return self.fp / (self.fp + self.tn) if (self.fp + self.tn) else 0.0

    def to_dict(self) -> dict[str, Any]:
        return {
            "tool_version": __version__,
            "dataset": self.dataset,
            "ablation_mode": self.ablation_mode,
            "project_split": self.project_split,
            "flag_threshold": self.flag_threshold,
            "execution_modes": self.execution_modes,
            "total": self.total,
            "tp": self.tp,
            "fp": self.fp,
            "tn": self.tn,
            "fn": self.fn,
            "accuracy": round(self.accuracy, 4),
            "precision": round(self.precision, 4),
            "recall": round(self.recall, 4),
            "f1": round(self.f1, 4),
            "fp_rate": round(self.fp_rate, 4),
            "bootstrap_ci_95": self.bootstrap_ci_95,
            "trivial_baselines": compute_trivial_baselines(self.tp, self.fp, self.tn, self.fn),
            "per_category_recall": self.per_category_recall,
            "total_tokens": self.total_tokens,
            "avg_tokens_per_case": round(self.total_tokens / self.total, 1) if self.total else 0.0,
            "errors": self.errors,
        }


def _print_bench_summary(
    metrics: BenchMetrics,
    details: list[dict[str, Any]],
    console: Console,
) -> None:
    table = Table(
        title=f"lean-faith Benchmark: {metrics.dataset} [{metrics.ablation_mode} | split={metrics.project_split}]"
    )
    table.add_column("Metric", style="bold")
    table.add_column("Value")
    d = metrics.to_dict()
    for k, v in d.items():
        if k in ("trivial_baselines", "per_category_recall", "bootstrap_ci_95"):
            continue
        table.add_row(k, str(v))
    ci = d.get("bootstrap_ci_95") or {}
    if ci:
        table.add_row("accuracy_ci_95", str(ci.get("accuracy_ci_95")))
        table.add_row("f1_ci_95", str(ci.get("f1_ci_95")))
    tb = d.get("trivial_baselines") or {}
    if tb:
        am = tb.get("all_misaligned", {})
        aa = tb.get("all_aligned", {})
        table.add_row(
            "baseline: all_misaligned",
            f"acc={am.get('accuracy')} f1={am.get('f1')} fpr={am.get('fp_rate')}",
        )
        table.add_row(
            "baseline: all_aligned",
            f"acc={aa.get('accuracy')} f1={aa.get('f1')} fpr={aa.get('fp_rate')}",
        )
    console.print(table)

    pcr = d.get("per_category_recall") or {}
    if pcr:
        cat_table = Table(title="Per-Category Recall")
        cat_table.add_column("Error Category", style="bold")
        cat_table.add_column("TP / Total")
        cat_table.add_column("Recall")
        for cat, stats in pcr.items():
            cat_table.add_row(cat, f"{stats['tp']} / {stats['total']}", f"{stats['recall']:.4f}")
        console.print(cat_table)

    misses = [d for d in details if d.get("outcome") in ("FP", "FN") or "error" in d]
    if misses:
        console.print("[yellow]Mismatches / Errors:[/yellow]")
        for m in misses[:10]:
            console.print(f"  - {m}")
