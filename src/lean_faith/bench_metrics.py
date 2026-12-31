"""Benchmark metrics, D3 canonical scoring, paired cross-mode comparison,
project-grouped bootstrap confidence intervals, trivial baselines, project splits,
unified flagging/config helpers, and terminal summary rendering.
"""

from __future__ import annotations

import random
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import TYPE_CHECKING, Any, Literal

from rich.console import Console
from rich.table import Table

from lean_faith import __version__
from lean_faith.audit_result import canonical_digest
from lean_faith.ir import Finding, Severity
from lean_faith.pipeline import AuditConfig

if TYPE_CHECKING:
    from lean_faith.bench_checkpoint import CanonicalBenchRun, CanonicalCaseResult

TERMINAL_STATES: tuple[str, ...] = ("error", "fallback", "incomplete", "abstain", "scored")
VALID_GOLD_LABELS: frozenset[str] = frozenset({"misformalized", "aligned"})
MODEL_POSITIVE_VERDICTS: frozenset[str] = frozenset({"MISFORMALIZED", "SUSPICIOUS"})
MODEL_NEGATIVE_VERDICTS: frozenset[str] = frozenset({"ALIGNED"})
BENCH_SCORING_PROTOCOL_VERSION = "2.0"


class FormalSummaryRejectedError(ValueError):
    """Raised when `strict=True` and a canonical run fails D3 formal summary checks."""

    def __init__(self, reasons: Sequence[str]) -> None:
        self.reasons = list(reasons)
        super().__init__(f"Formal benchmark summary rejected: {', '.join(self.reasons)}")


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
    retention: str | None = None,
) -> AuditConfig:
    """Build a canonical `AuditConfig` for reproducible benchmark runs across all datasets."""
    from lean_faith.audit_result import RetentionPolicy

    eff_ret = RetentionPolicy(retention.strip().lower()) if retention else None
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
        retention=eff_ret,
    )


def _safe_ratio(numerator: int, denominator: int, ndigits: int = 4) -> float | None:
    """Return `round(numerator / denominator, ndigits)`, or `None` when denominator is zero."""
    if denominator <= 0:
        return None
    return round(numerator / denominator, ndigits)


def _ratio_delta(
    right_num: int,
    right_den: int,
    left_num: int,
    left_den: int,
    ndigits: int = 4,
) -> float | None:
    """Compute `round((right_num / right_den) - (left_num / left_den), ndigits)` without pre-rounding."""
    if right_den <= 0 or left_den <= 0:
        return None
    return round((right_num / right_den) - (left_num / left_den), ndigits)


def format_metric_rate(value: float | None, *, percent: bool = False) -> str:
    """Format a nullable metric ratio for human display (`N/A` when `None`)."""
    if value is None:
        return "N/A"
    if percent:
        return f"{value * 100:.2f}%"
    return f"{value:.4f}"


def _derive_confusion_outcome(gold_label: str, flagged: bool) -> Literal["TP", "FP", "TN", "FN"]:
    if gold_label == "misformalized":
        return "TP" if flagged else "FN"
    return "FP" if flagged else "TN"


def _compute_binary_metrics(
    tp: int,
    fp: int,
    tn: int,
    fn: int,
    *,
    allow_null: bool = True,
) -> dict[str, float | None]:
    scored = tp + fp + tn + fn
    acc = _safe_ratio(tp + tn, scored)
    prec = _safe_ratio(tp, tp + fp)
    rec = _safe_ratio(tp, tp + fn)
    f1 = _safe_ratio(2 * tp, 2 * tp + fp + fn)
    fpr = _safe_ratio(fp, fp + tn)
    if not allow_null:
        return {
            "accuracy": 0.0 if acc is None else acc,
            "precision": 0.0 if prec is None else prec,
            "recall": 0.0 if rec is None else rec,
            "f1": 0.0 if f1 is None else f1,
            "fp_rate": 0.0 if fpr is None else fpr,
        }
    return {
        "accuracy": acc,
        "precision": prec,
        "recall": rec,
        "f1": f1,
        "fp_rate": fpr,
    }


def _tally_execution_modes(details: list[dict[str, Any]]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for d in details:
        mode = str(d.get("execution_mode") or "").strip()
        if mode:
            counts[mode] = counts.get(mode, 0) + 1
    return dict(sorted(counts.items()))


def _tally_strings(values: Sequence[str]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for v in values:
        s = str(v or "").strip()
        if s:
            counts[s] = counts.get(s, 0) + 1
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


def compute_canonical_trivial_baselines(
    tp: int,
    fp: int,
    tn: int,
    fn: int,
) -> dict[str, dict[str, float | None]]:
    """Compute trivial baselines using `None` whenever a denominator is zero."""
    pos = tp + fn
    neg = fp + tn
    n = pos + neg
    if n == 0:
        na: dict[str, float | None] = {
            "accuracy": None,
            "precision": None,
            "recall": None,
            "f1": None,
            "fp_rate": None,
        }
        return {"all_misaligned": dict(na), "all_aligned": dict(na)}
    return {
        "all_misaligned": {
            "accuracy": _safe_ratio(pos, n),
            "precision": _safe_ratio(pos, n),
            "recall": _safe_ratio(pos, pos),
            "f1": _safe_ratio(2 * pos, 2 * pos + neg),
            "fp_rate": _safe_ratio(neg, neg),
        },
        "all_aligned": {
            "accuracy": _safe_ratio(neg, n),
            "precision": None,
            "recall": 0.0 if pos else None,
            "f1": 0.0 if pos else None,
            "fp_rate": 0.0 if neg else None,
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


def _percentile_ci(
    values: list[float],
    confidence_level: float,
) -> list[float] | None:
    if not values:
        return None
    sorted_vals = sorted(values)
    n = len(sorted_vals)
    alpha = 1.0 - confidence_level
    lo_idx = max(0, int((alpha / 2.0) * n))
    hi_idx = min(n - 1, int((1.0 - alpha / 2.0) * n))
    return [round(sorted_vals[lo_idx], 4), round(sorted_vals[hi_idx], 4)]


def compute_project_bootstrap_ci(
    rows: Sequence[Mapping[str, Any]],
    *,
    n_resamples: int = 2000,
    confidence_level: float = 0.95,
    seed: int = 42,
    min_projects: int = 2,
) -> dict[str, Any]:
    """Compute deterministic project-cluster percentile bootstrap CIs for scored cases.

    When fewer than `min_projects` distinct project groups exist in the scored set,
    returns `descriptive_only=True` with `None` confidence intervals.
    """
    if not (0.0 < confidence_level < 1.0):
        raise ValueError(f"confidence_level must be in (0, 1) (got {confidence_level}).")
    if n_resamples < 1:
        raise ValueError(f"n_resamples must be >= 1 (got {n_resamples}).")

    by_group: dict[str, list[str]] = {}
    pair_keys: list[str] = []
    for r in rows:
        outcome = str(r.get("outcome") or "")
        if outcome not in ("TP", "FP", "TN", "FN"):
            continue
        grp = str(r.get("project_group") or "unknown").strip() or "unknown"
        pk = str(r.get("pair_key") or r.get("case_id") or "")
        if pk:
            pair_keys.append(pk)
        by_group.setdefault(grp, []).append(outcome)

    groups = sorted(by_group.keys())
    pair_keys_sorted = sorted(pair_keys)
    n_scored = sum(len(v) for v in by_group.values())
    meta: dict[str, Any] = {
        "method": "project_cluster_bootstrap",
        "seed": int(seed),
        "n_resamples": int(n_resamples),
        "confidence_level": float(confidence_level),
        "n_projects": len(groups),
        "n_scored_cases": n_scored,
        "project_groups_digest": canonical_digest(groups, namespace="bench_bootstrap_projects"),
        "sample_ids_digest": canonical_digest(pair_keys_sorted, namespace="bench_bootstrap_samples"),
        "descriptive_only": False,
        "note": None,
        "accuracy_ci": None,
        "f1_ci": None,
        "f1_valid_resamples": 0,
    }

    if n_scored == 0:
        meta["descriptive_only"] = True
        meta["note"] = "no scored cases; bootstrap CI not applicable"
        return meta

    if len(groups) < min_projects:
        meta["descriptive_only"] = True
        meta["note"] = (
            f"insufficient project groups ({len(groups)} < {min_projects}); "
            "descriptive statistics only"
        )
        return meta

    # Pre-aggregate per-group confusion counts for fast deterministic resampling
    group_counts: dict[str, tuple[int, int, int, int]] = {}
    for g in groups:
        outs = by_group[g]
        group_counts[g] = (
            outs.count("TP"),
            outs.count("FP"),
            outs.count("TN"),
            outs.count("FN"),
        )

    rng = random.Random(seed)
    k = len(groups)
    accs: list[float] = []
    f1s: list[float] = []
    for _ in range(n_resamples):
        tp = fp = tn = fn = 0
        for g in rng.choices(groups, k=k):
            gtp, gfp, gtn, gfn = group_counts[g]
            tp += gtp
            fp += gfp
            tn += gtn
            fn += gfn
        total = tp + fp + tn + fn
        if total > 0:
            accs.append((tp + tn) / total)
        f1_denom = 2 * tp + fp + fn
        if f1_denom > 0:
            f1s.append(2 * tp / f1_denom)

    meta["accuracy_ci"] = _percentile_ci(accs, confidence_level)
    meta["f1_ci"] = _percentile_ci(f1s, confidence_level)
    meta["f1_valid_resamples"] = len(f1s)
    if not f1s:
        meta["note"] = "f1 denominator was zero in all resamples"
    return meta


def compute_paired_project_bootstrap(
    paired_rows: Sequence[Mapping[str, Any]],
    *,
    n_resamples: int = 2000,
    confidence_level: float = 0.95,
    seed: int = 42,
    min_projects: int = 2,
) -> dict[str, Any]:
    """Compute deterministic paired project-cluster bootstrap CIs for `(right - left)` deltas."""
    if not (0.0 < confidence_level < 1.0):
        raise ValueError(f"confidence_level must be in (0, 1) (got {confidence_level}).")
    if n_resamples < 1:
        raise ValueError(f"n_resamples must be >= 1 (got {n_resamples}).")

    by_group: dict[str, list[tuple[str, str]]] = {}
    pair_keys: list[str] = []
    for r in paired_rows:
        lo = str(r.get("left_outcome") or "")
        ro = str(r.get("right_outcome") or "")
        if lo not in ("TP", "FP", "TN", "FN") or ro not in ("TP", "FP", "TN", "FN"):
            continue
        grp = str(r.get("project_group") or "unknown").strip() or "unknown"
        pk = str(r.get("pair_key") or "")
        if pk:
            pair_keys.append(pk)
        by_group.setdefault(grp, []).append((lo, ro))

    groups = sorted(by_group.keys())
    pair_keys_sorted = sorted(pair_keys)
    n_pairs = sum(len(v) for v in by_group.values())
    meta: dict[str, Any] = {
        "method": "project_cluster_paired_bootstrap",
        "seed": int(seed),
        "n_resamples": int(n_resamples),
        "confidence_level": float(confidence_level),
        "n_projects": len(groups),
        "n_common_scored_cases": n_pairs,
        "project_groups_digest": canonical_digest(groups, namespace="bench_paired_projects"),
        "sample_ids_digest": canonical_digest(pair_keys_sorted, namespace="bench_paired_samples"),
        "descriptive_only": False,
        "note": None,
        "accuracy_delta_ci": None,
        "f1_delta_ci": None,
        "f1_valid_resamples": 0,
    }

    if n_pairs == 0:
        meta["descriptive_only"] = True
        meta["note"] = "no common scored cases; paired bootstrap CI not applicable"
        return meta

    if len(groups) < min_projects:
        meta["descriptive_only"] = True
        meta["note"] = (
            f"insufficient project groups ({len(groups)} < {min_projects}); "
            "descriptive statistics only"
        )
        return meta

    # Pre-aggregate per-group (ltp, lfp, ltn, lfn, rtp, rfp, rtn, rfn)
    group_counts: dict[str, tuple[int, int, int, int, int, int, int, int]] = {}
    for g in groups:
        pairs = by_group[g]
        ltp = sum(1 for lo, _ in pairs if lo == "TP")
        lfp = sum(1 for lo, _ in pairs if lo == "FP")
        ltn = sum(1 for lo, _ in pairs if lo == "TN")
        lfn = sum(1 for lo, _ in pairs if lo == "FN")
        rtp = sum(1 for _, ro in pairs if ro == "TP")
        rfp = sum(1 for _, ro in pairs if ro == "FP")
        rtn = sum(1 for _, ro in pairs if ro == "TN")
        rfn = sum(1 for _, ro in pairs if ro == "FN")
        group_counts[g] = (ltp, lfp, ltn, lfn, rtp, rfp, rtn, rfn)

    rng = random.Random(seed)
    k = len(groups)
    acc_deltas: list[float] = []
    f1_deltas: list[float] = []
    for _ in range(n_resamples):
        ltp = lfp = ltn = lfn = 0
        rtp = rfp = rtn = rfn = 0
        for g in rng.choices(groups, k=k):
            c = group_counts[g]
            ltp += c[0]
            lfp += c[1]
            ltn += c[2]
            lfn += c[3]
            rtp += c[4]
            rfp += c[5]
            rtn += c[6]
            rfn += c[7]
        total = ltp + lfp + ltn + lfn
        if total > 0:
            left_acc = (ltp + ltn) / total
            right_acc = (rtp + rtn) / total
            acc_deltas.append(right_acc - left_acc)
        lf1_d = 2 * ltp + lfp + lfn
        rf1_d = 2 * rtp + rfp + rfn
        if lf1_d > 0 and rf1_d > 0:
            f1_deltas.append((2 * rtp / rf1_d) - (2 * ltp / lf1_d))

    meta["accuracy_delta_ci"] = _percentile_ci(acc_deltas, confidence_level)
    meta["f1_delta_ci"] = _percentile_ci(f1_deltas, confidence_level)
    meta["f1_valid_resamples"] = len(f1_deltas)
    if not f1_deltas:
        meta["note"] = "f1 denominator was zero in all resamples"
    return meta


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


def _compute_expected_rules_recall(
    joined_rows: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    """Summarize expected-rule recall separately from the binary confusion matrix."""
    cases_with_expected = 0
    all_expected_matched = 0
    scored_with_expected = 0
    scored_all_expected_matched = 0
    total_rule_instances = 0
    matched_rule_instances = 0
    scored_rule_instances = 0
    scored_matched_instances = 0

    by_rule_counts: dict[str, dict[str, int]] = {}
    missed_cases: list[dict[str, Any]] = []

    for row in joined_rows:
        exp = sorted({str(x).strip() for x in (row.get("expected_rules") or []) if str(x).strip()})
        if not exp:
            continue
        cases_with_expected += 1
        triggered = {str(x).strip() for x in (row.get("rules_triggered") or []) if str(x).strip()}
        is_scored = row.get("terminal_status") == "scored"
        if is_scored:
            scored_with_expected += 1
        missing = [r for r in exp if r not in triggered]
        if not missing:
            all_expected_matched += 1
            if is_scored:
                scored_all_expected_matched += 1
        else:
            missed_cases.append(
                {
                    "case_id": str(row.get("case_id") or ""),
                    "pair_key": str(row.get("pair_key") or ""),
                    "terminal_status": str(row.get("terminal_status") or ""),
                    "expected_rules": exp,
                    "rules_triggered": sorted(triggered),
                    "missing_rules": missing,
                }
            )
        for rule in exp:
            slot = by_rule_counts.setdefault(
                rule,
                {"expected": 0, "matched": 0, "scored_expected": 0, "scored_matched": 0},
            )
            slot["expected"] += 1
            total_rule_instances += 1
            hit = rule in triggered
            if hit:
                slot["matched"] += 1
                matched_rule_instances += 1
            if is_scored:
                slot["scored_expected"] += 1
                scored_rule_instances += 1
                if hit:
                    slot["scored_matched"] += 1
                    scored_matched_instances += 1

    by_rule: dict[str, dict[str, Any]] = {}
    for rule, c in sorted(by_rule_counts.items()):
        by_rule[rule] = {
            "expected": c["expected"],
            "matched": c["matched"],
            "missed": c["expected"] - c["matched"],
            "recall": _safe_ratio(c["matched"], c["expected"]),
            "scored_expected": c["scored_expected"],
            "scored_matched": c["scored_matched"],
            "scored_recall": _safe_ratio(c["scored_matched"], c["scored_expected"]),
        }

    return {
        "cases_with_expected_rules": cases_with_expected,
        "all_expected_matched": all_expected_matched,
        "case_match_rate": _safe_ratio(all_expected_matched, cases_with_expected),
        "scored_cases_with_expected_rules": scored_with_expected,
        "scored_all_expected_matched": scored_all_expected_matched,
        "scored_case_match_rate": _safe_ratio(scored_all_expected_matched, scored_with_expected),
        "total_expected_rule_instances": total_rule_instances,
        "matched_expected_rule_instances": matched_rule_instances,
        "rule_instance_recall": _safe_ratio(matched_rule_instances, total_rule_instances),
        "scored_expected_rule_instances": scored_rule_instances,
        "scored_matched_rule_instances": scored_matched_instances,
        "scored_rule_instance_recall": _safe_ratio(scored_matched_instances, scored_rule_instances),
        "by_rule": by_rule,
        "missed_cases": missed_cases,
    }


def _compute_model_verdict_table(joined_rows: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """Summarize raw model verdicts separately from the threshold-based main table."""
    counts: dict[str, int] = {}
    m_tp = m_fp = m_tn = m_fn = 0
    abstained_verdicts = 0
    unverdicted_scored = 0
    for row in joined_rows:
        lv = str(row.get("llm_verdict") or "").strip().upper()
        key = lv if lv else "none"
        counts[key] = counts.get(key, 0) + 1
        if lv == "UNDECIDABLE":
            abstained_verdicts += 1
        if row.get("terminal_status") != "scored":
            continue
        gold = str(row.get("gold_label") or "")
        if lv in MODEL_POSITIVE_VERDICTS:
            if gold == "misformalized":
                m_tp += 1
            elif gold == "aligned":
                m_fp += 1
        elif lv in MODEL_NEGATIVE_VERDICTS:
            if gold == "misformalized":
                m_fn += 1
            elif gold == "aligned":
                m_tn += 1
        else:
            unverdicted_scored += 1
    m_total = m_tp + m_fp + m_tn + m_fn
    return {
        "not_main_table": True,
        "verdict_counts": dict(sorted(counts.items())),
        "undecidable_count": abstained_verdicts,
        "scored_with_binary_model_verdict": m_total,
        "scored_without_binary_model_verdict": unverdicted_scored,
        "confusion_matrix": {"tp": m_tp, "fp": m_fp, "tn": m_tn, "fn": m_fn},
        "accuracy": _safe_ratio(m_tp + m_tn, m_total),
        "precision": _safe_ratio(m_tp, m_tp + m_fp),
        "recall": _safe_ratio(m_tp, m_tp + m_fn),
        "f1": _safe_ratio(2 * m_tp, 2 * m_tp + m_fp + m_fn),
        "fp_rate": _safe_ratio(m_fp, m_fp + m_tn),
    }


def _compute_usage_summary(results: Sequence[CanonicalCaseResult]) -> dict[str, Any]:
    new_in = 0
    new_out = 0
    new_total = 0
    model_calls = 0
    hist_in = 0
    hist_out = 0
    has_hist_in = False
    has_hist_out = False
    for r in results:
        u = r.usage or {}
        ni = max(0, int(u.get("new_input") or 0))
        no = max(0, int(u.get("new_output") or 0))
        nt = max(0, int(u.get("total_new_tokens") if u.get("total_new_tokens") is not None else ni + no))
        new_in += ni
        new_out += no
        new_total += nt
        model_calls += max(0, int(u.get("model_calls") or 0))
        if u.get("historical_input") is not None:
            has_hist_in = True
            hist_in += max(0, int(u["historical_input"]))
        if u.get("historical_output") is not None:
            has_hist_out = True
            hist_out += max(0, int(u["historical_output"]))
    n = len(results)
    return {
        "new_input": new_in,
        "new_output": new_out,
        "total_new_tokens": new_total,
        "avg_new_tokens_per_case": round(new_total / n, 2) if n > 0 else None,
        "model_calls": model_calls,
        "historical_input": hist_in if has_hist_in else None,
        "historical_output": hist_out if has_hist_out else None,
    }


def _build_main_table_and_supplements(
    joined_rows: Sequence[Mapping[str, Any]],
    joined_results: Sequence[CanonicalCaseResult],
    *,
    bootstrap_resamples: int,
    confidence_level: float,
    bootstrap_seed: int,
) -> tuple[dict[str, Any], dict[str, Any]]:
    state_counts = {s: 0 for s in TERMINAL_STATES}
    cm = {"tp": 0, "fp": 0, "tn": 0, "fn": 0}
    cat_counts: dict[str, list[int]] = {}
    all_pks: list[str] = []
    scored_pks: list[str] = []
    scored_rows_for_boot: list[dict[str, Any]] = []

    fallback_cases: list[dict[str, Any]] = []
    fallback_layers: list[str] = []
    fallback_reasons: list[str] = []
    incomplete_reasons: list[str] = []
    error_categories: list[str] = []
    abstain_reasons: list[str] = []
    exec_layers: list[str] = []
    exec_sources: list[str] = []
    incomplete_with_findings = 0
    total_certified = 0
    cases_with_cert = 0
    scored_cases_with_cert = 0
    lsg301_cases = 0

    for row, res in zip(joined_rows, joined_results, strict=True):
        pk = str(row["pair_key"])
        all_pks.append(pk)
        st = res.terminal_status
        state_counts[st] = state_counts.get(st, 0) + 1
        exec_layers.append(res.actual_execution_layer)
        exec_sources.append(res.execution_source)
        total_certified += max(0, int(res.certified_count or 0))
        if int(res.certified_count or 0) > 0:
            cases_with_cert += 1
        if "LSG301" in (res.rules_triggered or []):
            lsg301_cases += 1

        if st == "scored":
            scored_pks.append(pk)
            if int(res.certified_count or 0) > 0:
                scored_cases_with_cert += 1
            out = str(row["outcome"])
            cm[out.lower()] += 1
            scored_rows_for_boot.append(
                {
                    "pair_key": pk,
                    "project_group": str(row.get("project_group") or ""),
                    "outcome": out,
                }
            )
            if str(row.get("gold_label") or "") == "misformalized" and out in ("TP", "FN"):
                cat = str(row.get("gold_error_category") or "unknown").strip() or "unknown"
                if cat.lower() == "aligned":
                    cat = "unknown"
                pair = cat_counts.setdefault(cat, [0, 0])
                pair[1] += 1
                if out == "TP":
                    pair[0] += 1
        elif st == "fallback":
            fallback_layers.append(res.actual_execution_layer)
            fallback_reasons.extend(res.stage_reasons or res.reason_codes or ["elab_error"])
            fallback_cases.append(
                {
                    "case_id": res.case_id,
                    "pair_key": pk,
                    "actual_execution_layer": res.actual_execution_layer,
                    "stage_reasons": list(res.stage_reasons),
                    "reason_codes": list(res.reason_codes),
                    "rules_triggered": list(res.rules_triggered),
                    "flagged": res.flagged,
                    "max_severity": res.max_severity,
                }
            )
        elif st == "incomplete":
            incomplete_reasons.extend(res.reason_codes or res.stage_reasons or ["probe_incomplete"])
            if res.rules_triggered:
                incomplete_with_findings += 1
        elif st == "error":
            error_categories.append(res.error_category or "execution_error")
        elif st == "abstain":
            abstain_reasons.extend(res.reason_codes or ["llm_undecidable"])

    n = len(joined_rows)
    scored = state_counts["scored"]
    abstain = state_counts["abstain"]
    tp, fp, tn, fn = cm["tp"], cm["fp"], cm["tn"], cm["fn"]
    correct = tp + tn

    state_sum_ok = n == sum(state_counts.values())
    confusion_sum_ok = scored == (tp + fp + tn + fn)

    coverage_rate = _safe_ratio(scored, n)
    abstain_rate = _safe_ratio(abstain, n)
    scored_accuracy = _safe_ratio(correct, scored)
    all_sample_accuracy = _safe_ratio(correct, n)
    bin_metrics = _compute_binary_metrics(tp, fp, tn, fn, allow_null=True)
    per_cat = {
        cat: {
            "tp": tp_c,
            "total": tot_c,
            "recall": _safe_ratio(tp_c, tot_c),
        }
        for cat, (tp_c, tot_c) in sorted(cat_counts.items())
    }
    boot = compute_project_bootstrap_ci(
        scored_rows_for_boot,
        n_resamples=bootstrap_resamples,
        confidence_level=confidence_level,
        seed=bootstrap_seed,
    )
    usage = _compute_usage_summary(joined_results)

    main_table: dict[str, Any] = {
        "n": n,
        "state_counts": state_counts,
        "state_sum_ok": state_sum_ok,
        "scored": scored,
        "confusion_matrix": cm,
        "confusion_sum_ok": confusion_sum_ok,
        "coverage_rate": coverage_rate,
        "abstain_rate": abstain_rate,
        "scored_accuracy": scored_accuracy,
        "all_sample_accuracy": all_sample_accuracy,
        "precision": bin_metrics["precision"],
        "recall": bin_metrics["recall"],
        "f1": bin_metrics["f1"],
        "fp_rate": bin_metrics["fp_rate"],
        "trivial_baselines": compute_canonical_trivial_baselines(tp, fp, tn, fn),
        "per_category_recall": per_cat,
        "bootstrap_ci": boot,
        "usage": usage,
        "all_pair_keys_digest": canonical_digest(sorted(all_pks), namespace="bench_main_all_pairs"),
        "scored_pair_keys_digest": canonical_digest(sorted(scored_pks), namespace="bench_main_scored_pairs"),
        "display": {
            "coverage_rate": format_metric_rate(coverage_rate, percent=True),
            "abstain_rate": format_metric_rate(abstain_rate, percent=True),
            "scored_accuracy": format_metric_rate(scored_accuracy, percent=True),
            "all_sample_accuracy": format_metric_rate(all_sample_accuracy, percent=True),
            "precision": format_metric_rate(bin_metrics["precision"]),
            "recall": format_metric_rate(bin_metrics["recall"]),
            "f1": format_metric_rate(bin_metrics["f1"]),
            "fp_rate": format_metric_rate(bin_metrics["fp_rate"]),
        },
    }

    supplements: dict[str, Any] = {
        "model_verdicts": _compute_model_verdict_table(joined_rows),
        "expected_rules_recall": _compute_expected_rules_recall(joined_rows),
        "certifications": {
            "total_certified_count": total_certified,
            "cases_with_certification": cases_with_cert,
            "scored_cases_with_certification": scored_cases_with_cert,
            "lsg301_cases": lsg301_cases,
        },
        "fallbacks": {
            "not_main_table": True,
            "count": len(fallback_cases),
            "by_execution_layer": _tally_strings(fallback_layers),
            "stage_reason_counts": _tally_strings(fallback_reasons),
            "cases": fallback_cases,
        },
        "incomplete_and_errors": {
            "incomplete_count": state_counts["incomplete"],
            "error_count": state_counts["error"],
            "abstain_count": state_counts["abstain"],
            "incomplete_with_findings_count": incomplete_with_findings,
            "incomplete_reason_counts": _tally_strings(incomplete_reasons),
            "error_category_counts": _tally_strings(error_categories),
            "abstain_reason_counts": _tally_strings(abstain_reasons),
            "execution_layers": _tally_strings(exec_layers),
            "execution_sources": _tally_strings(exec_sources),
        },
    }
    return main_table, supplements


_D1_BASIS_DIGEST_MARKERS: tuple[str, ...] = (
    "canonical_source_digest",
    "execution_files_digest",
    "gold_digest",
    "informal_spec_digest",
)


def _normalize_rule_list(value: Any) -> list[str]:
    if not isinstance(value, Sequence) or isinstance(value, (str, bytes)):
        return []
    return sorted({str(x).strip() for x in value if str(x).strip()})


def _extract_expected_resume_key(rec: Mapping[str, Any], mode: str) -> str:
    rk = str(rec.get("resume_key") or "").strip()
    if rk:
        return rk
    rks = rec.get("resume_keys")
    if isinstance(rks, Mapping):
        return str(rks.get(mode) or "").strip()
    return ""


def _validate_and_join_canonical_run(
    run: CanonicalBenchRun,
    *,
    ordered_case_records: Sequence[Mapping[str, Any]] | None,
    expected_experiment_key: str | None = None,
    expected_mode: str | None = None,
    expected_cases_digest: str | None = None,
    expected_flag_threshold: str | None = None,
    include_pending: bool = False,
    require_artifact_provenance: bool = False,
) -> dict[str, Any]:
    """Validate D2's `CanonicalBenchRun` and left-join against D1's frozen manifest by `pair_key`."""
    from lean_faith.bench_checkpoint import VALID_TERMINAL_STATUSES

    rejection_reasons: list[str] = []

    def _reject(code: str) -> None:
        if code not in rejection_reasons:
            rejection_reasons.append(code)

    proto = str(run.protocol_version or "").strip()
    if not proto or proto.split(".", 1)[0] != "2":
        _reject("unsupported_protocol_version")

    if not run.summary_allowed:
        _reject("run_summary_not_allowed")
    if run.conflicts:
        _reject("run_has_conflicts")
    if run.rejected_reuse:
        _reject("run_has_rejected_reuse")
    if run.missing_cases:
        _reject("run_has_missing_cases")
    if run.pending_cases:
        _reject("run_has_pending_cases")

    if expected_experiment_key is not None and run.experiment_key != expected_experiment_key:
        _reject("experiment_key_mismatch")
    if expected_mode is not None and run.mode != expected_mode:
        _reject("mode_mismatch")
    if expected_flag_threshold is not None and str(run.flag_threshold).lower() != str(expected_flag_threshold).lower():
        _reject("flag_threshold_mismatch")
    if expected_cases_digest is not None:
        if not run.cases_digest:
            _reject("missing_cases_digest")
        elif run.cases_digest != expected_cases_digest:
            _reject("cases_digest_mismatch")

    if ordered_case_records is None:
        _reject("missing_frozen_manifest")
        return {
            "summary_allowed": False,
            "is_preview": bool(include_pending),
            "rejection_reasons": rejection_reasons,
            "joined_rows": [],
            "joined_results": [],
            "missing_cases": [dict(m) for m in run.missing_cases],
            "pending_cases": [dict(p) for p in run.pending_cases] if include_pending else [],
            "unmatched_results": [],
            "duplicate_pair_keys": [],
            "duplicate_case_ids": [],
            "identity_mismatches": [],
            "manifest_by_pair": {},
            "results_by_pair": {},
            "manifest_count": 0,
        }

    # Validate D1 frozen manifest records
    manifest_ordered: list[dict[str, Any]] = []
    manifest_by_pair: dict[str, dict[str, Any]] = {}
    manifest_case_ids: set[str] = set()
    dup_pair_keys: set[str] = set()
    dup_case_ids: set[str] = set()
    identity_mismatches: list[dict[str, Any]] = []

    for idx, raw_rec in enumerate(ordered_case_records):
        rec = dict(raw_rec)
        pk = str(rec.get("pair_key") or "").strip()
        cid = str(rec.get("case_id") or rec.get("id") or "").strip()
        if not pk:
            _reject("manifest_missing_pair_key")
            identity_mismatches.append({"index": idx, "case_id": cid, "reason": "manifest_missing_pair_key"})
            continue
        if not cid:
            _reject("manifest_missing_case_id")
            identity_mismatches.append({"index": idx, "pair_key": pk, "reason": "manifest_missing_case_id"})
            continue
        if pk in manifest_by_pair:
            dup_pair_keys.add(pk)
            _reject("duplicate_manifest_pair_key")
            continue
        if cid in manifest_case_ids:
            dup_case_ids.add(cid)
            _reject("duplicate_manifest_case_id")
            continue
        manifest_case_ids.add(cid)
        manifest_by_pair[pk] = rec
        manifest_ordered.append(rec)

    eff_require_prov = bool(require_artifact_provenance or run.experiment_dir)
    has_d1_basis_keys = any(
        any(k in rec for k in _D1_BASIS_DIGEST_MARKERS) for rec in manifest_ordered
    )
    if has_d1_basis_keys:
        from lean_faith.bench_manifest import SHARED_CASE_BASIS_KEYS, compute_cases_digest

        missing_basis = False
        for idx, rec in enumerate(manifest_ordered):
            missing_keys = [k for k in SHARED_CASE_BASIS_KEYS if k not in rec]
            if missing_keys:
                missing_basis = True
                identity_mismatches.append(
                    {
                        "index": idx,
                        "pair_key": str(rec.get("pair_key") or ""),
                        "case_id": str(rec.get("case_id") or rec.get("id") or ""),
                        "reason": f"manifest_missing_basis_field:{','.join(missing_keys)}",
                    }
                )
        if missing_basis:
            _reject("manifest_missing_basis_field")
        else:
            actual_cases_digest = compute_cases_digest(manifest_ordered)
            if expected_cases_digest is not None and actual_cases_digest != expected_cases_digest:
                _reject("manifest_cases_digest_mismatch")
            if run.cases_digest and actual_cases_digest != run.cases_digest:
                _reject("manifest_cases_digest_mismatch")
            if expected_cases_digest is None and not run.cases_digest and eff_require_prov:
                _reject("missing_cases_digest")
    elif eff_require_prov and expected_cases_digest is not None and manifest_ordered:
        _reject("manifest_missing_basis_field")

    # Validate D2 CanonicalCaseResult items
    results_by_pair: dict[str, CanonicalCaseResult] = {}
    result_case_ids: set[str] = set()
    unmatched_results: list[dict[str, Any]] = []

    for idx, res in enumerate(run.results):
        pk = str(res.pair_key or "").strip()
        cid = str(res.case_id or "").strip()
        if not pk:
            _reject("result_missing_pair_key")
            unmatched_results.append({"index": idx, "case_id": cid, "reason": "result_missing_pair_key"})
            continue
        if not cid:
            _reject("result_missing_case_id")
            identity_mismatches.append({"index": idx, "pair_key": pk, "reason": "result_missing_case_id"})
            continue
        if pk in results_by_pair:
            dup_pair_keys.add(pk)
            _reject("duplicate_result_pair_key")
            continue
        if cid in result_case_ids:
            dup_case_ids.add(cid)
            _reject("duplicate_result_case_id")
            continue
        result_case_ids.add(cid)

        if pk not in manifest_by_pair:
            _reject("unmatched_result_pair_key")
            unmatched_results.append({"pair_key": pk, "case_id": cid, "reason": "pair_not_in_frozen_manifest"})
            continue

        m_rec = manifest_by_pair[pk]
        row_reasons: list[str] = []
        if res.terminal_status not in VALID_TERMINAL_STATUSES:
            row_reasons.append("invalid_terminal_status")
            _reject("invalid_terminal_status")
        if res.requested_mode != run.mode:
            row_reasons.append("mode_mismatch")
            _reject("mode_mismatch")
        if res.experiment_key != run.experiment_key:
            row_reasons.append("experiment_key_mismatch")
            _reject("experiment_key_mismatch")
        exp_cid = str(m_rec.get("case_id") or m_rec.get("id") or "").strip()
        if exp_cid and cid != exp_cid:
            row_reasons.append("case_id_mismatch")
            _reject("case_id_mismatch")
        exp_rk = _extract_expected_resume_key(m_rec, run.mode)
        if exp_rk:
            if res.resume_key != exp_rk:
                row_reasons.append("resume_key_mismatch")
                _reject("resume_key_mismatch")
        elif res.resume_key and (
            eff_require_prov
            or has_d1_basis_keys
            or "resume_keys" in m_rec
            or "resume_key" in m_rec
        ):
            row_reasons.append("missing_manifest_resume_key")
            _reject("missing_manifest_resume_key")

        for field_name, res_val, code in (
            ("project_group", res.project_group, "project_group_mismatch"),
            ("target", res.target, "target_mismatch"),
            ("split", res.split, "split_mismatch"),
            ("gold_version", res.gold_version, "gold_version_mismatch"),
            ("error_category", res.gold_error_category, "gold_error_category_mismatch"),
        ):
            m_val = str(m_rec.get(field_name) or "").strip()
            r_val = str(res_val or "").strip()
            if m_val and r_val and m_val != r_val:
                row_reasons.append(code)
                _reject(code)

        if "expected_rules" in m_rec and (
            _normalize_rule_list(m_rec.get("expected_rules"))
            != _normalize_rule_list(res.expected_rules)
        ):
            row_reasons.append("expected_rules_mismatch")
            _reject("expected_rules_mismatch")

        if "input_verified" in m_rec and (
            not isinstance(res.input_verified, bool) or res.input_verified is not bool(m_rec["input_verified"])
        ):
            row_reasons.append("input_verified_mismatch")
            _reject("input_verified_mismatch")
        if "reusable" in m_rec and (
            not isinstance(res.reusable, bool) or res.reusable is not bool(m_rec["reusable"])
        ):
            row_reasons.append("reusable_mismatch")
            _reject("reusable_mismatch")
        if res.execution_source == "cache" and (res.input_verified is not True or res.reusable is not True):
            row_reasons.append("cache_reuse_unverified")
            _reject("cache_reuse_unverified")
        has_ref = bool(str(res.artifact_ref or "").strip())
        has_sha = bool(str(res.artifact_sha256 or "").strip())
        if eff_require_prov and (not has_ref or not has_sha):
            row_reasons.append("missing_artifact_provenance")
            _reject("missing_artifact_provenance")
        elif has_ref != has_sha:
            row_reasons.append("incomplete_artifact_provenance")
            _reject("incomplete_artifact_provenance")

        # Validate gold label and confusion consistency
        m_gold = str(m_rec.get("gold_label") or m_rec.get("label") or "").strip()
        r_gold = str(res.gold_label or "").strip()
        if m_gold and r_gold and m_gold != r_gold:
            row_reasons.append("gold_label_mismatch")
            _reject("gold_label_mismatch")
        eff_gold = m_gold or r_gold

        if res.terminal_status != "scored":
            if res.flagged is not None and not isinstance(res.flagged, bool):
                row_reasons.append("invalid_flagged_type")
                _reject("invalid_flagged_type")
            if res.outcome is not None:
                row_reasons.append("non_scored_has_outcome")
                _reject("non_scored_has_outcome")
        else:
            if eff_gold not in VALID_GOLD_LABELS:
                row_reasons.append("invalid_gold_label")
                _reject("invalid_gold_label")
            elif res.flagged is None:
                row_reasons.append("scored_missing_flagged")
                _reject("scored_missing_flagged")
            elif not isinstance(res.flagged, bool):
                row_reasons.append("invalid_flagged_type")
                _reject("invalid_flagged_type")
            elif res.outcome is None:
                row_reasons.append("scored_missing_outcome")
                _reject("scored_missing_outcome")
            else:
                expected_out = _derive_confusion_outcome(eff_gold, bool(res.flagged))
                if res.outcome != expected_out:
                    row_reasons.append("outcome_mismatch")
                    _reject("outcome_mismatch")

        if row_reasons:
            identity_mismatches.append({"pair_key": pk, "case_id": cid, "reasons": row_reasons})
            continue
        results_by_pair[pk] = res

    # Left join frozen manifest -> committed D2 results
    joined_rows: list[dict[str, Any]] = []
    joined_results: list[CanonicalCaseResult] = []
    missing_cases: list[dict[str, Any]] = [dict(m) for m in run.missing_cases]
    seen_missing_pks = {str(m.get("pair_key") or "") for m in missing_cases}
    pending_cases: list[dict[str, Any]] = []

    for m_rec in manifest_ordered:
        pk = str(m_rec["pair_key"])
        cid = str(m_rec.get("case_id") or m_rec.get("id") or "")
        res = results_by_pair.get(pk)
        if res is None:
            entry = {
                "case_id": cid,
                "pair_key": pk,
                "project_group": str(m_rec.get("project_group") or ""),
                "split": str(m_rec.get("split") or "all"),
                "target": str(m_rec.get("target") or m_rec.get("decl_root") or m_rec.get("decl") or ""),
                "terminal_status": "pending",
            }
            if pk not in seen_missing_pks:
                missing_cases.append(entry)
                seen_missing_pks.add(pk)
            if include_pending:
                pending_cases.append(dict(entry))
            _reject("missing_manifest_cases")
            continue

        if "expected_rules" in m_rec:
            exp_rules = sorted({str(x).strip() for x in (m_rec.get("expected_rules") or []) if str(x).strip()})
        else:
            exp_rules = sorted({str(x).strip() for x in (res.expected_rules or []) if str(x).strip()})
        eff_gold = str(m_rec.get("gold_label") or m_rec.get("label") or res.gold_label or "").strip()
        eff_cat = str(
            m_rec.get("error_category")
            or res.gold_error_category
            or ("misaligned" if eff_gold == "misformalized" else "aligned")
        ).strip()
        eff_group = str(m_rec.get("project_group") or res.project_group or "").strip()
        eff_target = str(m_rec.get("target") or res.target or "").strip()

        joined_results.append(res)
        joined_rows.append(
            {
                "case_id": cid,
                "pair_key": pk,
                "project_group": eff_group,
                "split": str(m_rec.get("split") or res.split or "all"),
                "target": eff_target,
                "gold_label": eff_gold,
                "gold_error_category": eff_cat,
                "expected_rules": exp_rules,
                "terminal_status": res.terminal_status,
                "actual_execution_layer": res.actual_execution_layer,
                "execution_source": res.execution_source,
                "flagged": res.flagged,
                "outcome": res.outcome,
                "rules_triggered": list(res.rules_triggered),
                "max_severity": res.max_severity,
                "llm_verdict": res.llm_verdict,
                "certified_count": int(res.certified_count or 0),
                "error_category": res.error_category,
                "reason_codes": list(res.reason_codes),
                "stage_reasons": list(res.stage_reasons),
            }
        )

    if include_pending and run.pending_cases:
        existing_pending = {str(p.get("pair_key") or "") for p in pending_cases}
        for p in run.pending_cases:
            pk = str(p.get("pair_key") or "")
            if pk and pk not in existing_pending:
                pending_cases.append(dict(p))
                existing_pending.add(pk)

    summary_allowed = len(rejection_reasons) == 0
    return {
        "summary_allowed": summary_allowed,
        "is_preview": bool(include_pending and not summary_allowed),
        "rejection_reasons": rejection_reasons,
        "joined_rows": joined_rows,
        "joined_results": joined_results,
        "missing_cases": missing_cases,
        "pending_cases": pending_cases if include_pending else [],
        "unmatched_results": unmatched_results,
        "duplicate_pair_keys": sorted(dup_pair_keys),
        "duplicate_case_ids": sorted(dup_case_ids),
        "identity_mismatches": identity_mismatches,
        "manifest_by_pair": manifest_by_pair,
        "results_by_pair": results_by_pair,
        "manifest_count": len(manifest_ordered),
    }


def _summarize_attempt_history(attempt_history: Mapping[str, Sequence[Mapping[str, Any]]]) -> dict[str, Any]:
    total_attempts = 0
    retried_cases = 0
    counts_by_pair: dict[str, int] = {}
    for pk, entries in sorted(attempt_history.items()):
        c = len(entries)
        counts_by_pair[pk] = c
        total_attempts += c
        if c > 1:
            retried_cases += 1
    return {
        "total_committed_attempts": total_attempts,
        "retried_case_count": retried_cases,
        "attempt_counts_by_pair": counts_by_pair,
    }


@dataclass
class CanonicalBenchSummary:
    """D3 canonical summary strictly separated from legacy compatibility projections."""

    protocol_version: str
    dataset: str
    dataset_kind: str
    mode: str
    experiment_key: str
    cases_digest: str | None
    flag_threshold: str
    retention: str
    replay_allowed: bool
    summary_allowed: bool
    is_preview: bool
    rejection_reasons: list[str]
    main_table: dict[str, Any] | None
    supplementary_tables: dict[str, Any] | None
    preview: dict[str, Any] | None
    legacy_compatibility: dict[str, Any] | None
    diagnostics: dict[str, Any]
    joined_rows: list[dict[str, Any]] = field(default_factory=list, repr=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "protocol_version": self.protocol_version,
            "tool_version": __version__,
            "dataset": self.dataset,
            "dataset_kind": self.dataset_kind,
            "mode": self.mode,
            "experiment_key": self.experiment_key,
            "cases_digest": self.cases_digest,
            "flag_threshold": self.flag_threshold,
            "retention": self.retention,
            "replay_allowed": self.replay_allowed,
            "summary_allowed": self.summary_allowed,
            "is_preview": self.is_preview,
            "rejection_reasons": list(self.rejection_reasons),
            "main_table": self.main_table,
            "supplementary_tables": self.supplementary_tables,
            "preview": self.preview,
            "legacy_compatibility": self.legacy_compatibility,
            "diagnostics": self.diagnostics,
        }


def summarize_canonical_run(
    run: CanonicalBenchRun,
    *,
    ordered_case_records: Sequence[Mapping[str, Any]] | None,
    expected_experiment_key: str | None = None,
    expected_mode: str | None = None,
    expected_cases_digest: str | None = None,
    expected_flag_threshold: str | None = None,
    include_pending: bool = False,
    require_artifact_provenance: bool = False,
    bootstrap_resamples: int = 2000,
    confidence_level: float = 0.95,
    bootstrap_seed: int = 42,
    legacy_metrics: Mapping[str, Any] | None = None,
    strict: bool = False,
) -> CanonicalBenchSummary:
    """Produce a D3 canonical benchmark summary from a D2 `CanonicalBenchRun`.

    Strictly consumes D2's unique committed results without re-selecting logs.
    Any conflict, rejected reuse, missing case, duplicate ID, bad identity, or
    `summary_allowed=False` blocks the formal `main_table` (`main_table=None`).
    """
    validation = _validate_and_join_canonical_run(
        run,
        ordered_case_records=ordered_case_records,
        expected_experiment_key=expected_experiment_key,
        expected_mode=expected_mode,
        expected_cases_digest=expected_cases_digest,
        expected_flag_threshold=expected_flag_threshold,
        include_pending=include_pending,
        require_artifact_provenance=require_artifact_provenance,
    )

    summary_allowed: bool = validation["summary_allowed"]
    rejection_reasons: list[str] = validation["rejection_reasons"]

    if strict and not summary_allowed:
        raise FormalSummaryRejectedError(rejection_reasons)

    main_table: dict[str, Any] | None = None
    supplements: dict[str, Any] | None = None
    preview: dict[str, Any] | None = None
    invariants = {
        "n_equals_sum_of_five_states": False,
        "scored_equals_sum_of_confusion": False,
        "all_ok": False,
    }

    if summary_allowed:
        main_table, supplements = _build_main_table_and_supplements(
            validation["joined_rows"],
            validation["joined_results"],
            bootstrap_resamples=bootstrap_resamples,
            confidence_level=confidence_level,
            bootstrap_seed=bootstrap_seed,
        )
        invariants = {
            "n_equals_sum_of_five_states": bool(main_table["state_sum_ok"]),
            "scored_equals_sum_of_confusion": bool(main_table["confusion_sum_ok"]),
            "all_ok": bool(main_table["state_sum_ok"] and main_table["confusion_sum_ok"]),
        }
        if not invariants["all_ok"]:
            summary_allowed = False
            if "invariant_check_failed" not in rejection_reasons:
                rejection_reasons.append("invariant_check_failed")
            main_table = None
            supplements = None
            if strict:
                raise FormalSummaryRejectedError(rejection_reasons)
    elif include_pending:
        state_preview = {s: 0 for s in TERMINAL_STATES}
        for res in validation["joined_results"]:
            if res.terminal_status in state_preview:
                state_preview[res.terminal_status] += 1
        state_preview["pending"] = len(validation["pending_cases"])
        preview = {
            "is_preview": True,
            "not_final_report": True,
            "manifest_total": validation["manifest_count"],
            "completed_joined": len(validation["joined_results"]),
            "pending_count": len(validation["pending_cases"]),
            "state_counts_with_pending": state_preview,
            "pending_cases": validation["pending_cases"],
        }

    legacy_compat: dict[str, Any] | None = None
    if legacy_metrics is not None:
        legacy_compat = {
            "projection_only": True,
            "not_main_table": True,
            "note": "Legacy compatibility metrics (may include fallback outcomes or incomplete errors); excluded from D3 main_table.",
            "metrics": dict(legacy_metrics),
        }

    diagnostics: dict[str, Any] = {
        "summary_allowed": summary_allowed,
        "is_preview": bool(include_pending and not summary_allowed),
        "rejection_reasons": list(rejection_reasons),
        "conflicts": [dict(c) for c in run.conflicts],
        "anomalies": [dict(a) for a in run.anomalies],
        "rejected_reuse": [dict(r) for r in run.rejected_reuse],
        "missing_cases": validation["missing_cases"],
        "pending_cases": validation["pending_cases"] if include_pending else [],
        "unmatched_results": validation["unmatched_results"],
        "duplicate_pair_keys": validation["duplicate_pair_keys"],
        "duplicate_case_ids": validation["duplicate_case_ids"],
        "identity_mismatches": validation["identity_mismatches"],
        "invariants": invariants,
        "attempt_summary": _summarize_attempt_history(run.attempt_history),
        "experiment_dir": run.experiment_dir,
    }

    return CanonicalBenchSummary(
        protocol_version=str(run.protocol_version),
        dataset=str(run.dataset),
        dataset_kind=str(run.dataset_kind),
        mode=str(run.mode),
        experiment_key=str(run.experiment_key),
        cases_digest=run.cases_digest,
        flag_threshold=str(run.flag_threshold),
        retention=str(run.retention),
        replay_allowed=bool(run.replay_allowed),
        summary_allowed=summary_allowed,
        is_preview=bool(include_pending and not summary_allowed),
        rejection_reasons=rejection_reasons,
        main_table=main_table,
        supplementary_tables=supplements,
        preview=preview,
        legacy_compatibility=legacy_compat,
        diagnostics=diagnostics,
        joined_rows=(validation["joined_rows"] if summary_allowed else []),
    )


def summarize_canonical_run_from_checkpoint(
    experiment_dir: Path,
    *,
    ordered_case_records: Sequence[Mapping[str, Any]],
    expected_experiment_key: str,
    expected_mode: Literal["static", "kernel", "llm"],
    dataset: str = "",
    dataset_kind: str = "",
    flag_threshold: str = "warn",
    expected_cases_digest: str | None = None,
    include_pending: bool = False,
    bootstrap_resamples: int = 2000,
    confidence_level: float = 0.95,
    bootstrap_seed: int = 42,
    strict: bool = False,
) -> tuple[CanonicalBenchRun, CanonicalBenchSummary]:
    """Load D2's committed run via `load_canonical_run_for_d3` and produce a D3 summary."""
    from lean_faith.bench_checkpoint import load_canonical_run_for_d3

    run = load_canonical_run_for_d3(
        experiment_dir,
        ordered_case_records=ordered_case_records,
        expected_experiment_key=expected_experiment_key,
        expected_mode=expected_mode,
        dataset=dataset,
        dataset_kind=dataset_kind,
        flag_threshold=flag_threshold,
        include_pending=include_pending,
    )
    summary = summarize_canonical_run(
        run,
        ordered_case_records=ordered_case_records,
        expected_experiment_key=expected_experiment_key,
        expected_mode=expected_mode,
        expected_cases_digest=expected_cases_digest,
        expected_flag_threshold=flag_threshold,
        include_pending=include_pending,
        require_artifact_provenance=True,
        bootstrap_resamples=bootstrap_resamples,
        confidence_level=confidence_level,
        bootstrap_seed=bootstrap_seed,
        strict=strict,
    )
    return run, summary


@dataclass
class PairedComparison:
    """Generic D3 cross-mode paired comparison aligned strictly on D1 `pair_key`."""

    left_mode: str
    right_mode: str
    left_experiment_key: str
    right_experiment_key: str
    flag_threshold: str | None
    comparable: bool
    full_set_comparable: bool
    incomparable_reasons: list[str]
    notes: list[str]
    overlap: dict[str, Any]
    full_coverage: dict[str, Any] | None
    common_coverage: dict[str, Any] | None
    common_scored_comparison: dict[str, Any] | None
    paired_bootstrap: dict[str, Any] | None
    exclusion_reasons: list[dict[str, Any]]

    def to_dict(self) -> dict[str, Any]:
        return {
            "protocol_version": BENCH_SCORING_PROTOCOL_VERSION,
            "left_mode": self.left_mode,
            "right_mode": self.right_mode,
            "left_experiment_key": self.left_experiment_key,
            "right_experiment_key": self.right_experiment_key,
            "flag_threshold": self.flag_threshold,
            "comparable": self.comparable,
            "full_set_comparable": self.full_set_comparable,
            "incomparable_reasons": list(self.incomparable_reasons),
            "notes": list(self.notes),
            "overlap": self.overlap,
            "full_coverage": self.full_coverage,
            "common_coverage": self.common_coverage,
            "common_scored_comparison": self.common_scored_comparison,
            "paired_bootstrap": self.paired_bootstrap,
            "exclusion_reasons": list(self.exclusion_reasons),
        }


def compare_canonical_runs(
    left_run: CanonicalBenchRun | None,
    right_run: CanonicalBenchRun | None,
    *,
    left_cases: Sequence[Mapping[str, Any]] | None = None,
    right_cases: Sequence[Mapping[str, Any]] | None = None,
    ordered_case_records: Sequence[Mapping[str, Any]] | None = None,
    left_experiment_key: str | None = None,
    right_experiment_key: str | None = None,
    left_cases_digest: str | None = None,
    right_cases_digest: str | None = None,
    left_flag_threshold: str | None = None,
    right_flag_threshold: str | None = None,
    require_artifact_provenance: bool = False,
    n_resamples: int = 2000,
    confidence_level: float = 0.95,
    seed: int = 42,
    min_projects: int = 2,
) -> PairedComparison:
    """Compare two D2 `CanonicalBenchRun`s strictly by D1 `pair_key`.

    Reports:
    - Exact intersection, left-only, right-only items, and exclusion reasons.
    - Full-set coverage difference ONLY when both runs share the same frozen pair set.
    - Same-denominator paired metrics & McNemar 2x2 counts on the common `scored` set.
    - Deterministic project-cluster paired bootstrap CI (descriptive-only when `< 2` projects).
    - Explicit `comparable=False` with reasons when data is missing, rejected, mismatched,
      or has no common scored cases. Never computes same-sample deltas across unequal denominators.
    """
    eff_left_cases = left_cases if left_cases is not None else ordered_case_records
    eff_right_cases = right_cases if right_cases is not None else ordered_case_records

    incomparable_reasons: list[str] = []
    notes: list[str] = []

    if left_run is None:
        incomparable_reasons.append("missing_left_run")
    if right_run is None:
        incomparable_reasons.append("missing_right_run")
    if left_run is None or right_run is None:
        return PairedComparison(
            left_mode=(left_run.mode if left_run else "missing"),
            right_mode=(right_run.mode if right_run else "missing"),
            left_experiment_key=(left_run.experiment_key if left_run else ""),
            right_experiment_key=(right_run.experiment_key if right_run else ""),
            flag_threshold=None,
            comparable=False,
            full_set_comparable=False,
            incomparable_reasons=incomparable_reasons,
            notes=["both runs are required for cross-mode comparison"],
            overlap={
                "full_overlap": False,
                "common_count": 0,
                "left_only_count": 0,
                "right_only_count": 0,
                "common_pair_keys": [],
                "left_only_pair_keys": [],
                "right_only_pair_keys": [],
                "common_pair_keys_digest": canonical_digest([], namespace="bench_compare_common"),
            },
            full_coverage=None,
            common_coverage=None,
            common_scored_comparison=None,
            paired_bootstrap=None,
            exclusion_reasons=[],
        )

    left_val = _validate_and_join_canonical_run(
        left_run,
        ordered_case_records=eff_left_cases,
        expected_experiment_key=left_experiment_key,
        expected_cases_digest=left_cases_digest,
        expected_flag_threshold=left_flag_threshold,
        require_artifact_provenance=require_artifact_provenance,
    )
    right_val = _validate_and_join_canonical_run(
        right_run,
        ordered_case_records=eff_right_cases,
        expected_experiment_key=right_experiment_key,
        expected_cases_digest=right_cases_digest,
        expected_flag_threshold=right_flag_threshold,
        require_artifact_provenance=require_artifact_provenance,
    )

    if not left_val["summary_allowed"]:
        incomparable_reasons.append(f"left_summary_rejected:{','.join(left_val['rejection_reasons'])}")
    if not right_val["summary_allowed"]:
        incomparable_reasons.append(f"right_summary_rejected:{','.join(right_val['rejection_reasons'])}")

    left_thr = str(left_run.flag_threshold or "").strip().lower()
    right_thr = str(right_run.flag_threshold or "").strip().lower()
    eff_thr: str | None = left_thr if left_thr == right_thr else None
    if left_thr != right_thr:
        incomparable_reasons.append(f"flag_threshold_mismatch:{left_thr}_vs_{right_thr}")

    left_dk = str(left_run.dataset_kind or "").strip()
    right_dk = str(right_run.dataset_kind or "").strip()
    if bool(left_dk) != bool(right_dk):
        incomparable_reasons.append(
            f"missing_dataset_kind:{left_dk or 'missing'}_vs_{right_dk or 'missing'}"
        )
    elif left_dk and right_dk and left_dk != right_dk:
        incomparable_reasons.append(f"dataset_kind_mismatch:{left_dk}_vs_{right_dk}")

    left_rows_by_pk = {str(r["pair_key"]): r for r in left_val["joined_rows"]}
    right_rows_by_pk = {str(r["pair_key"]): r for r in right_val["joined_rows"]}
    left_pks = set(left_rows_by_pk.keys())
    right_pks = set(right_rows_by_pk.keys())
    common_pks = sorted(left_pks & right_pks)
    left_only_pks = sorted(left_pks - right_pks)
    right_only_pks = sorted(right_pks - left_pks)
    full_overlap = not left_only_pks and not right_only_pks
    if full_overlap:
        left_cd = str(left_run.cases_digest or "").strip()
        right_cd = str(right_run.cases_digest or "").strip()
        if bool(left_cd) != bool(right_cd):
            incomparable_reasons.append(
                f"missing_cases_digest:{left_cd or 'missing'}_vs_{right_cd or 'missing'}"
            )
        elif left_cd and right_cd and left_cd != right_cd:
            incomparable_reasons.append(f"cases_digest_mismatch:{left_cd}_vs_{right_cd}")

    overlap: dict[str, Any] = {
        "full_overlap": full_overlap,
        "left_count": len(left_pks),
        "right_count": len(right_pks),
        "common_count": len(common_pks),
        "left_only_count": len(left_only_pks),
        "right_only_count": len(right_only_pks),
        "common_pair_keys": common_pks,
        "left_only_pair_keys": left_only_pks,
        "right_only_pair_keys": right_only_pks,
        "left_only_case_ids": [str(left_rows_by_pk[pk]["case_id"]) for pk in left_only_pks],
        "right_only_case_ids": [str(right_rows_by_pk[pk]["case_id"]) for pk in right_only_pks],
        "common_pair_keys_digest": canonical_digest(common_pks, namespace="bench_compare_common"),
    }

    exclusion_reasons: list[dict[str, Any]] = []
    for pk in left_only_pks:
        r = left_rows_by_pk[pk]
        exclusion_reasons.append(
            {"pair_key": pk, "case_id": str(r["case_id"]), "side": "left_only", "reason": "missing_in_right_run"}
        )
    for pk in right_only_pks:
        r = right_rows_by_pk[pk]
        exclusion_reasons.append(
            {"pair_key": pk, "case_id": str(r["case_id"]), "side": "right_only", "reason": "missing_in_left_run"}
        )

    if incomparable_reasons:
        return PairedComparison(
            left_mode=left_run.mode,
            right_mode=right_run.mode,
            left_experiment_key=left_run.experiment_key,
            right_experiment_key=right_run.experiment_key,
            flag_threshold=eff_thr,
            comparable=False,
            full_set_comparable=False,
            incomparable_reasons=incomparable_reasons,
            notes=["cannot compute paired metrics because one or both runs failed formal validation or configuration checks"],
            overlap=overlap,
            full_coverage=None,
            common_coverage=None,
            common_scored_comparison=None,
            paired_bootstrap=None,
            exclusion_reasons=exclusion_reasons,
        )

    # Verify cross-mode pair identity consistency on shared pair_keys
    for pk in common_pks:
        lr = left_rows_by_pk[pk]
        rr = right_rows_by_pk[pk]
        mismatches: list[str] = []
        if str(lr.get("case_id") or "") != str(rr.get("case_id") or ""):
            mismatches.append("case_id_mismatch")
        if lr["gold_label"] != rr["gold_label"]:
            mismatches.append("gold_label_mismatch")
        if lr["target"] != rr["target"]:
            mismatches.append("target_mismatch")
        if lr["project_group"] != rr["project_group"]:
            mismatches.append("project_group_mismatch")
        if _normalize_rule_list(lr.get("expected_rules")) != _normalize_rule_list(rr.get("expected_rules")):
            mismatches.append("expected_rules_mismatch")
        if str(lr.get("gold_error_category") or "") != str(rr.get("gold_error_category") or ""):
            mismatches.append("gold_error_category_mismatch")
        if mismatches:
            incomparable_reasons.append(f"pair_identity_mismatch:{pk}:{','.join(mismatches)}")
            exclusion_reasons.append(
                {
                    "pair_key": pk,
                    "case_id": str(lr["case_id"]),
                    "side": "both",
                    "reason": ",".join(mismatches),
                }
            )

    if incomparable_reasons:
        return PairedComparison(
            left_mode=left_run.mode,
            right_mode=right_run.mode,
            left_experiment_key=left_run.experiment_key,
            right_experiment_key=right_run.experiment_key,
            flag_threshold=eff_thr,
            comparable=False,
            full_set_comparable=False,
            incomparable_reasons=incomparable_reasons,
            notes=["shared pair_key records disagree on identity/gold/project fields"],
            overlap=overlap,
            full_coverage=None,
            common_coverage=None,
            common_scored_comparison=None,
            paired_bootstrap=None,
            exclusion_reasons=exclusion_reasons,
        )

    # Full-set coverage (never compute same-sample delta across unequal denominators)
    left_scored_all = sum(1 for r in left_rows_by_pk.values() if r["terminal_status"] == "scored")
    right_scored_all = sum(1 for r in right_rows_by_pk.values() if r["terminal_status"] == "scored")
    left_cov_all = _safe_ratio(left_scored_all, len(left_pks))
    right_cov_all = _safe_ratio(right_scored_all, len(right_pks))
    left_all_correct = sum(1 for r in left_rows_by_pk.values() if r.get("outcome") in ("TP", "TN"))
    right_all_correct = sum(1 for r in right_rows_by_pk.values() if r.get("outcome") in ("TP", "TN"))
    left_all_acc = _safe_ratio(left_all_correct, len(left_pks))
    right_all_acc = _safe_ratio(right_all_correct, len(right_pks))

    full_coverage: dict[str, Any] = {
        "left_n": len(left_pks),
        "right_n": len(right_pks),
        "left_scored": left_scored_all,
        "right_scored": right_scored_all,
        "left_coverage_rate": left_cov_all,
        "right_coverage_rate": right_cov_all,
        "left_all_sample_accuracy": left_all_acc,
        "right_all_sample_accuracy": right_all_acc,
        "coverage_delta": (
            _ratio_delta(right_scored_all, len(right_pks), left_scored_all, len(left_pks))
            if full_overlap
            else None
        ),
        "all_sample_accuracy_delta": (
            _ratio_delta(right_all_correct, len(right_pks), left_all_correct, len(left_pks))
            if full_overlap
            else None
        ),
        "same_denominator": full_overlap,
    }

    if not full_overlap:
        notes.append(
            "partial pair overlap: full-set deltas are suppressed (null) to avoid unequal denominators; "
            "paired metrics are restricted to the common scored intersection"
        )

    # Common pair-set coverage and paired scored intersection
    left_common_scored = sum(1 for pk in common_pks if left_rows_by_pk[pk]["terminal_status"] == "scored")
    right_common_scored = sum(1 for pk in common_pks if right_rows_by_pk[pk]["terminal_status"] == "scored")
    left_c_cov = _safe_ratio(left_common_scored, len(common_pks))
    right_c_cov = _safe_ratio(right_common_scored, len(common_pks))
    common_coverage: dict[str, Any] = {
        "n": len(common_pks),
        "left_scored": left_common_scored,
        "right_scored": right_common_scored,
        "left_coverage_rate": left_c_cov,
        "right_coverage_rate": right_c_cov,
        "coverage_delta": _ratio_delta(
            right_common_scored,
            len(common_pks),
            left_common_scored,
            len(common_pks),
        ),
    }

    paired_rows: list[dict[str, Any]] = []
    lcm = {"tp": 0, "fp": 0, "tn": 0, "fn": 0}
    rcm = {"tp": 0, "fp": 0, "tn": 0, "fn": 0}
    both_correct = right_only_correct = left_only_correct = both_wrong = 0

    for pk in common_pks:
        lr = left_rows_by_pk[pk]
        rr = right_rows_by_pk[pk]
        ls = lr["terminal_status"]
        rs = rr["terminal_status"]
        if ls != "scored" or rs != "scored":
            reasons: list[str] = []
            if ls != "scored":
                reasons.append(f"left:{ls}")
            if rs != "scored":
                reasons.append(f"right:{rs}")
            exclusion_reasons.append(
                {
                    "pair_key": pk,
                    "case_id": str(lr["case_id"]),
                    "side": "common_non_scored",
                    "reason": ",".join(reasons),
                }
            )
            continue
        lo = str(lr["outcome"])
        ro = str(rr["outcome"])
        lcm[lo.lower()] += 1
        rcm[ro.lower()] += 1
        l_ok = lo in ("TP", "TN")
        r_ok = ro in ("TP", "TN")
        if l_ok and r_ok:
            both_correct += 1
        elif r_ok and not l_ok:
            right_only_correct += 1
        elif l_ok and not r_ok:
            left_only_correct += 1
        else:
            both_wrong += 1
        paired_rows.append(
            {
                "pair_key": pk,
                "case_id": str(lr["case_id"]),
                "project_group": str(lr["project_group"]),
                "left_outcome": lo,
                "right_outcome": ro,
            }
        )

    if not common_pks:
        incomparable_reasons.append("empty_pair_intersection")
    elif not paired_rows:
        incomparable_reasons.append("empty_common_scored_intersection")

    if not paired_rows:
        return PairedComparison(
            left_mode=left_run.mode,
            right_mode=right_run.mode,
            left_experiment_key=left_run.experiment_key,
            right_experiment_key=right_run.experiment_key,
            flag_threshold=eff_thr,
            comparable=False,
            full_set_comparable=False,
            incomparable_reasons=incomparable_reasons,
            notes=[*notes, "no common scored cases available for paired comparison"],
            overlap=overlap,
            full_coverage=full_coverage,
            common_coverage=common_coverage,
            common_scored_comparison=None,
            paired_bootstrap=None,
            exclusion_reasons=exclusion_reasons,
        )

    lm = _compute_binary_metrics(lcm["tp"], lcm["fp"], lcm["tn"], lcm["fn"], allow_null=True)
    rm = _compute_binary_metrics(rcm["tp"], rcm["fp"], rcm["tn"], rcm["fn"], allow_null=True)

    n_cs = len(paired_rows)
    common_scored_pks = [str(r["pair_key"]) for r in paired_rows]
    common_scored_comparison: dict[str, Any] = {
        "n_common_scored": n_cs,
        "sample_ids_digest": canonical_digest(sorted(common_scored_pks), namespace="bench_common_scored"),
        "left": {"confusion_matrix": lcm, **lm},
        "right": {"confusion_matrix": rcm, **rm},
        "deltas": {
            "accuracy": _ratio_delta(rcm["tp"] + rcm["tn"], n_cs, lcm["tp"] + lcm["tn"], n_cs),
            "precision": _ratio_delta(rcm["tp"], rcm["tp"] + rcm["fp"], lcm["tp"], lcm["tp"] + lcm["fp"]),
            "recall": _ratio_delta(rcm["tp"], rcm["tp"] + rcm["fn"], lcm["tp"], lcm["tp"] + lcm["fn"]),
            "f1": _ratio_delta(
                2 * rcm["tp"],
                2 * rcm["tp"] + rcm["fp"] + rcm["fn"],
                2 * lcm["tp"],
                2 * lcm["tp"] + lcm["fp"] + lcm["fn"],
            ),
            "fp_rate": _ratio_delta(rcm["fp"], rcm["fp"] + rcm["tn"], lcm["fp"], lcm["fp"] + lcm["tn"]),
        },
        "contingency": {
            "both_correct": both_correct,
            "right_only_correct": right_only_correct,
            "left_only_correct": left_only_correct,
            "both_wrong": both_wrong,
        },
    }

    paired_boot = compute_paired_project_bootstrap(
        paired_rows,
        n_resamples=n_resamples,
        confidence_level=confidence_level,
        seed=seed,
        min_projects=min_projects,
    )
    if paired_boot.get("descriptive_only"):
        notes.append(str(paired_boot.get("note") or "descriptive statistics only"))

    return PairedComparison(
        left_mode=left_run.mode,
        right_mode=right_run.mode,
        left_experiment_key=left_run.experiment_key,
        right_experiment_key=right_run.experiment_key,
        flag_threshold=eff_thr,
        comparable=True,
        full_set_comparable=full_overlap,
        incomparable_reasons=[],
        notes=notes,
        overlap=overlap,
        full_coverage=full_coverage,
        common_coverage=common_coverage,
        common_scored_comparison=common_scored_comparison,
        paired_bootstrap=paired_boot,
        exclusion_reasons=exclusion_reasons,
    )


_WIN_DRIVE_RE = re.compile(r"^[A-Za-z]:/")


def sanitize_source_label(
    raw_source: str | None,
    *,
    file_rel: str | None = None,
) -> str:
    """Convert Windows/POSIX absolute source paths into portable logical identifiers.

    Preserves normal relative dataset sources (e.g. `MechMath/LeanReviewBench/...`,
    `LARK-Lab/FormalRx-Test`, `seed/...`) while stripping host-specific temp roots.
    """
    src = str(raw_source or "").strip().replace("\\", "/")
    if not src:
        if file_rel:
            norm_file = str(file_rel).strip().replace("\\", "/")
            while norm_file.startswith("./"):
                norm_file = norm_file[2:]
            return f"seed/{norm_file}"
        return ""

    if src.lower().startswith("file:///"):
        src = src[7:]
        if _WIN_DRIVE_RE.match(src[1:] if src.startswith("/") else src):
            src = src.lstrip("/")

    is_abs = bool(_WIN_DRIVE_RE.match(src) or src.startswith("//") or src.startswith("/"))
    if not is_abs:
        return src

    for marker, prefix in (
        ("/datasets/", "datasets/"),
        ("/seed_cases/", "seed/"),
        ("/benchmarks/", "benchmarks/"),
    ):
        if marker in src:
            tail = src.split(marker, 1)[1].lstrip("/")
            if tail:
                return f"{prefix}{tail}"

    name = PurePosixPath(src).name.strip()
    if name and name not in (".", ".."):
        return f"local/{name}"
    return "local/unnamed"


def _extract_project_group(item: dict[str, Any]) -> str:
    """Derive a stable project-level group key to prevent cross-split leakage."""
    for key in ("project_group", "project", "dataset"):
        val = str(item.get(key) or "").strip()
        if val:
            return val
    src = sanitize_source_label(str(item.get("source") or ""))
    if src.startswith("datasets/"):
        tail = src.split("datasets/", 1)[1]
        return tail.split("/", 1)[0]
    if "/datasets/" in src:
        tail = src.split("/datasets/", 1)[1]
        return tail.split("/", 1)[0]
    if src:
        if src.startswith("LARK-Lab/FormalRx"):
            return f"formalrx:{item.get('id', 'unknown')}"
        return src
    if item.get("file"):
        file_posix = str(item["file"]).replace("\\", "/")
        return f"seed:{Path(file_posix).stem}"
    return str(item.get("id") or "unknown")


def partition_items_by_project(
    items: list[dict[str, Any]],
    dev_ratio: float = 0.3,
    seed: int = 42,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    """Partition items into disjoint `(dev_items, test_items, metadata)` by project group.

    When only one project group exists, it is deterministically assigned to `test`,
    leaving `dev` empty with an explicit explanation in `metadata["note"]`.
    """
    if not (0.0 <= dev_ratio <= 1.0):
        raise ValueError(f"dev_ratio must be in [0.0, 1.0] (got {dev_ratio}).")

    annotated: list[dict[str, Any]] = []
    for it in items:
        copy = dict(it)
        copy["project_group"] = _extract_project_group(it)
        annotated.append(copy)

    groups = sorted({it["project_group"] for it in annotated})
    rng = random.Random(seed)
    rng.shuffle(groups)

    single_group_fallback = False
    note: str | None = None
    if len(groups) == 0:
        dev_groups: set[str] = set()
        test_groups: set[str] = set()
    elif len(groups) == 1:
        # Fixed invariant: single project group always goes to test; dev stays empty.
        dev_groups = set()
        test_groups = set(groups)
        single_group_fallback = True
        note = "single project group assigned to test; dev is empty"
    else:
        n_dev = max(1, min(len(groups) - 1, round(len(groups) * dev_ratio)))
        dev_groups = set(groups[:n_dev])
        test_groups = set(groups[n_dev:])

    dev_items = [it for it in annotated if it["project_group"] in dev_groups]
    test_items = [it for it in annotated if it["project_group"] in test_groups]
    meta: dict[str, Any] = {
        "dev_groups": sorted(dev_groups),
        "test_groups": sorted(test_groups),
        "dev_count": len(dev_items),
        "test_count": len(test_items),
        "total_groups": len(groups),
        "single_group_fallback": single_group_fallback,
        "note": note,
    }
    return dev_items, test_items, meta


def split_items_by_project(
    items: list[dict[str, Any]],
    split: str = "all",
    dev_ratio: float = 0.3,
    seed: int = 42,
) -> list[dict[str, Any]]:
    """Partition benchmark items by project group so no project crosses dev/test splits."""
    norm_split = split.strip().lower()
    if norm_split not in ("all", "dev", "test"):
        raise ValueError(f"Unsupported split `{split}` (expected `all`, `dev`, or `test`).")

    if not items:
        return []
    if norm_split == "all":
        annotated: list[dict[str, Any]] = []
        for it in items:
            copy = dict(it)
            copy["project_group"] = _extract_project_group(it)
            annotated.append(copy)
        return annotated

    dev_items, test_items, _ = partition_items_by_project(
        items, dev_ratio=dev_ratio, seed=seed
    )
    return dev_items if norm_split == "dev" else test_items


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


def print_canonical_bench_summary(summary: CanonicalBenchSummary, console: Console) -> None:
    """Render D3's canonical main table and supplementary tables clearly separated from legacy stats."""
    if not summary.summary_allowed or summary.main_table is None:
        reasons = ", ".join(summary.rejection_reasons) or "unknown"
        status_label = "PREVIEW (not final report)" if summary.is_preview else "FORMAL SUMMARY REJECTED"
        tbl = Table(title=f"D3 Canonical Summary [{status_label}]: {summary.dataset} [{summary.mode}]")
        tbl.add_column("Field", style="bold")
        tbl.add_column("Value")
        tbl.add_row("summary_allowed", str(summary.summary_allowed))
        tbl.add_row("rejection_reasons", reasons)
        tbl.add_row("conflicts", str(len(summary.diagnostics.get("conflicts") or [])))
        tbl.add_row("rejected_reuse", str(len(summary.diagnostics.get("rejected_reuse") or [])))
        tbl.add_row("missing_cases", str(len(summary.diagnostics.get("missing_cases") or [])))
        if summary.preview:
            tbl.add_row("pending_count", str(summary.preview.get("pending_count", 0)))
        console.print(tbl)
        return

    mt = summary.main_table
    sc = mt["state_counts"]
    cm = mt["confusion_matrix"]
    disp = mt["display"]

    main_tbl = Table(
        title=f"D3 Main Table (Canonical): {summary.dataset} [{summary.mode} | threshold={summary.flag_threshold}]"
    )
    main_tbl.add_column("Metric", style="bold")
    main_tbl.add_column("Value")
    main_tbl.add_row("N (frozen manifest)", str(mt["n"]))
    main_tbl.add_row(
        "states (error/fallback/incomplete/abstain/scored)",
        f"{sc['error']} / {sc['fallback']} / {sc['incomplete']} / {sc['abstain']} / {sc['scored']}",
    )
    main_tbl.add_row("scored (TP/FP/TN/FN)", f"{mt['scored']} ({cm['tp']}/{cm['fp']}/{cm['tn']}/{cm['fn']})")
    main_tbl.add_row("coverage_rate", disp["coverage_rate"])
    main_tbl.add_row("abstain_rate", disp["abstain_rate"])
    main_tbl.add_row("scored_accuracy", disp["scored_accuracy"])
    main_tbl.add_row("all_sample_accuracy", disp["all_sample_accuracy"])
    main_tbl.add_row("precision / recall / f1 / fp_rate", f"{disp['precision']} / {disp['recall']} / {disp['f1']} / {disp['fp_rate']}")
    boot = mt["bootstrap_ci"]
    if boot.get("descriptive_only"):
        main_tbl.add_row("project_bootstrap_ci", f"N/A ({boot.get('note')})")
    else:
        main_tbl.add_row(
            f"project_bootstrap_ci ({int(boot['confidence_level'] * 100)}%)",
            f"acc={boot['accuracy_ci']} f1={boot['f1_ci']} (projects={boot['n_projects']}, seed={boot['seed']})",
        )
    console.print(main_tbl)

    supp = summary.supplementary_tables or {}
    exp_r = supp.get("expected_rules_recall") or {}
    cert = supp.get("certifications") or {}
    fb = supp.get("fallbacks") or {}
    mv = supp.get("model_verdicts") or {}

    supp_tbl = Table(title="D3 Supplementary Tables (Non-Main)")
    supp_tbl.add_column("Section", style="bold")
    supp_tbl.add_column("Summary")
    supp_tbl.add_row(
        "expected_rules_recall",
        f"{exp_r.get('matched_expected_rule_instances', 0)}/{exp_r.get('total_expected_rule_instances', 0)} "
        f"({format_metric_rate(exp_r.get('rule_instance_recall'), percent=True)})",
    )
    supp_tbl.add_row(
        "certifications",
        f"total={cert.get('total_certified_count', 0)}, cases={cert.get('cases_with_certification', 0)}, "
        f"LSG301={cert.get('lsg301_cases', 0)}",
    )
    supp_tbl.add_row("fallbacks (excluded from main)", str(fb.get("count", 0)))
    supp_tbl.add_row("model_verdicts", str(mv.get("verdict_counts") or {}))
    console.print(supp_tbl)


def print_paired_comparison(comparison: PairedComparison, console: Console) -> None:
    """Render D3 cross-mode paired comparison table."""
    tbl = Table(title=f"D3 Paired Comparison: {comparison.left_mode} vs {comparison.right_mode}")
    tbl.add_column("Field", style="bold")
    tbl.add_column("Value")
    tbl.add_row("comparable", str(comparison.comparable))
    tbl.add_row("full_set_comparable", str(comparison.full_set_comparable))
    if not comparison.comparable:
        tbl.add_row("incomparable_reasons", ", ".join(comparison.incomparable_reasons))
        console.print(tbl)
        return
    ov = comparison.overlap
    tbl.add_row(
        "overlap (common / left_only / right_only)",
        f"{ov['common_count']} / {ov['left_only_count']} / {ov['right_only_count']}",
    )
    cs = comparison.common_scored_comparison or {}
    tbl.add_row("common_scored_n", str(cs.get("n_common_scored", 0)))
    deltas = cs.get("deltas") or {}
    tbl.add_row(
        "deltas (right - left) acc / f1",
        f"{format_metric_rate(deltas.get('accuracy'))} / {format_metric_rate(deltas.get('f1'))}",
    )
    boot = comparison.paired_bootstrap or {}
    if boot.get("descriptive_only"):
        tbl.add_row("paired_bootstrap_ci", f"N/A ({boot.get('note')})")
    else:
        tbl.add_row(
            f"paired_bootstrap_ci ({int(boot['confidence_level'] * 100)}%)",
            f"d_acc={boot.get('accuracy_delta_ci')} d_f1={boot.get('f1_delta_ci')} (projects={boot.get('n_projects')}, seed={boot.get('seed')})",
        )
    console.print(tbl)


def _print_bench_summary(
    metrics: BenchMetrics,
    details: list[dict[str, Any]],
    console: Console,
    *,
    canonical_summary: CanonicalBenchSummary | None = None,
) -> None:
    if canonical_summary is not None:
        print_canonical_bench_summary(canonical_summary, console)

    table = Table(
        title=(
            f"Legacy Compatibility Projection (NOT main table): "
            f"{metrics.dataset} [{metrics.ablation_mode} | split={metrics.project_split}]"
        )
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
        cat_table = Table(title="Legacy Per-Category Recall")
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
