"""Benchmark harness for `lean-faith`:
  1. `seed`: 26-case zero-Mathlib offline regression suite (16 misformalized + 10 aligned)
  2. `mixed`: Stratified mixed sampler combining:
     - `MechMath/LeanReviewBench` (project-level dependency context benchmark)
     - `LARK-Lab/FormalRx-Test` (SCI 28-category autoformalization error benchmark)
"""

from __future__ import annotations

import json
import random
import re
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

from rich.console import Console
from rich.table import Table

from lean_faith import __version__
from lean_faith.config import ProjectConfig
from lean_faith.ir import DeclIR, Finding, Severity, compact_lean_for_llm
from lean_faith.lean_runner import extract_files_batch
from lean_faith.llm_auditor import run_llm_audit
from lean_faith.pipeline import AuditConfig, _audit_extracted_file, audit_file
from lean_faith.static_rules import evaluate_static_rules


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
            # FormalRx rows are standalone problems; group by item id to keep them atomic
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


def run_seed_benchmark(
    seed_dir: Path,
    run_llm: bool = False,
    model: str = "gpt-5.4-mini",
    judge_model: str | None = None,
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    base_url: str | None = None,
    samples: int = 1,
    dealias: bool = True,
    flag_threshold: Severity = Severity.WARN,
    ablation: Literal["static", "kernel", "llm"] | None = None,
    split: str = "all",
    dev_ratio: float = 0.3,
    split_seed: int = 42,
    console: Console | None = None,
) -> tuple[BenchMetrics, list[dict[str, Any]]]:
    """Run `lean-faith` over the 26-case offline seed benchmark with ablation & split support."""
    console = console or Console()
    manifest_path = seed_dir / "manifest.json"
    all_cases = json.loads(manifest_path.read_text(encoding="utf-8"))
    cases = split_items_by_project(all_cases, split=split, dev_ratio=dev_ratio, seed=split_seed)

    eff_ablation: Literal["static", "kernel", "llm"]
    if ablation in ("static", "kernel", "llm"):
        eff_ablation = ablation
    else:
        eff_ablation = "llm" if run_llm else "kernel"
    eff_llm = eff_ablation == "llm"
    mode_label = eff_ablation
    exec_mode_label = (
        "lean_full"
        if eff_ablation == "llm"
        else ("lean_kernel" if eff_ablation == "kernel" else "lean_static")
    )

    import os
    from concurrent.futures import ThreadPoolExecutor

    lean_files = [(seed_dir / case["file"]).resolve() for case in cases]
    batch_ir = extract_files_batch(lean_files, timeout_s=180.0)
    project_cfg = ProjectConfig()

    def _audit_case(case: dict[str, Any]) -> tuple[dict[str, Any], list[Any], list[str]]:
        lean_file = (seed_dir / case["file"]).resolve()
        probe = batch_ir[lean_file]
        cfg = build_benchmark_audit_config(
            ablation=eff_ablation,
            decl_name=case["decl"],
            inline_spec=case.get("informal_spec"),
            model=model,
            judge_model=judge_model,
            escalate_model=escalate_model,
            provider=provider,
            judge_provider=judge_provider,
            base_url=base_url,
            samples=samples,
            dealias=dealias,
        )
        results, _, errs = _audit_extracted_file(lean_file, probe, cfg, project_cfg)
        return case, results, errs

    workers = 1 if eff_llm else min(max(1, len(cases)), max(2, min(6, os.cpu_count() or 4)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        audited_cases = list(pool.map(_audit_case, cases))

    tp = fp = tn = fn = errors = total_tokens = 0
    details: list[dict[str, Any]] = []

    for case, results, errs in audited_cases:
        matching = [r for r in results if r.decl_name == case["decl"] or r.decl_name.endswith("." + case["decl"])]
        if not matching:
            errors += 1
            details.append({"id": case["id"], "execution_mode": "lean_error", "error": errs or ["Declaration not found"]})
            continue

        res = matching[0]
        total_tokens += res.llm_verdict.prompt_tokens + res.llm_verdict.completion_tokens
        flagged = is_findings_flagged(res.findings, flag_threshold)
        gold_mis = case["label"] == "misformalized"

        if gold_mis and flagged:
            tp += 1
            outcome = "TP"
        elif gold_mis and not flagged:
            fn += 1
            outcome = "FN"
        elif not gold_mis and flagged:
            fp += 1
            outcome = "FP"
        else:
            tn += 1
            outcome = "TN"

        expected_rules = case.get("expected_rules") or []
        err_cat = (expected_rules[0] if expected_rules else "misaligned") if gold_mis else "aligned"
        details.append(
            {
                "id": case["id"],
                "decl": case["decl"],
                "project_group": case.get("project_group", ""),
                "gold": case["label"],
                "error_category": err_cat,
                "execution_mode": exec_mode_label,
                "flagged": flagged,
                "outcome": outcome,
                "rules_triggered": [f.rule_id for f in res.findings],
                "max_severity": res.max_severity.value if res.max_severity else "pass",
            }
        )

    metrics = BenchMetrics(
        dataset="seed_v0",
        total=len(cases),
        tp=tp,
        fp=fp,
        tn=tn,
        fn=fn,
        total_tokens=total_tokens,
        errors=errors,
        ablation_mode=mode_label,
        project_split=split,
        flag_threshold=flag_threshold.value,
        execution_modes=_tally_execution_modes(details),
        bootstrap_ci_95=compute_bootstrap_ci([str(d.get("outcome", "")) for d in details]),
        per_category_recall=compute_per_category_recall(details),
    )
    _print_bench_summary(metrics, details, console)
    return metrics, details


def _http_get_with_retry(url: str, timeout: float = 30.0, retries: int = 4, client: Any = None):
    import time

    import httpx

    last_exc: Exception | None = None
    for attempt in range(retries):
        try:
            if client is not None:
                return client.get(url, timeout=timeout)
            with httpx.Client(timeout=timeout, follow_redirects=True) as local_client:
                return local_client.get(url)
        except Exception as exc:
            last_exc = exc
            if attempt + 1 < retries:
                time.sleep(1.5 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


def _fetch_formalrx_sample(limit: int, seed: int = 42) -> list[dict[str, Any]]:
    """Fetch a stratified 50/50 aligned/misformalized sample across multiple FormalRx-Test slices."""
    try:
        import httpx  # noqa: F401
    except ImportError as exc:
        raise RuntimeError(
            "Install bench extra (`uv sync --extra bench`) to fetch remote datasets."
        ) from exc

    rows: list[dict[str, Any]] = []
    # Pull up to 3 offsets (300 rows) so large balanced samples (e.g. 30-50 items) are always well-populated
    for offset in (0, 100, 200):
        url = (
            "https://datasets-server.huggingface.co/rows"
            f"?dataset=LARK-Lab/FormalRx-Test&config=default&split=test&offset={offset}&length=100"
        )
        try:
            resp = _http_get_with_retry(url, timeout=30.0)
            resp.raise_for_status()
            batch = [item["row"] for item in resp.json().get("rows", [])]
            rows.extend(batch)
            if len(rows) >= max(100, limit * 4):
                break
        except Exception:
            if rows:
                break
            raise

    aligned: list[dict[str, Any]] = []
    misaligned: list[dict[str, Any]] = []
    for idx, r in enumerate(rows):
        informal = (
            r.get("informal_statement")
            or r.get("nl_statement")
            or r.get("problem")
            or r.get("informal")
            or ""
        )
        formal_stmt = (
            r.get("formal_statement")
            or r.get("lean_code")
            or r.get("lean_statement")
            or r.get("formal")
            or ""
        )
        header = str(r.get("header") or "").strip()
        formal = f"{header}\n\n{formal_stmt}".strip() if header else str(formal_stmt)

        diag = r.get("diagnosis") if isinstance(r.get("diagnosis"), dict) else {}
        diag_aligned = str(diag.get("aligned") or "").strip().lower()
        err_cat = str(
            diag.get("error_type") or r.get("error_type") or r.get("sci_category") or ""
        ).strip()

        if diag_aligned in ("aligned", "misaligned"):
            is_aligned = diag_aligned == "aligned"
        else:
            raw_label = r.get("is_aligned", r.get("aligned", r.get("label", None)))
            if isinstance(raw_label, bool):
                is_aligned = raw_label
            elif isinstance(raw_label, (int, float)):
                is_aligned = bool(raw_label)
            elif isinstance(raw_label, str):
                is_aligned = raw_label.lower() in ("true", "aligned", "correct", "1", "yes")
            else:
                is_aligned = err_cat.lower() in ("", "none", "aligned", "correct")

        if not informal or not formal_stmt:
            continue
        item = {
            "id": str(r.get("idx") or f"formalrx_{idx}"),
            "source": "LARK-Lab/FormalRx-Test",
            "label": "aligned" if is_aligned else "misformalized",
            "informal_spec": str(informal),
            "formal_code": formal,
            "sci_gold": err_cat or ("aligned" if is_aligned else "misaligned"),
        }
        (aligned if is_aligned else misaligned).append(item)

    rng = random.Random(seed)
    rng.shuffle(aligned)
    rng.shuffle(misaligned)
    half = limit // 2
    return aligned[:half] + misaligned[: limit - half]


def _camel_to_snake(name: str) -> str:
    import re

    s1 = re.sub(r"(.)([A-Z][a-z]+)", r"\1_\2", name)
    return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", s1).lower()


def _slice_informal_spec(informal_text: str, root_decl: str, max_chars: int = 8000) -> str:
    """Slice oversized LaTeX/blueprint manuscripts down to the target theorem/definition context."""
    import re

    text = informal_text.strip()
    if len(text) <= max_chars:
        return text

    short = root_decl.split(".")[-1] if root_decl else ""
    snake = _camel_to_snake(short) if short else ""
    kebab = snake.replace("_", "-") if snake else ""
    search_terms = [t for t in (root_decl, short, snake, kebab) if t]

    # 1. Exact LaTeX environment block matching `\lean{...}` or any normalized variant of root_decl
    if search_terms:
        env_pat = re.compile(
            r"\\begin\{(theorem|lemma|proposition|corollary|claim|definition)\}.*?\\end\{\1\}",
            re.DOTALL | re.IGNORECASE,
        )
        matched_blocks: list[str] = []
        for m in env_pat.finditer(text):
            blk = m.group(0)
            blk_low = blk.lower()
            if any(term.lower() in blk_low for term in search_terms):
                matched_blocks.append(blk)
        if matched_blocks:
            joined = "\n\n".join(matched_blocks)
            return joined[:max_chars]

    # 2. Keyword-centered window around normalized declaration tokens
    tokens = [t for t in re.split(r"[^A-Za-z0-9]+", snake or short) if len(t) >= 4]
    for tok in [*search_terms, *tokens]:
        if not tok:
            continue
        idx = text.lower().find(tok.lower())
        if idx != -1:
            start = max(0, idx - max_chars // 3)
            end = min(len(text), start + max_chars)
            return text[start:end]

    return text[:max_chars]


def _slice_formal_around_decl(formal_code: str, root_decl: str, max_chars: int = 12000) -> str:
    """Preserve the target declaration + local defs instead of blindly cutting off the file tail."""
    text = formal_code.strip()
    if len(text) <= max_chars:
        return text
    short = root_decl.split(".")[-1] if root_decl else ""
    if short:
        idx = text.rfind(short)
        if idx != -1:
            tail_start = max(0, idx - max_chars // 2)
            tail = text[tail_start : tail_start + max_chars]
            return f"-- [head trimmed; centered on `{root_decl}`]\n" + tail
    # Fallback: keep header + tail (where main theorem usually lives)
    head_len = max_chars // 3
    tail_len = max_chars - head_len
    return text[:head_len] + "\n-- [middle trimmed]\n" + text[-tail_len:]


def _fetch_leanreviewbench_local(repo_dir: Path, limit: int, seed: int = 42) -> list[dict[str, Any]]:
    """Load a balanced 50/50 aligned/misaligned sample from a local LeanReviewBench clone."""
    import csv

    datasets_dir = repo_dir / "datasets"
    if not datasets_dir.is_dir():
        return []

    candidates_aligned: list[tuple[Path, str, str]] = []
    candidates_misaligned: list[tuple[Path, str, str]] = []

    for idx_csv in sorted(datasets_dir.glob("*/index.csv")):
        ds_dir = idx_csv.parent
        with idx_csv.open(encoding="utf-8", errors="replace") as fh:
            for row in csv.DictReader(fh):
                case_id = (row.get("id") or "").strip()
                root_decl = (row.get("root") or "").strip()
                status = (row.get("status") or "").strip().lower()
                if not case_id or status not in ("aligned", "ready", "misaligned"):
                    continue
                proj_dir = ds_dir / "projects" / case_id
                if not proj_dir.is_dir():
                    continue
                if status in ("aligned", "ready"):
                    candidates_aligned.append((proj_dir, case_id, root_decl))
                else:
                    candidates_misaligned.append((proj_dir, case_id, root_decl))

    rng = random.Random(seed)
    rng.shuffle(candidates_aligned)
    rng.shuffle(candidates_misaligned)

    half = limit // 2
    selected = [(*c, "aligned") for c in candidates_aligned[: half + 8]] + [
        (*c, "misformalized") for c in candidates_misaligned[: (limit - half) + 8]
    ]

    aligned_items: list[dict[str, Any]] = []
    misaligned_items: list[dict[str, Any]] = []
    for proj_dir, case_id, root_decl, label in selected:
        if label == "aligned" and len(aligned_items) >= half:
            continue
        if label == "misformalized" and len(misaligned_items) >= (limit - half):
            continue
        inf_file = proj_dir / "informal.jsonl"
        if not inf_file.is_file():
            continue
        informal_chunks: list[str] = []
        for line in inf_file.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip():
                try:
                    obj = json.loads(line)
                    if obj.get("text"):
                        informal_chunks.append(str(obj["text"]))
                except json.JSONDecodeError:
                    continue
        informal_text = _slice_informal_spec("\n\n".join(informal_chunks).strip(), root_decl)
        if not informal_text:
            continue

        formal_dir = proj_dir / "formal"
        from lean_faith.dep_slicer import extract_project_dep_closure

        closure_code = (
            extract_project_dep_closure(formal_dir, proj_dir, root_decl, max_chars=14000, max_depth=10)
            if root_decl
            else None
        )
        if closure_code:
            formal_code = closure_code
        else:
            lean_files = sorted(formal_dir.rglob("*.lean")) if formal_dir.is_dir() else []
            root_terms = [t.strip() for t in root_decl.split(";") if t.strip()]
            short_terms = [t.split(".")[-1] for t in root_terms]
            all_target_terms = tuple(t for t in (*root_terms, *short_terms) if t)

            def _contains_target(p: Path, terms: tuple[str, ...] = all_target_terms) -> bool:
                txt = p.read_text(encoding="utf-8", errors="replace")
                return any(term in txt for term in terms)

            ordered = sorted(
                lean_files,
                key=lambda p: (not _contains_target(p), p.name != "Main.lean", len(str(p))),
            )
            formal_parts: list[str] = []
            total_chars = 0
            max_chars = 12000
            for lf in ordered[:6]:
                if total_chars >= max_chars:
                    break
                raw_body = lf.read_text(encoding="utf-8", errors="replace").strip()
                if not raw_body:
                    continue
                body = compact_lean_for_llm(raw_body, strip_docstrings=False)
                rel_name = lf.relative_to(proj_dir).as_posix()
                remaining = max_chars - total_chars
                if len(body) > remaining:
                    primary_term = root_terms[0] if root_terms else root_decl
                    body = _slice_formal_around_decl(body, primary_term, max_chars=remaining)
                formal_parts.append(f"-- {rel_name}\n{body}")
                total_chars += len(body)
            formal_code = "\n\n".join(formal_parts).strip()
            if root_decl:
                formal_code = f"-- TARGET DECLARATION UNDER REVIEW: {root_decl}\n\n{formal_code}"
        if not formal_code:
            continue

        rel_proj = proj_dir.relative_to(repo_dir).as_posix()
        entry = {
            "id": f"lrb_{case_id}",
            "source": f"MechMath/LeanReviewBench/{rel_proj}",
            "decl_root": root_decl,
            "label": label,
            "informal_spec": informal_text,
            "formal_code": formal_code,
            "sci_gold": "aligned" if label == "aligned" else "misaligned",
        }
        (aligned_items if label == "aligned" else misaligned_items).append(entry)

    return aligned_items + misaligned_items


def _fetch_leanreviewbench_sample(limit: int, seed: int = 42) -> list[dict[str, Any]]:
    """Fetch a stratified sample from `MechMath/LeanReviewBench` (uses local cache clone if present)."""
    local_clone = Path(".lean-faith-cache/LeanReviewBench")
    if local_clone.is_dir():
        items = _fetch_leanreviewbench_local(local_clone, limit=limit, seed=seed)
        if items:
            return items

    import csv
    import io

    try:
        import httpx  # noqa: F401
    except ImportError as exc:
        raise RuntimeError(
            "Install bench extra (`uv sync --extra bench`) to fetch remote datasets."
        ) from exc

    tree_url = "https://api.github.com/repos/MechMath/LeanReviewBench/git/trees/main?recursive=1"
    resp = _http_get_with_retry(tree_url, timeout=30.0)
    resp.raise_for_status()
    tree = resp.json().get("tree", [])
    blob_paths = [node["path"] for node in tree if node.get("type") == "blob"]

    index_files = sorted(
        p for p in blob_paths if p.startswith("datasets/") and p.endswith("/index.csv")
    )
    raw_base = "https://raw.githubusercontent.com/MechMath/LeanReviewBench/main/"

    candidates_aligned: list[tuple[str, str, str]] = []
    candidates_misaligned: list[tuple[str, str, str]] = []

    for idx_path in index_files:
        ds_dir = idx_path.rsplit("/", 1)[0]
        r = _http_get_with_retry(raw_base + idx_path, timeout=20.0)
        if r.status_code != 200:
            continue
        reader = csv.DictReader(io.StringIO(r.text))
        for row in reader:
            case_id = (row.get("id") or "").strip()
            root_decl = (row.get("root") or "").strip()
            status = (row.get("status") or "").strip().lower()
            if not case_id or status not in ("aligned", "ready", "misaligned"):
                continue
            proj_prefix = f"{ds_dir}/projects/{case_id}"
            if status in ("aligned", "ready"):
                candidates_aligned.append((proj_prefix, case_id, root_decl))
            else:
                candidates_misaligned.append((proj_prefix, case_id, root_decl))

    rng = random.Random(seed)
    rng.shuffle(candidates_aligned)
    rng.shuffle(candidates_misaligned)

    half = limit // 2
    # Over-select candidates slightly to absorb any missing/non-standard project files
    selected = [
        (*c, "aligned") for c in candidates_aligned[: half + 8]
    ] + [
        (*c, "misformalized") for c in candidates_misaligned[: (limit - half) + 8]
    ]

    aligned_items: list[dict[str, Any]] = []
    misaligned_items: list[dict[str, Any]] = []
    for proj_prefix, case_id, root_decl, label in selected:
        if label == "aligned" and len(aligned_items) >= half:
            continue
        if label == "misformalized" and len(misaligned_items) >= (limit - half):
            continue
        if len(aligned_items) >= half and len(misaligned_items) >= (limit - half):
            break
        inf_r = _http_get_with_retry(f"{raw_base}{proj_prefix}/informal.jsonl", timeout=20.0)
        if inf_r.status_code != 200:
            continue
        informal_chunks: list[str] = []
        for line in inf_r.text.splitlines():
            if line.strip():
                try:
                    obj = json.loads(line)
                    if obj.get("text"):
                        informal_chunks.append(str(obj["text"]))
                except json.JSONDecodeError:
                    continue
        informal_text = _slice_informal_spec("\n\n".join(informal_chunks).strip(), root_decl)
        if not informal_text:
            continue

        lean_paths = sorted(
            p for p in blob_paths if p.startswith(f"{proj_prefix}/formal/") and p.endswith(".lean")
        )
        formal_parts: list[str] = []
        total_chars = 0
        max_chars = 12000
        ordered_paths = sorted(lean_paths, key=lambda p: (not p.endswith("Main.lean"), len(p)))
        for lp in ordered_paths[:5]:
            if total_chars >= max_chars:
                break
            fr = _http_get_with_retry(raw_base + lp, timeout=20.0)
            if fr.status_code == 200 and fr.text.strip():
                rel_name = lp.replace(f"{proj_prefix}/", "")
                remaining = max_chars - total_chars
                body = fr.text.strip()
                if len(body) > remaining:
                    body = _slice_formal_around_decl(body, root_decl, max_chars=remaining)
                formal_parts.append(f"-- {rel_name}\n{body}")
                total_chars += len(body)
        formal_code = "\n\n".join(formal_parts).strip()
        if root_decl:
            formal_code = f"-- TARGET DECLARATION UNDER REVIEW: {root_decl}\n\n{formal_code}"
        if not formal_code:
            continue

        entry = {
            "id": f"lrb_{case_id}",
            "source": f"MechMath/LeanReviewBench/{proj_prefix}",
            "decl_root": root_decl,
            "label": label,
            "informal_spec": informal_text,
            "formal_code": formal_code,
            "sci_gold": "aligned" if label == "aligned" else "misaligned",
        }
        (aligned_items if label == "aligned" else misaligned_items).append(entry)

    return aligned_items + misaligned_items


def prepare_mixed_sample(
    out_path: Path,
    total_limit: int = 30,
    seed: int = 42,
    console: Console | None = None,
) -> list[dict[str, Any]]:
    """Build a stratified 50/50 mixed sample from LeanReviewBench + FormalRx-Test."""
    console = console or Console()
    half = total_limit // 2
    items: list[dict[str, Any]] = []

    try:
        lrb = _fetch_leanreviewbench_sample(half, seed=seed)
        console.print(f"[green]Fetched {len(lrb)} items from MechMath/LeanReviewBench[/green]")
        items.extend(lrb)
    except Exception as exc:
        console.print(f"[yellow]Warning: Could not fetch LeanReviewBench ({exc})[/yellow]")

    try:
        frx = _fetch_formalrx_sample(total_limit - len(items), seed=seed)
        console.print(f"[green]Fetched {len(frx)} items from LARK-Lab/FormalRx-Test[/green]")
        items.extend(frx)
    except Exception as exc:
        console.print(f"[yellow]Warning: Could not fetch FormalRx-Test ({exc})[/yellow]")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(items, indent=2, ensure_ascii=False), encoding="utf-8")
    console.print(f"[bold]Saved {len(items)} mixed benchmark items to {out_path}[/bold]")
    return items


def _find_decl_lean_file(formal_dir: Path | None, root_decl: str) -> Path | None:
    """Locate the `.lean` file inside `formal_dir` that declares `root_decl`."""
    if formal_dir is None or not formal_dir.is_dir():
        return None
    lean_files = sorted(formal_dir.rglob("*.lean"))
    if not lean_files:
        return None
    if root_decl:
        short = root_decl.rsplit(".", 1)[-1]
        decl_pat = re.compile(
            rf"(?m)^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
            rf"(?:theorem|lemma|def|abbrev|instance)\s+(?:[\w'.]*\.)?{re.escape(short)}\b"
        )
        for lf in lean_files:
            try:
                text = lf.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            if decl_pat.search(text):
                return lf
    for lf in lean_files:
        if lf.name == "Main.lean":
            return lf
    return lean_files[0] if len(lean_files) == 1 else None


def _evaluate_external_benchmark_item(
    *,
    item: dict[str, Any],
    ablation: Literal["static", "kernel", "llm"],
    flag_threshold: Severity,
    root_decl: str,
    informal_spec: str,
    formal_code: str,
    formal_sliced: str,
    err_cat: str,
    fallback_file_path: Path,
    formal_dir: Path | None = None,
    model: str = "gpt-5.4-mini",
    judge_model: str | None = None,
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    base_url: str | None = None,
    samples: int = 1,
    dealias: bool = True,
    extra_fields: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Unified official-pipeline evaluator for external benchmark items (`static`, `kernel`, `llm`).

    Runs `pipeline.audit_file` with `build_benchmark_audit_config` so compilable external cases
    execute the exact same Layer 0 -> Layer 1 -> Layer 2 -> Layer 3 funnel as `lean-faith audit`.
    When Lean cannot elaborate an uncompiled external snippet (e.g., missing Mathlib `.olean`):
      - `kernel`: records an explicit `ELAB_ERROR` (never fabricates `KERNEL_CLEAN`).
      - `static`: falls back transparently to text-only static rules (`static_text_fallback`).
      - `llm`: runs text-only static rules as `prior_findings` + `run_llm_audit` (`llm_uncompiled_fallback`).
    """
    gold_mis = item["label"] == "misformalized"
    base_rec: dict[str, Any] = {
        "id": item["id"],
        "source": item.get("source", ""),
        "project_group": item.get("project_group", ""),
        "gold": item["label"],
        "error_category": err_cat,
    }
    if extra_fields:
        base_rec.update(extra_fields)

    def _audit_path(path: Path):
        cfg = build_benchmark_audit_config(
            ablation=ablation,
            decl_name=root_decl or None,
            inline_spec=informal_spec or None,
            model=model,
            judge_model=judge_model,
            escalate_model=escalate_model,
            provider=provider,
            judge_provider=judge_provider,
            base_url=base_url,
            samples=samples,
            dealias=dealias,
            verify_witness=False,
        )
        rep = audit_file(path, cfg)
        if root_decl and not rep.results and not rep.errors:
            rep = audit_file(
                path,
                build_benchmark_audit_config(
                    ablation=ablation,
                    decl_name=None,
                    inline_spec=informal_spec or None,
                    model=model,
                    judge_model=judge_model,
                    escalate_model=escalate_model,
                    provider=provider,
                    judge_provider=judge_provider,
                    base_url=base_url,
                    samples=samples,
                    dealias=dealias,
                    verify_witness=False,
                ),
            )
        return rep

    target_file = _find_decl_lean_file(formal_dir, root_decl)
    try:
        if target_file is not None:
            report = _audit_path(target_file)
        else:
            with tempfile.TemporaryDirectory(prefix="lean_faith_bench_") as tmp_dir:
                tmp_lean = Path(tmp_dir) / "BenchCase.lean"
                tmp_lean.write_text(formal_code, encoding="utf-8")
                report = _audit_path(tmp_lean)
    except Exception as exc:
        return {
            **base_rec,
            "execution_mode": f"lean_{ablation}_error",
            "error": str(exc),
            "tokens": 0,
        }

    matched = report.results
    if root_decl and matched:
        exact = [
            r
            for r in matched
            if r.decl_name == root_decl or r.decl_name.endswith("." + root_decl)
        ]
        if exact:
            matched = exact

    if matched:
        all_findings = [f for r in matched for f in r.findings]
        flagged = is_findings_flagged(all_findings, flag_threshold)
        rules_triggered = sorted({f.rule_id for f in all_findings})
        any_incomplete = any(r.probe_status == "incomplete" for r in matched)
        probe_status = (
            "incomplete"
            if any_incomplete
            else ("complete" if ablation in ("kernel", "llm") else "skipped")
        )
        tokens = sum(
            r.llm_verdict.prompt_tokens + r.llm_verdict.completion_tokens for r in matched
        )

        if ablation == "kernel" and any_incomplete and not flagged:
            reasons: list[str] = []
            for r in matched:
                for p, reason in r.incomplete_reasons.items():
                    reasons.append(f"{p}: {reason}")
            return {
                **base_rec,
                "verdict": "KERNEL_INCOMPLETE",
                "model_used": f"ablation:{ablation}",
                "execution_mode": "lean_kernel_incomplete",
                "probe_status": probe_status,
                "rules_triggered": rules_triggered,
                "sci_pred": ",".join(rules_triggered) or "NONE",
                "summary": "",
                "witness": "",
                "error": "Kernel probes incomplete: " + ("; ".join(reasons) or "unknown"),
                "tokens": tokens,
            }

        outcome = ("TP" if flagged else "FN") if gold_mis else ("FP" if flagged else "TN")
        if ablation == "llm":
            llm_res = next((r.llm_verdict for r in matched if r.llm_verdict.ran), matched[0].llm_verdict)
            witness_desc = (
                llm_res.diverging_witness.object_description[:300]
                if llm_res.diverging_witness
                else ""
            )
            verdict_label = llm_res.verdict or ("MISFORMALIZED" if flagged else "ALIGNED")
            return {
                **base_rec,
                "verdict": verdict_label,
                "model_used": llm_res.model or model,
                "execution_mode": "lean_full",
                "probe_status": probe_status,
                "rules_triggered": rules_triggered,
                "sci_pred": llm_res.sci_category or (",".join(rules_triggered) or "NONE"),
                "missing_context": llm_res.missing_context,
                "summary": (llm_res.summary or "")[:360],
                "witness": witness_desc,
                "outcome": outcome,
                "tokens": tokens,
            }

        verdict_label = (
            ("KERNEL_FLAGGED" if flagged else "KERNEL_CLEAN")
            if ablation == "kernel"
            else ("STATIC_FLAGGED" if flagged else "STATIC_CLEAN")
        )
        return {
            **base_rec,
            "verdict": verdict_label,
            "model_used": f"ablation:{ablation}",
            "execution_mode": "lean_kernel" if ablation == "kernel" else "lean_static",
            "probe_status": probe_status,
            "rules_triggered": rules_triggered,
            "sci_pred": ",".join(rules_triggered) or "NONE",
            "summary": "",
            "witness": "",
            "outcome": outcome,
            "tokens": 0,
        }

    # Lean elaboration failed (e.g., missing Mathlib imports in standalone snippet).
    err_msg = "; ".join(report.errors) if report.errors else "No target declarations extracted"
    if ablation == "kernel":
        return {
            **base_rec,
            "verdict": "ELAB_ERROR",
            "model_used": f"ablation:{ablation}",
            "execution_mode": "lean_kernel_error",
            "probe_status": "error",
            "rules_triggered": [],
            "sci_pred": "NONE",
            "summary": "",
            "witness": "",
            "error": f"Lean kernel elaboration failed: {err_msg}",
            "tokens": 0,
        }

    fallback_decl = DeclIR(
        declName=root_decl or item["id"],
        kind="theorem",
        prettyType=formal_sliced,
    )
    static_findings = evaluate_static_rules(fallback_decl)

    if ablation == "static":
        flagged = is_findings_flagged(static_findings, flag_threshold)
        rules_triggered = sorted({f.rule_id for f in static_findings})
        outcome = ("TP" if flagged else "FN") if gold_mis else ("FP" if flagged else "TN")
        return {
            **base_rec,
            "verdict": "STATIC_FLAGGED" if flagged else "STATIC_CLEAN",
            "model_used": f"ablation:{ablation}",
            "execution_mode": "static_text_fallback",
            "probe_status": "skipped",
            "elab_error": err_msg,
            "rules_triggered": rules_triggered,
            "sci_pred": ",".join(rules_triggered) or "NONE",
            "summary": "",
            "witness": "",
            "outcome": outcome,
            "tokens": 0,
        }

    # `ablation == "llm"` uncompiled fallback: feed text static prior findings into Layer 3 LLM audit.
    try:
        verdict, llm_findings = run_llm_audit(
            decl=fallback_decl,
            file_path=fallback_file_path,
            spec_text=informal_spec,
            prior_findings=static_findings,
            model=model,
            judge_model=judge_model,
            escalate_model=escalate_model,
            provider=provider,
            judge_provider=judge_provider,
            base_url=base_url,
            samples=samples,
            dealias=dealias,
            verify_witness=False,
        )
        all_findings = [*static_findings, *llm_findings]
        tokens = verdict.prompt_tokens + verdict.completion_tokens
        flagged = is_findings_flagged(all_findings, flag_threshold)
        rules_triggered = sorted({f.rule_id for f in all_findings})
        outcome = ("TP" if flagged else "FN") if gold_mis else ("FP" if flagged else "TN")
        witness_desc = (
            verdict.diverging_witness.object_description[:300]
            if verdict.diverging_witness
            else ""
        )
        return {
            **base_rec,
            "verdict": verdict.verdict,
            "model_used": verdict.model,
            "execution_mode": "llm_uncompiled_fallback",
            "probe_status": "skipped",
            "elab_error": err_msg,
            "rules_triggered": rules_triggered,
            "sci_pred": verdict.sci_category,
            "missing_context": verdict.missing_context,
            "summary": (verdict.summary or "")[:360],
            "witness": witness_desc,
            "outcome": outcome,
            "tokens": tokens,
        }
    except Exception as exc:
        return {
            **base_rec,
            "execution_mode": "llm_uncompiled_error",
            "error": str(exc),
            "tokens": 0,
        }


def run_mixed_benchmark(
    sample_path: Path,
    total_limit: int = 30,
    seed: int = 42,
    prepare_only: bool = False,
    model: str = "gpt-5.4-mini",
    judge_model: str | None = None,
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    base_url: str | None = None,
    samples: int = 1,
    dealias: bool = True,
    flag_threshold: Severity = Severity.WARN,
    force_refresh: bool = False,
    ablation: Literal["static", "kernel", "llm"] = "llm",
    split: str = "all",
    dev_ratio: float = 0.3,
    console: Console | None = None,
) -> tuple[BenchMetrics | None, list[dict[str, Any]]]:
    """Prepare and (optionally) evaluate `lean-faith` on the mixed LeanReviewBench + FormalRx sample."""
    console = console or Console()
    if force_refresh or not sample_path.exists():
        items = prepare_mixed_sample(sample_path, total_limit=total_limit, seed=seed, console=console)
    else:
        items = json.loads(sample_path.read_text(encoding="utf-8"))
        if len(items) < total_limit and sample_path.name == "mixed_sample.json":
            items = prepare_mixed_sample(sample_path, total_limit=total_limit, seed=seed, console=console)

    if prepare_only:
        return None, items

    from concurrent.futures import ThreadPoolExecutor

    subset = split_items_by_project(items[:total_limit], split=split, dev_ratio=dev_ratio, seed=seed)

    def _eval_one(item: dict[str, Any]) -> dict[str, Any]:
        root_decl = item.get("decl_root", "")
        informal_sliced = _slice_informal_spec(
            item["informal_spec"],
            root_decl,
            max_chars=8000,
        )
        formal_sliced = _slice_formal_around_decl(
            item["formal_code"],
            root_decl,
            max_chars=14500,
        )
        gold_mis = item["label"] == "misformalized"
        err_cat = str(item.get("sci_gold") or item.get("dataset") or ("misaligned" if gold_mis else "aligned"))
        formal_dir_raw = item.get("formal_dir")
        return _evaluate_external_benchmark_item(
            item=item,
            ablation=ablation,
            flag_threshold=flag_threshold,
            root_decl=root_decl,
            informal_spec=informal_sliced,
            formal_code=item["formal_code"],
            formal_sliced=formal_sliced,
            err_cat=err_cat,
            fallback_file_path=sample_path,
            formal_dir=Path(formal_dir_raw) if formal_dir_raw else None,
            model=model,
            judge_model=judge_model,
            escalate_model=escalate_model,
            provider=provider,
            judge_provider=judge_provider,
            base_url=base_url,
            samples=samples,
            dealias=dealias,
        )

    with ThreadPoolExecutor(max_workers=min(4, max(1, len(subset)))) as pool:
        details = list(pool.map(_eval_one, subset))

    tp = sum(1 for d in details if d.get("outcome") == "TP")
    fp = sum(1 for d in details if d.get("outcome") == "FP")
    tn = sum(1 for d in details if d.get("outcome") == "TN")
    fn = sum(1 for d in details if d.get("outcome") == "FN")
    errors = sum(1 for d in details if "error" in d)
    total_tokens = sum(int(d.get("tokens", 0)) for d in details)

    metrics = BenchMetrics(
        dataset=f"mixed({sample_path.name})",
        total=len(subset),
        tp=tp,
        fp=fp,
        tn=tn,
        fn=fn,
        total_tokens=total_tokens,
        errors=errors,
        ablation_mode=ablation,
        project_split=split,
        flag_threshold=flag_threshold.value,
        execution_modes=_tally_execution_modes(details),
        bootstrap_ci_95=compute_bootstrap_ci([str(d.get("outcome", "")) for d in details]),
        per_category_recall=compute_per_category_recall(details),
    )
    _print_bench_summary(metrics, details, console)
    return metrics, details


def run_leanreviewbench_full(
    repo_dir: Path,
    model: str = "deepseek-chat",
    judge_model: str | None = "deepseek-reasoner",
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    base_url: str | None = None,
    samples: int = 1,
    dealias: bool = True,
    flag_threshold: Severity = Severity.WARN,
    checkpoint_path: Path | None = None,
    workers: int = 4,
    limit: int | None = None,
    ablation: Literal["static", "kernel", "llm"] = "llm",
    split: str = "all",
    dev_ratio: float = 0.3,
    split_seed: int = 42,
    console: Console | None = None,
) -> tuple[BenchMetrics, list[dict[str, Any]]]:
    """Run Layer 3 (+ Lean Compass review cone + L3b) across ALL 197 real projects in LeanReviewBench.

    Supports incremental JSONL checkpoint/resume (`checkpoint_path`) so long multi-provider runs
    never lose completed items if interrupted.
    """
    import csv
    import threading
    from concurrent.futures import ThreadPoolExecutor

    console = console or Console()
    datasets_dir = repo_dir / "datasets"
    if not datasets_dir.is_dir():
        raise FileNotFoundError(
            f"LeanReviewBench clone not found at {repo_dir}. "
            "Clone https://github.com/MechMath/LeanReviewBench into .lean-faith-cache/LeanReviewBench first."
        )

    from lean_faith.dep_slicer import extract_project_dep_closure

    items: list[dict[str, Any]] = []
    for idx_csv in sorted(datasets_dir.glob("*/index.csv")):
        ds_dir = idx_csv.parent
        with idx_csv.open(encoding="utf-8", errors="replace") as fh:
            for row in csv.DictReader(fh):
                case_id = (row.get("id") or "").strip()
                root_decl = (row.get("root") or "").strip()
                status = (row.get("status") or "").strip().lower()
                if not case_id or status not in ("aligned", "ready", "misaligned"):
                    continue
                proj_dir = ds_dir / "projects" / case_id
                if not proj_dir.is_dir():
                    continue
                inf_file = proj_dir / "informal.jsonl"
                if not inf_file.is_file():
                    continue
                informal_chunks: list[str] = []
                for line in inf_file.read_text(encoding="utf-8", errors="replace").splitlines():
                    if line.strip():
                        try:
                            obj = json.loads(line)
                            if obj.get("text"):
                                informal_chunks.append(str(obj["text"]))
                        except json.JSONDecodeError:
                            continue
                informal_text = _slice_informal_spec("\n\n".join(informal_chunks).strip(), root_decl)
                if not informal_text:
                    continue

                formal_dir = proj_dir / "formal"
                closure_code = (
                    extract_project_dep_closure(formal_dir, proj_dir, root_decl, max_chars=14000, max_depth=10)
                    if root_decl
                    else None
                )
                if not closure_code:
                    lean_files = sorted(formal_dir.rglob("*.lean")) if formal_dir.is_dir() else []
                    parts: list[str] = []
                    budget = 12000
                    for lf in sorted(lean_files, key=lambda p: (p.name != "Main.lean", len(str(p))))[:6]:
                        raw = lf.read_text(encoding="utf-8", errors="replace").strip()
                        if not raw:
                            continue
                        comp = compact_lean_for_llm(raw, strip_docstrings=False)
                        if len(comp) > budget:
                            comp = _slice_formal_around_decl(comp, root_decl, max_chars=budget)
                        parts.append(f"-- {lf.relative_to(proj_dir).as_posix()}\n{comp}")
                        budget -= len(comp)
                        if budget <= 0:
                            break
                    closure_code = "\n\n".join(parts).strip()
                    if root_decl:
                        closure_code = f"-- TARGET DECLARATION UNDER REVIEW: {root_decl}\n\n{closure_code}"
                if not closure_code:
                    continue

                label = "aligned" if status in ("aligned", "ready") else "misformalized"
                err_cat = (
                    (row.get("mismatch_type") or row.get("error_type") or row.get("category") or ds_dir.name).strip()
                    if label == "misformalized"
                    else "aligned"
                )
                rel_proj = proj_dir.relative_to(repo_dir).as_posix()
                items.append(
                    {
                        "id": f"lrb_{ds_dir.name}_{case_id}",
                        "source": f"MechMath/LeanReviewBench/{rel_proj}",
                        "dataset": ds_dir.name,
                        "error_category": err_cat,
                        "decl_root": root_decl,
                        "label": label,
                        "informal_spec": informal_text,
                        "formal_code": closure_code,
                        "formal_dir": str(formal_dir) if formal_dir.is_dir() else "",
                    }
                )

    items = split_items_by_project(items, split=split, dev_ratio=dev_ratio, seed=split_seed)
    if limit is not None and limit > 0:
        items = items[:limit]

    # Resume from checkpoint JSONL if present
    done_by_id: dict[str, dict[str, Any]] = {}
    if checkpoint_path is not None and checkpoint_path.is_file():
        for line in checkpoint_path.read_text(encoding="utf-8", errors="replace").splitlines():
            if not line.strip():
                continue
            try:
                rec = json.loads(line)
                if rec.get("id") and "error" not in rec:
                    done_by_id[rec["id"]] = rec
            except json.JSONDecodeError:
                continue

    pending = [it for it in items if it["id"] not in done_by_id]
    console.print(
        f"[bold]LeanReviewBench Full Suite[/bold]: {len(items)} total cases "
        f"({len(done_by_id)} resumed from checkpoint, {len(pending)} pending)"
    )

    write_lock = threading.Lock()
    if checkpoint_path is not None:
        checkpoint_path.parent.mkdir(parents=True, exist_ok=True)
    completed_count = len(done_by_id)

    def _eval_one(item: dict[str, Any]) -> dict[str, Any]:
        nonlocal completed_count
        root_decl = item.get("decl_root", "")
        formal_sliced = _slice_formal_around_decl(item["formal_code"], root_decl, max_chars=14500)
        formal_dir_raw = item.get("formal_dir")
        rec = _evaluate_external_benchmark_item(
            item=item,
            ablation=ablation,
            flag_threshold=flag_threshold,
            root_decl=root_decl,
            informal_spec=item["informal_spec"],
            formal_code=item["formal_code"],
            formal_sliced=formal_sliced,
            err_cat=item.get("error_category", item["dataset"]),
            fallback_file_path=repo_dir,
            formal_dir=Path(formal_dir_raw) if formal_dir_raw else None,
            model=model,
            judge_model=judge_model,
            escalate_model=escalate_model,
            provider=provider,
            judge_provider=judge_provider,
            base_url=base_url,
            samples=samples,
            dealias=dealias,
            extra_fields={
                "dataset": item["dataset"],
                "project_group": item.get("project_group", item["dataset"]),
                "missing_context": [],
            },
        )
        with write_lock:
            completed_count += 1
            if checkpoint_path is not None and "error" not in rec:
                with checkpoint_path.open("a", encoding="utf-8") as fh:
                    fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
            if completed_count % 10 == 0 or completed_count == len(items):
                console.print(
                    f"  [dim]Progress: {completed_count}/{len(items)} "
                    f"(latest: {rec['id']} -> {rec.get('outcome', 'ERR')})[/dim]"
                )
        return rec

    if pending:
        with ThreadPoolExecutor(max_workers=max(1, min(workers, len(pending)))) as pool:
            for rec in pool.map(_eval_one, pending):
                done_by_id[rec["id"]] = rec

    details = [done_by_id[it["id"]] for it in items if it["id"] in done_by_id]
    tp = sum(1 for d in details if d.get("outcome") == "TP")
    fp = sum(1 for d in details if d.get("outcome") == "FP")
    tn = sum(1 for d in details if d.get("outcome") == "TN")
    fn = sum(1 for d in details if d.get("outcome") == "FN")
    errors = sum(1 for d in details if "error" in d)
    total_tokens = sum(int(d.get("tokens", 0)) for d in details)

    metrics = BenchMetrics(
        dataset=f"LeanReviewBench({len(items)})",
        total=len(items),
        tp=tp,
        fp=fp,
        tn=tn,
        fn=fn,
        total_tokens=total_tokens,
        errors=errors,
        ablation_mode=ablation,
        project_split=split,
        flag_threshold=flag_threshold.value,
        execution_modes=_tally_execution_modes(details),
        bootstrap_ci_95=compute_bootstrap_ci([str(d.get("outcome", "")) for d in details]),
        per_category_recall=compute_per_category_recall(details),
    )
    _print_bench_summary(metrics, details, console)
    return metrics, details


def _print_bench_summary(
    metrics: BenchMetrics,
    details: list[dict[str, Any]],
    console: Console,
) -> None:
    table = Table(title=f"lean-faith Benchmark: {metrics.dataset} [{metrics.ablation_mode} | split={metrics.project_split}]")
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
