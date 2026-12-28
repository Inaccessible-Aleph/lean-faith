"""Benchmark harness for `lean-faith`:
  1. `seed`: 26-case zero-Mathlib offline regression suite (16 misformalized + 10 aligned)
  2. `mixed`: Stratified mixed sampler combining:
     - `MechMath/LeanReviewBench` (project-level dependency context benchmark)
     - `LARK-Lab/FormalRx-Test` (SCI 28-category autoformalization error benchmark)
"""

from __future__ import annotations

import json
import re
import tempfile
from pathlib import Path
from typing import Any, Literal

from rich.console import Console

from lean_faith.bench_fetch import (  # noqa: F401
    _camel_to_snake,
    _fetch_formalrx_sample,
    _fetch_leanreviewbench_local,
    _fetch_leanreviewbench_sample,
    _http_get_with_retry,
    _slice_formal_around_decl,
    _slice_informal_spec,
    prepare_mixed_sample,
)
from lean_faith.bench_metrics import (  # noqa: F401
    BenchMetrics,
    _extract_project_group,
    _print_bench_summary,
    _tally_execution_modes,
    build_benchmark_audit_config,
    compute_bootstrap_ci,
    compute_per_category_recall,
    compute_trivial_baselines,
    is_findings_flagged,
    split_items_by_project,
)
from lean_faith.config import ProjectConfig
from lean_faith.ir import DeclIR, Severity, compact_lean_for_llm
from lean_faith.lean_runner import extract_files_batch
from lean_faith.llm_auditor import run_llm_audit
from lean_faith.pipeline import _audit_extracted_file, audit_file
from lean_faith.static_rules import evaluate_static_rules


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
