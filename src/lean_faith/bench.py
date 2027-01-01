"""Benchmark harness for `lean-faith`:
  1. `seed`: 26-case zero-Mathlib offline regression suite (16 misformalized + 10 aligned)
  2. `mixed`: Stratified mixed sampler combining:
     - `MechMath/LeanReviewBench` (project-level dependency context benchmark)
     - `LARK-Lab/FormalRx-Test` (SCI 28-category autoformalization error benchmark)
"""

from __future__ import annotations

import json
import tempfile
import time
from collections.abc import Callable, Mapping, Sequence
from contextlib import nullcontext
from pathlib import Path
from typing import Any, Literal

from rich.console import Console

from lean_faith.audit_policy import resolve_effective_policy
from lean_faith.audit_result import (
    RetentionPolicy,
    TargetResolution,
    TargetResolutionStatus,
    make_declaration_ref,
)
from lean_faith.audit_result import (
    canonical_digest as _canonical_digest,
)
from lean_faith.bench_checkpoint import (
    DEFAULT_RETRY_STATUSES,
    CanonicalBenchRun,
    CanonicalCaseResult,
    CheckpointAnomaly,
    ExperimentAttemptStore,
    build_canonical_bench_run,
    build_canonical_case_result,
    check_reusable_attempt,
    extract_incomplete_reasons,
    project_legacy_metrics,
    project_legacy_row,
)
from lean_faith.bench_fetch import (  # noqa: F401
    _camel_to_snake,
    _fetch_formalrx_sample,
    _fetch_leanreviewbench_local,
    _fetch_leanreviewbench_sample,
    _http_get_with_retry,
    _slice_formal_around_decl,
    _slice_informal_spec,
    describe_sample_source,
    prepare_mixed_sample,
)
from lean_faith.bench_manifest import (
    BENCH_PROTOCOL_VERSION,  # noqa: F401
    DEFAULT_RETENTION,  # noqa: F401
    MIXED_DEFAULT_LIMIT,  # noqa: F401
    build_bench_manifest,
    collect_git_info,
    collect_implementation_info,
    collect_lockfile_info,
    collect_toolchain_info,
    default_manifest_dir,
    preflight_manifest_targets,
    prepare_benchmark_cases,
    read_mode_budget,
    resolve_bench_modes,
    resolve_effective_limit,
    resolve_mode_workers,
    resolve_retention,
    verify_case_reusability,
    write_bench_manifest,
)
from lean_faith.bench_metrics import (  # noqa: F401
    BenchMetrics,
    CanonicalBenchSummary,
    FormalSummaryRejectedError,
    PairedComparison,
    _extract_project_group,
    _print_bench_summary,
    _tally_execution_modes,
    build_benchmark_audit_config,
    compare_canonical_runs,
    compute_bootstrap_ci,
    compute_canonical_trivial_baselines,
    compute_paired_project_bootstrap,
    compute_per_category_recall,
    compute_project_bootstrap_ci,
    compute_trivial_baselines,
    format_metric_rate,
    is_findings_flagged,
    partition_items_by_project,
    print_canonical_bench_summary,
    print_paired_comparison,
    split_items_by_project,
    summarize_canonical_run,
    summarize_canonical_run_from_checkpoint,
)
from lean_faith.bench_project import LRB_PREFIX, PROJECT_TIMEOUT, bind_project, compiled_project
from lean_faith.config import ProjectConfig
from lean_faith.ir import AuditReport, DeclIR, Severity, compact_lean_for_llm
from lean_faith.lean_runner import extract_files_batch
from lean_faith.llm_auditor import run_llm_audit
from lean_faith.pipeline import (
    AuditRequest,
    _audit_extracted_file,
    audit_v2_with_v1,
    finalize_extracted_file_v2,
    plan_extracted_file_v2,
)
from lean_faith.static_rules import evaluate_static_rules
from lean_faith.target_resolution import (
    INCOMPLETE_BATCH_SCOPE,
    build_target_index_from_probes,
    build_target_index_from_refs,
    inspect_batch_ir_coverage,
    resolve_targets,
)


def _resolve_retry_statuses(
    retry_statuses: Sequence[str] = (),
    retry_failed: bool = False,
) -> tuple[str, ...]:
    if retry_statuses:
        return tuple(str(x).strip().lower() for x in retry_statuses if str(x).strip())
    if retry_failed:
        return tuple(DEFAULT_RETRY_STATUSES)
    return ()


def _case_record_for_item(item: Mapping[str, Any], *, mode: str, fallback_idx: int = 0) -> dict[str, Any]:
    raw_rec = item.get("_bench_case_record")
    if isinstance(raw_rec, Mapping):
        return dict(raw_rec)
    cid = str(item.get("id") or f"case_{fallback_idx}")
    target = str(item.get("decl_root") or item.get("decl") or "")
    pk = _canonical_digest({"id": cid, "target": target}, namespace="bench_ephemeral_pair")
    return {
        "case_id": cid,
        "pair_key": pk,
        "project_group": str(item.get("project_group") or ""),
        "split": str(item.get("split") or "all"),
        "target": target,
        "gold_label": str(item.get("label") or ""),
        "gold_version": str(item.get("gold_version") or "v1"),
        "error_category": str(item.get("error_category") or ""),
        "expected_rules": list(item.get("expected_rules") or []),
        "input_verified": False,
        "reusable": False,
        "resume_keys": {},
    }


def _collect_decl_sensitive_texts(decls: Sequence[Any], extra: Sequence[str] = ()) -> list[str]:
    texts: list[str] = [str(x) for x in extra if x]
    for r in decls:
        for val in (getattr(r, "spec_text", None), getattr(r, "pretty_type", None)):
            if val:
                texts.append(str(val))
        lv = getattr(r, "llm_verdict", None)
        if lv is not None:
            for val in (
                getattr(lv, "blind_translation", None),
                getattr(lv, "summary", None),
                getattr(lv, "suggested_lean_signature", None),
            ):
                if val:
                    texts.append(str(val))
            dw = getattr(lv, "diverging_witness", None)
            if dw is not None:
                for val in (
                    getattr(dw, "object_description", None),
                    getattr(dw, "optional_lean_example", None),
                ):
                    if val:
                        texts.append(str(val))
        for f in getattr(r, "findings", ()) or ():
            if getattr(f, "detail", None):
                texts.append(str(f.detail))
            if getattr(f, "evidence", None):
                texts.append(str(f.evidence))
    return texts


def _plan_cases_with_store(
    *,
    items: Sequence[dict[str, Any]],
    case_records_by_pair: Mapping[str, dict[str, Any]],
    store: ExperimentAttemptStore | None,
    mode: Literal["static", "kernel", "llm"],
    experiment_key: str,
    retry_statuses: Sequence[str],
    base_dir: Path | None = None,
    toolchain_digest: str | None = None,
    impl_identity: str | None = None,
    slice_fn: Callable[[dict[str, Any]], tuple[str, str]] | None = None,
    is_seed: bool = False,
) -> tuple[
    list[dict[str, Any]],
    dict[str, CanonicalCaseResult],
    dict[str, dict[str, Any]],
    list[dict[str, Any]],
]:
    pending: list[dict[str, Any]] = []
    results_by_pair: dict[str, CanonicalCaseResult] = {}
    legacy_by_pair: dict[str, dict[str, Any]] = {}
    rejected_reuse: list[dict[str, Any]] = []
    if store is None or store.state is None:
        return list(items), results_by_pair, legacy_by_pair, rejected_reuse

    conflict_reasons_by_pair: dict[str, list[str]] = {}
    for conf in store.state.conflicts:
        cpk = str(conf.get("pair_key") or "")
        if not cpk:
            continue
        ccode = str(conf.get("code") or "attempt_digest_conflict")
        bucket = conflict_reasons_by_pair.setdefault(cpk, [])
        if ccode not in bucket:
            bucket.append(ccode)

    for idx, item in enumerate(items):
        rec = _case_record_for_item(item, mode=mode, fallback_idx=idx)
        pk = str(rec.get("pair_key") or "")
        frozen_rec = case_records_by_pair.get(pk, rec)
        if pk in conflict_reasons_by_pair:
            rejected_reuse.append(
                {
                    "case_id": str(frozen_rec.get("case_id") or item.get("id") or ""),
                    "pair_key": pk,
                    "reasons": list(conflict_reasons_by_pair[pk]),
                }
            )
            continue
        existing = store.state.latest_by_pair.get(pk)
        if existing is None:
            pending.append(item)
            continue

        informal_s: str | None = None
        formal_s: str | None = None
        if slice_fn is not None:
            informal_s, formal_s = slice_fn(item)
        reusable_d1, d1_reasons, _ = verify_case_reusability(
            frozen_rec,
            item,
            mode=mode,
            experiment_key=experiment_key,
            base_dir=base_dir,
            formal_slice=formal_s,
            informal_slice=informal_s,
            toolchain_digest=toolchain_digest,
            expected_experiment_key=experiment_key,
            expected_impl_identity=impl_identity,
            current_impl_identity=impl_identity,
        )
        if not reusable_d1:
            rejected_reuse.append(
                {
                    "case_id": str(frozen_rec.get("case_id") or item.get("id") or ""),
                    "pair_key": pk,
                    "reasons": d1_reasons,
                }
            )
            pending.append(item)
            continue

        ok_d2, d2_reason = check_reusable_attempt(
            existing,
            case_record=frozen_rec,
            mode=mode,
            experiment_key=experiment_key,
            retry_statuses=retry_statuses,
        )
        if not ok_d2:
            if d2_reason and d2_reason.startswith("explicit_retry:"):
                prev_status = d2_reason.split(":", 1)[1]
                store.state.anomalies.append(
                    CheckpointAnomaly(
                        code="explicit_retry_requested",
                        message=f"explicit retry requested for {prev_status} attempt",
                        pair_key=pk,
                        attempt_seq=int(existing.get("attempt_seq") or 0),
                    )
                )
            else:
                rejected_reuse.append(
                    {
                        "case_id": str(frozen_rec.get("case_id") or item.get("id") or ""),
                        "pair_key": pk,
                        "reasons": [d2_reason or "not_reusable"],
                    }
                )
            pending.append(item)
            continue

        loaded = store.load_case_result_from_entry(existing)
        results_by_pair[pk] = loaded
        legacy_by_pair[pk] = project_legacy_row(
            loaded,
            source=str(item.get("source") or ""),
            dataset=str(item.get("dataset") or ""),
            include_dataset_fields=(str(item.get("dataset") or "") != "" and "dataset" in item and not is_seed),
            is_seed=is_seed,
        )

    return pending, results_by_pair, legacy_by_pair, rejected_reuse


def _safe_target_err_status(err_text: str) -> str:
    low = err_text.lower()
    for cand in ("missing", "ambiguous", "excluded", "error"):
        if f"({cand}):" in low:
            return cand
    return "error"

def run_seed_benchmark(
    seed_dir: Path,
    run_llm: bool | None = None,
    model: str = "gpt-5.4-mini",
    judge_model: str | None = None,
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    base_url: str | None = None,
    samples: int = 1,
    dealias: bool = True,
    flag_threshold: Severity = Severity.WARN,
    ablation: Literal["auto", "static", "kernel", "llm"] | None = None,
    split: str = "all",
    dev_ratio: float = 0.3,
    split_seed: int = 42,
    limit: int | None = None,
    limit_explicit: bool | None = None,
    prepare_only: bool = False,
    manifest_dir: Path | None = None,
    retention: str | None = None,
    allow_raw_retention: bool = False,
    toolchain: dict[str, Any] | None = None,
    git_info: dict[str, Any] | None = None,
    lockfile_info: dict[str, Any] | None = None,
    implementation_info: dict[str, Any] | None = None,
    out_path: Path | None = None,
    manifest_modes: list[Literal["static", "kernel", "llm"]] | None = None,
    requested_ablation: str | None = None,
    checkpoint_path: Path | None = None,
    retry_statuses: Sequence[str] = (),
    retry_failed: bool = False,
    on_canonical_run: Callable[[CanonicalBenchRun], None] | None = None,
    on_ordered_case_records: Callable[[list[dict[str, Any]]], None] | None = None,
    console: Console | None = None,
) -> tuple[BenchMetrics | None, list[dict[str, Any]]]:
    """Run `lean-faith` over the 26-case offline seed benchmark with ablation, split & resume support."""
    console = console or Console()
    resolved_modes, llm_pref_label = resolve_bench_modes(ablation, run_llm)
    eff_ablation: Literal["static", "kernel", "llm"] = resolved_modes[0]
    eff_limit, eff_limit_explicit = resolve_effective_limit("seed", limit)
    if limit_explicit is not None:
        eff_limit_explicit = bool(limit_explicit)
    eff_retention = resolve_retention(retention, allow_raw_retention=allow_raw_retention)
    eff_retry = _resolve_retry_statuses(retry_statuses, retry_failed)

    manifest_path = seed_dir / "manifest.json"
    all_cases = json.loads(manifest_path.read_text(encoding="utf-8"))
    tc = toolchain if toolchain is not None else collect_toolchain_info()
    cases, selection_meta = prepare_benchmark_cases(
        all_cases,
        split=split,
        dev_ratio=dev_ratio,
        seed=split_seed,
        limit=eff_limit,
        base_dir=seed_dir,
        toolchain_digest=tc["digest"],
    )

    eff_manifest_dir = (
        manifest_dir
        if manifest_dir is not None
        else (default_manifest_dir("seed", out_path=out_path) if prepare_only else None)
    )
    manifest_obj: dict[str, Any] | None = None
    case_records: list[dict[str, Any]] = []
    if (
        eff_manifest_dir is not None
        or checkpoint_path is not None
        or on_canonical_run is not None
        or on_ordered_case_records is not None
    ):
        if eff_manifest_dir is not None:
            preflight_manifest_targets(
                eff_manifest_dir,
                out_path=out_path,
                source_paths=(seed_dir,),
                dataset_kind="seed",
            )
        from lean_faith.audit_result import canonical_digest

        src_meta = {
            "dataset_kind": "seed",
            "source_kind": "bundled_seed",
            "entry_count": len(all_cases),
            "is_subsample": False,
            "snapshot_digest": canonical_digest(
                sorted(
                    (str(c.get("id") or ""), str(c.get("file") or ""), str(c.get("decl") or ""))
                    for c in all_cases
                ),
                namespace="bench_seed_source",
            ),
            "note": None,
        }
        manifest_obj, case_records = build_bench_manifest(
            dataset="seed_v0",
            dataset_kind="seed",
            source_meta=src_meta,
            selection_meta=selection_meta,
            modes=list(manifest_modes) if manifest_modes else resolved_modes,
            requested_ablation=requested_ablation or ("auto" if ablation is None else str(ablation).lower()),
            llm_preference=llm_pref_label,
            prepare_only=prepare_only,
            requested_limit=limit,
            limit_explicit=eff_limit_explicit,
            effective_limit=eff_limit,
            flag_threshold=flag_threshold,
            model=model,
            judge_model=judge_model,
            escalate_model=escalate_model,
            provider=provider,
            judge_provider=judge_provider,
            base_url=base_url,
            samples=samples,
            dealias=dealias,
            workers=None,
            timeout_s=180.0,
            retention=eff_retention,
            allow_raw_retention=allow_raw_retention,
            toolchain=tc,
            git_info=git_info if git_info is not None else collect_git_info(),
            lockfile_info=lockfile_info if lockfile_info is not None else collect_lockfile_info(),
            implementation_info=(
                implementation_info if implementation_info is not None else collect_implementation_info()
            ),
        )
        if eff_manifest_dir is not None:
            written_manifest, written_cases = write_bench_manifest(
                eff_manifest_dir,
                manifest_obj,
                case_records,
                out_path=out_path,
                source_paths=(seed_dir,),
            )
            if prepare_only:
                console.print(f"Prepared manifest: {written_manifest}")
                console.print(f"Prepared cases: {written_cases}")

    if prepare_only:
        return None, cases

    if manifest_obj is not None:
        exp_key = str(manifest_obj["experiments"][eff_ablation]["experiment_key"])
        cases_digest = manifest_obj.get("cases_digest")
        impl_identity = (manifest_obj.get("implementation") or {}).get("identity_digest")
        case_records_by_pair = {str(r["pair_key"]): dict(r) for r in case_records}
        ordered_records = case_records
        mode_workers = int(read_mode_budget(manifest_obj, eff_ablation).get("workers") or 1)
    else:
        exp_key = ""
        cases_digest = None
        impl_identity = None
        ordered_records = [_case_record_for_item(c, mode=eff_ablation, fallback_idx=i) for i, c in enumerate(cases)]
        case_records_by_pair = {str(r["pair_key"]): r for r in ordered_records}
        mode_workers = resolve_mode_workers("seed", eff_ablation, len(cases))

    store: ExperimentAttemptStore | None = None
    if checkpoint_path is not None:
        store = ExperimentAttemptStore(
            checkpoint_path,
            mode=eff_ablation,
            experiment_key=exp_key,
            dataset="seed_v0",
            dataset_kind="seed",
            cases_digest=cases_digest,
            retention=eff_retention,
            flag_threshold=flag_threshold.value,
        )
        store.initialize()

    pending_cases, results_by_pair, legacy_by_pair, rejected_reuse = _plan_cases_with_store(
        items=cases,
        case_records_by_pair=case_records_by_pair,
        store=store,
        mode=eff_ablation,
        experiment_key=exp_key,
        retry_statuses=eff_retry,
        base_dir=seed_dir,
        toolchain_digest=tc["digest"],
        impl_identity=impl_identity,
        is_seed=True,
    )

    from concurrent.futures import ThreadPoolExecutor, as_completed

    project_cfg = ProjectConfig()
    if pending_cases:
        def _commit_seed_outcome(
            idx: int,
            case: dict[str, Any],
            results: list[Any],
            errs: list[str],
            elapsed_ms: int,
            exc: Exception | None,
            report_v2: Any = None,
            lean_version: str = "",
        ) -> None:
            base_rec = _case_record_for_item(case, mode=eff_ablation, fallback_idx=idx)
            rec = case_records_by_pair.get(str(base_rec["pair_key"]), base_rec)
            pk = str(rec["pair_key"])
            sensitive: list[str] = [str(case.get("informal_spec") or ""), *errs]
            if exc is not None:
                sensitive.append(str(exc))
            file_raw = case.get("file")
            lean_p = (seed_dir / file_raw).resolve() if isinstance(file_raw, str) and file_raw.strip() else None
            if lean_p is not None:
                try:
                    if lean_p.is_file():
                        sensitive.append(lean_p.read_text(encoding="utf-8", errors="replace"))
                except OSError:
                    pass

            if exc is not None:
                c_res = build_canonical_case_result(
                    case_record=rec,
                    requested_mode=eff_ablation,
                    experiment_key=exp_key,
                    flag_threshold=flag_threshold,
                    retention=eff_retention,
                    elapsed_ms=elapsed_ms,
                    execution_error=True,
                    raw_error=str(exc),
                )
                l_row = project_legacy_row(c_res, error_detail=str(exc), is_seed=True)
            else:
                _refs = [
                    make_declaration_ref(
                        project="seed_v0",
                        path=str(case.get("file", "unknown")),
                        snapshot=_canonical_digest({"fp": r.fingerprint or r.decl_name}, namespace="bench_snap"),
                        full_name=r.decl_name,
                    )
                    for r in results
                ]
                _idx = build_target_index_from_refs(_refs, project="seed_v0")
                _ress, _matched_refs = resolve_targets([str(case.get("decl") or "")], _idx)
                _r0 = _ress[0]
                if _r0.status != TargetResolutionStatus.RESOLVED or not _matched_refs:
                    err_detail = _r0.reason or errs or ["Declaration not found"]
                    c_res = build_canonical_case_result(
                        case_record=rec,
                        requested_mode=eff_ablation,
                        experiment_key=exp_key,
                        flag_threshold=flag_threshold,
                        retention=eff_retention,
                        elapsed_ms=elapsed_ms,
                        target_error=True,
                        raw_error=err_detail,
                        extra_meta={"target_status": _r0.status.value},
                    )
                    l_row = project_legacy_row(
                        c_res,
                        error_detail=err_detail,
                        target_resolution=_r0.model_dump(mode="json"),
                        is_seed=True,
                    )
                else:
                    _by_name = {r.decl_name: r for r in results}
                    res = _by_name[_matched_refs[0].full_name]
                    sensitive = _collect_decl_sensitive_texts([res], sensitive)
                    rep_v1 = AuditReport(
                        lean_version=lean_version,
                        target=str(lean_p or file_raw or "BenchCase.lean"),
                        results=[res],
                        errors=list(errs),
                    )
                    c_res = build_canonical_case_result(
                        case_record=rec,
                        requested_mode=eff_ablation,
                        experiment_key=exp_key,
                        flag_threshold=flag_threshold,
                        retention=eff_retention,
                        elapsed_ms=elapsed_ms,
                        report_v2=report_v2,
                        report_v1=rep_v1,
                        matched_results=[res],
                    )
                    l_row = project_legacy_row(c_res, is_seed=True)

            if store is not None:
                store.commit_attempt(c_res, sensitive_texts=sensitive)
            results_by_pair[pk] = c_res
            legacy_by_pair[pk] = l_row

        valid_pending: list[tuple[int, dict[str, Any], Path]] = []
        for idx, case in enumerate(pending_cases):
            missing_fields = [
                fld
                for fld in ("file", "decl", "label")
                if not isinstance(case.get(fld), str) or not str(case.get(fld)).strip()
            ]
            if missing_fields:
                _commit_seed_outcome(
                    idx, case, [], [], 0, ValueError(f"missing_required_field:{','.join(missing_fields)}")
                )
                continue
            if case["label"] not in ("aligned", "misformalized"):
                _commit_seed_outcome(idx, case, [], [], 0, ValueError("invalid_label"))
                continue
            valid_pending.append((idx, case, (seed_dir / case["file"]).resolve()))

        if valid_pending:
            lean_files = [lf for _, _, lf in valid_pending]
            batch_ir: dict[Path, Any] = {}
            batch_exc: Exception | None = None
            try:
                batch_ir = extract_files_batch(lean_files, timeout_s=180.0)
            except Exception as exc:
                batch_exc = exc

            if batch_exc is not None:
                for idx, case, _ in valid_pending:
                    _commit_seed_outcome(idx, case, [], [str(batch_exc)], 0, batch_exc)
            else:
                def _audit_case(entry: tuple[int, dict[str, Any], Path]) -> tuple[int, dict[str, Any], list[Any], list[str], int, Exception | None, Any, str]:
                    idx, case, lean_file = entry
                    t0 = time.monotonic()
                    try:
                        probe = batch_ir[lean_file]
                        if probe is None:
                            raise RuntimeError(f"extract_missing_probe:{lean_file.name}")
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
                            retention=eff_retention,
                        )
                        scope_decls = [d.declName for d in probe.declarations]
                        pre_plan = plan_extracted_file_v2(
                            lean_file, probe, cfg, project_cfg, scope_decls=scope_decls
                        )
                        raw_records: list[Any] = []
                        results, skipped, errs = _audit_extracted_file(
                            lean_file,
                            probe,
                            cfg,
                            project_cfg,
                            v2_collector=raw_records,
                            preallocated_targets=pre_plan.targets_by_file.get(lean_file),
                            scope_decls=scope_decls,
                        )
                        report_v2 = None
                        if raw_records:
                            report_v2 = finalize_extracted_file_v2(
                                run_id=f"bench_seed_{idx}_{int(t0 * 1000)}",
                                file_path=lean_file,
                                probe=probe,
                                cfg=cfg,
                                project_cfg=project_cfg,
                                raw_records=raw_records,
                                v1_results=results,
                                v1_errors=errs,
                                policy=resolve_effective_policy("audit", fail_on=flag_threshold),
                                pre_plan=pre_plan,
                                skipped_unchanged_decls=skipped,
                            )
                        return idx, case, results, errs, int((time.monotonic() - t0) * 1000), None, report_v2, str(getattr(probe, "leanVersion", "") or "")
                    except Exception as exc:
                        return idx, case, [], [str(exc)], int((time.monotonic() - t0) * 1000), exc, None, ""

                workers = max(1, min(mode_workers, len(valid_pending)))
                if workers == 1:
                    for entry in valid_pending:
                        _commit_seed_outcome(*_audit_case(entry))
                else:
                    with ThreadPoolExecutor(max_workers=workers) as pool:
                        futs = [pool.submit(_audit_case, entry) for entry in valid_pending]
                        for fut in as_completed(futs):
                            _commit_seed_outcome(*fut.result())

    details = [legacy_by_pair[str(r["pair_key"])] for r in ordered_records if str(r["pair_key"]) in legacy_by_pair]
    total_tokens = sum(
        int(results_by_pair[str(r["pair_key"])].usage.get("total_new_tokens") or 0)
        for r in ordered_records
        if str(r["pair_key"]) in results_by_pair
    )
    canonical_run = build_canonical_bench_run(
        dataset="seed_v0",
        dataset_kind="seed",
        mode=eff_ablation,
        experiment_key=exp_key,
        cases_digest=cases_digest,
        flag_threshold=flag_threshold.value,
        retention=eff_retention,
        ordered_case_records=ordered_records,
        results_by_pair=results_by_pair,
        conflicts=(store.state.conflicts if store and store.state else ()),
        anomalies=([a.to_dict() for a in store.state.anomalies] if store and store.state else ()),
        rejected_reuse=rejected_reuse,
        attempt_history=(store.state.history_by_pair if store and store.state else None),
        experiment_dir=(store.experiment_dir.name if store else None),
    )
    if on_canonical_run is not None:
        on_canonical_run(canonical_run)
    if on_ordered_case_records is not None:
        on_ordered_case_records([dict(r) for r in ordered_records])

    metrics = project_legacy_metrics(
        dataset="seed_v0",
        total=len(cases),
        legacy_rows=details,
        ablation_mode=eff_ablation,
        project_split=split,
        flag_threshold=flag_threshold.value,
        total_tokens=total_tokens,
    )
    canonical_summary = summarize_canonical_run(
        canonical_run,
        ordered_case_records=ordered_records,
        expected_experiment_key=(exp_key or None),
        expected_mode=eff_ablation,
        expected_cases_digest=cases_digest,
        expected_flag_threshold=flag_threshold.value,
        bootstrap_seed=split_seed,
        legacy_metrics=metrics.to_dict(),
    )
    _print_bench_summary(metrics, details, console, canonical_summary=canonical_summary)
    return metrics, details

def _resolve_decl_via_ir(
    formal_dir: Path | None,
    root_decl: str,
    *,
    project: bool = False,
) -> tuple[Path | None, str | None, TargetResolution | None, str | None]:
    """Resolve the unique `.lean` file and canonical `full_name` using real Lean IR."""
    if formal_dir is None or not formal_dir.is_dir():
        return None, None, None, None
    lean_files = sorted(p for p in formal_dir.rglob("*.lean") if ".lake" not in p.parts)
    if not lean_files:
        return None, None, None, None
    if root_decl:
        try:
            if project:
                # Bound header cache memory on large projects. Uniqueness is
                # decided only after inspecting coverage across every chunk.
                batch_ir = {}
                for start in range(0, len(lean_files), 12):
                    batch_ir.update(extract_files_batch(
                        lean_files[start:start + 12], decl_name=root_decl,
                        max_workers=1, timeout_s=PROJECT_TIMEOUT,
                    ))
            else:
                batch_ir = extract_files_batch(lean_files, decl_name=None, timeout_s=180.0)
        except Exception as exc:
            err_msg = f"Failed to extract Lean IR for {formal_dir}: {exc}"
            err_res = TargetResolution(
                request_id="req_bench_0",
                requested_name=root_decl,
                status=TargetResolutionStatus.ERROR,
                reason=err_msg,
            )
            return None, None, err_res, err_msg
        dir_root = formal_dir.resolve()
        coverage = inspect_batch_ir_coverage(lean_files, batch_ir)
        if not coverage.valid_probes:
            err_msg = (
                f"{INCOMPLETE_BATCH_SCOPE}: batch IR extraction returned no valid probe(s) "
                f"for {root_decl!r} ({coverage.describe(dir_root)})"
            )
            err_res = TargetResolution(
                request_id="req_bench_0",
                requested_name=root_decl,
                status=TargetResolutionStatus.ERROR,
                reason=err_msg,
            )
            return None, None, err_res, err_msg
        if not any(p.ok or p.declarations or p.excludedConstants for p in coverage.valid_probes.values()):
            if not coverage.is_complete:
                err_msg = (
                    f"{INCOMPLETE_BATCH_SCOPE}: batch IR extraction failed for all expected "
                    f"file(s) for {root_decl!r} ({coverage.describe(dir_root)})"
                )
                err_res = TargetResolution(
                    request_id="req_bench_0",
                    requested_name=root_decl,
                    status=TargetResolutionStatus.ERROR,
                    reason=err_msg,
                )
                return None, None, err_res, err_msg
            return None, None, None, None
        global_idx = build_target_index_from_probes(
            dir_root,
            coverage.valid_probes,
            project=dir_root.name or "bench",
        )
        resolutions, matched_refs = resolve_targets(
            [root_decl],
            global_idx,
            request_id_prefix="req_bench_",
        )
        res0 = resolutions[0]
        if res0.status == TargetResolutionStatus.RESOLVED and matched_refs:
            if not coverage.is_complete:
                err_msg = (
                    f"{INCOMPLETE_BATCH_SCOPE}: cannot treat {root_decl!r} as uniquely resolved "
                    f"because {len(coverage.incomplete_files)} file(s) lack valid IR "
                    f"({coverage.describe(dir_root)})"
                )
                err_res = TargetResolution(
                    request_id=res0.request_id,
                    requested_name=res0.requested_name,
                    status=TargetResolutionStatus.ERROR,
                    matched_ids=[],
                    candidate_ids=list(res0.matched_ids),
                    reason=err_msg,
                )
                return None, None, err_res, err_msg
            entry = global_idx.entry_for_id(matched_refs[0].target_id)
            if entry is not None and entry.file_path is not None and matched_refs[0].full_name:
                return entry.file_path, matched_refs[0].full_name, res0, None
        if res0.status == TargetResolutionStatus.MISSING and not coverage.is_complete:
            err_msg = (
                f"{INCOMPLETE_BATCH_SCOPE}: target {root_decl!r} was not found in partial IR "
                f"because {len(coverage.incomplete_files)} file(s) lack valid IR "
                f"({coverage.describe(dir_root)})"
            )
            err_res = TargetResolution(
                request_id=res0.request_id,
                requested_name=res0.requested_name,
                status=TargetResolutionStatus.ERROR,
                matched_ids=[],
                candidate_ids=list(res0.candidate_ids),
                reason=err_msg,
            )
            return None, None, err_res, err_msg
        err_msg = res0.reason or f"Target declaration {root_decl!r} ({res0.status.value})"
        return None, None, res0, err_msg
    for lf in lean_files:
        if lf.name == "Main.lean":
            return lf, None, None, None
    return (lean_files[0] if len(lean_files) == 1 else None), None, None, None


def _resolve_decl_lean_file(
    formal_dir: Path | None,
    root_decl: str,
) -> tuple[Path | None, str | None, str | None]:
    """Locate the unique `.lean` file inside `formal_dir` declaring `root_decl`."""
    path, _, res0, err_msg = _resolve_decl_via_ir(formal_dir, root_decl)
    if err_msg is not None and res0 is not None:
        if res0.status == TargetResolutionStatus.ERROR and err_msg.startswith(
            f"{INCOMPLETE_BATCH_SCOPE}: target "
        ):
            # Compatibility wrapper: preserve (None, None, None) for partial-IR misses
            # while `_resolve_decl_via_ir` and `_evaluate_external_benchmark_item` fail closed.
            return None, None, None
        return None, res0.status.value, err_msg
    return path, None, None


def _find_decl_lean_file(formal_dir: Path | None, root_decl: str) -> Path | None:
    """Locate the `.lean` file inside `formal_dir` that declares `root_decl`."""
    path, _, _ = _resolve_decl_lean_file(formal_dir, root_decl)
    return path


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
    project_context: bool = False,
    model: str = "gpt-5.4-mini",
    judge_model: str | None = None,
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    base_url: str | None = None,
    samples: int = 1,
    dealias: bool = True,
    extra_fields: dict[str, Any] | None = None,
    retention: str | None = None,
    case_record: Mapping[str, Any] | None = None,
    experiment_key: str = "",
    return_canonical: bool = False,
) -> Any:
    """Unified official-pipeline evaluator for external benchmark items (`static`, `kernel`, `llm`)."""
    t0 = time.monotonic()
    eff_retention = resolve_retention(retention)
    rec = dict(case_record) if case_record is not None else _case_record_for_item(item, mode=ablation)
    include_ds = bool(extra_fields and "dataset" in extra_fields)
    dataset_val = str((extra_fields or {}).get("dataset") or item.get("dataset") or "")
    source_val = str(item.get("source") or "")
    sensitive: list[str] = [
        str(item.get("informal_spec") or ""),
        informal_spec,
        formal_code,
        formal_sliced,
    ]

    def _finish(c_res: CanonicalCaseResult, l_row: dict[str, Any]) -> Any:
        if return_canonical:
            return l_row, c_res, sensitive
        return l_row

    def _audit_path(path: Path, decl_override: str | None = None):
        cfg = build_benchmark_audit_config(
            ablation=ablation,
            decl_name=decl_override or root_decl or None,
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
            retention=eff_retention,
        )
        if project_context:
            cfg.extract_timeout_s = PROJECT_TIMEOUT
            cfg.use_cache = False
        eff_policy = resolve_effective_policy("audit", fail_on=flag_threshold)
        return audit_v2_with_v1(
            AuditRequest(target=path, config=cfg, mode="audit"),
            policy=eff_policy,
        )

    try:
        if project_context and (not formal_dir or not root_decl):
            raise ValueError("LeanReviewBench project requires a declaration and source directory")
        context = compiled_project(formal_dir, rec) if project_context and formal_dir else nullcontext(formal_dir)
        with context as directory:
            if project_context:
                resolved = _resolve_decl_via_ir(directory, root_decl, project=True)
            else:
                resolved = _resolve_decl_via_ir(directory, root_decl)
            target_file, resolved_decl_name, target_res, file_err_msg = resolved
            if project_context and not file_err_msg and (
                target_file is None or resolved_decl_name != root_decl
            ):
                raise ValueError("LeanReviewBench project did not yield the exact requested declaration")
            if file_err_msg is not None and target_res is not None:
                sensitive.append(file_err_msg)
                c_res = build_canonical_case_result(
                    case_record=rec,
                    requested_mode=ablation,
                    experiment_key=experiment_key,
                    flag_threshold=flag_threshold,
                    retention=eff_retention,
                    elapsed_ms=int((time.monotonic() - t0) * 1000),
                    target_error=True,
                    raw_error=file_err_msg,
                    extra_meta={"target_status": target_res.status.value},
                )
                l_row = project_legacy_row(
                    c_res,
                    source=source_val,
                    dataset=dataset_val,
                    error_detail=file_err_msg,
                    target_resolution=target_res.model_dump(mode="json"),
                    include_dataset_fields=include_ds,
                )
                return _finish(c_res, l_row)

            if target_file is not None:
                report_v2, report = _audit_path(target_file, decl_override=resolved_decl_name)
            else:
                with tempfile.TemporaryDirectory(prefix="lean_faith_bench_") as tmp_dir:
                    tmp_lean = Path(tmp_dir) / "BenchCase.lean"
                    tmp_lean.write_text(formal_code, encoding="utf-8")
                    report_v2, report = _audit_path(tmp_lean)
    except Exception as exc:
        err_s = str(exc)
        sensitive.append(err_s)
        c_res = build_canonical_case_result(
            case_record=rec,
            requested_mode=ablation,
            experiment_key=experiment_key,
            flag_threshold=flag_threshold,
            retention=eff_retention,
            elapsed_ms=int((time.monotonic() - t0) * 1000),
            execution_error=True,
            raw_error=err_s,
        )
        l_row = project_legacy_row(
            c_res,
            source=source_val,
            dataset=dataset_val,
            error_detail=err_s,
            include_dataset_fields=include_ds,
        )
        return _finish(c_res, l_row)

    matched = report.results
    if root_decl and matched:
        _refs = [
            make_declaration_ref(
                project=item.get("project_group") or "bench",
                path=str(Path(r.file_path).name) if r.file_path else "BenchCase.lean",
                snapshot=_canonical_digest({"fp": r.fingerprint or r.decl_name}, namespace="bench_snap"),
                full_name=r.decl_name,
            )
            for r in matched
        ]
        _idx = build_target_index_from_refs(_refs, project=item.get("project_group") or "bench")
        _ress, _mrefs = resolve_targets([root_decl], _idx)
        _r0 = _ress[0]
        if _r0.status != TargetResolutionStatus.RESOLVED or not _mrefs:
            err_s = _r0.reason or f"Target declaration {root_decl!r} ({_r0.status.value})"
            sensitive.append(err_s)
            c_res = build_canonical_case_result(
                case_record=rec,
                requested_mode=ablation,
                experiment_key=experiment_key,
                flag_threshold=flag_threshold,
                retention=eff_retention,
                elapsed_ms=int((time.monotonic() - t0) * 1000),
                target_error=True,
                raw_error=err_s,
                extra_meta={"target_status": _r0.status.value},
            )
            l_row = project_legacy_row(
                c_res,
                source=source_val,
                dataset=dataset_val,
                error_detail=err_s,
                target_resolution=_r0.model_dump(mode="json"),
                include_dataset_fields=include_ds,
            )
            return _finish(c_res, l_row)
        _by_name = {r.decl_name: r for r in matched}
        matched = [_by_name[_mrefs[0].full_name]] if _mrefs[0].full_name in _by_name else []
    elif root_decl and not matched and report.errors:
        _target_err_prefix = f"Requested declaration {root_decl!r} ("
        _target_err = next((e for e in report.errors if _target_err_prefix in e), None)
        if _target_err is not None:
            _status = _safe_target_err_status(_target_err)
            sensitive.append(_target_err)
            c_res = build_canonical_case_result(
                case_record=rec,
                requested_mode=ablation,
                experiment_key=experiment_key,
                flag_threshold=flag_threshold,
                retention=eff_retention,
                elapsed_ms=int((time.monotonic() - t0) * 1000),
                target_error=True,
                raw_error=_target_err,
                extra_meta={"target_status": _status},
            )
            l_row = project_legacy_row(
                c_res,
                source=source_val,
                dataset=dataset_val,
                error_detail=_target_err,
                include_dataset_fields=include_ds,
            )
            return _finish(c_res, l_row)

    if matched:
        sensitive = _collect_decl_sensitive_texts(matched, sensitive)
        all_findings = [f for r in matched for f in r.findings]
        rules_triggered = sorted({f.rule_id for f in all_findings})
        nested_reasons: list[str] = []
        for r in matched:
            for reason in extract_incomplete_reasons(r):
                if reason not in nested_reasons:
                    nested_reasons.append(reason)

        model_used = f"ablation:{ablation}"
        sci_pred = ",".join(rules_triggered) or "NONE"
        missing_ctx: list[str] | None = [] if include_ds else None
        summary = ""
        witness_desc = ""
        if ablation == "llm":
            llm_res = next((r.llm_verdict for r in matched if r.llm_verdict.ran), matched[0].llm_verdict)
            model_used = llm_res.model or model
            sci_pred = llm_res.sci_category or sci_pred
            missing_ctx = list(llm_res.missing_context)
            summary = (llm_res.summary or "")[:360]
            witness_desc = (
                llm_res.diverging_witness.object_description[:300]
                if llm_res.diverging_witness
                else ""
            )

        c_res = build_canonical_case_result(
            case_record=rec,
            requested_mode=ablation,
            experiment_key=experiment_key,
            flag_threshold=flag_threshold,
            retention=eff_retention,
            elapsed_ms=int((time.monotonic() - t0) * 1000),
            report_v2=report_v2,
            report_v1=report,
            matched_results=matched,
            stage_reasons=nested_reasons,
            extra_meta={"model_used": model_used, "sci_pred": sci_pred},
        )
        l_row = project_legacy_row(
            c_res,
            source=source_val,
            dataset=dataset_val,
            model_used=model_used,
            sci_pred=sci_pred,
            missing_context=missing_ctx,
            summary=summary,
            witness=witness_desc,
            include_dataset_fields=include_ds,
        )
        return _finish(c_res, l_row)

    err_msg = "; ".join(report.errors) if report.errors else "No target declarations extracted"
    sensitive.append(err_msg)
    if ablation == "kernel":
        c_res = build_canonical_case_result(
            case_record=rec,
            requested_mode=ablation,
            experiment_key=experiment_key,
            flag_threshold=flag_threshold,
            retention=eff_retention,
            elapsed_ms=int((time.monotonic() - t0) * 1000),
            elab_error_terminal=True,
            raw_error=err_msg,
            extra_meta={"model_used": f"ablation:{ablation}", "sci_pred": "NONE"},
        )
        l_row = project_legacy_row(
            c_res,
            source=source_val,
            dataset=dataset_val,
            error_detail=f"Lean kernel elaboration failed: {err_msg}",
            model_used=f"ablation:{ablation}",
            sci_pred="NONE",
            include_dataset_fields=include_ds,
        )
        return _finish(c_res, l_row)

    fallback_decl = DeclIR(declName=root_decl or item["id"], kind="theorem", prettyType=formal_sliced)
    static_findings = evaluate_static_rules(fallback_decl)

    if ablation == "static":
        rules_triggered = sorted({f.rule_id for f in static_findings})
        sci_pred = ",".join(rules_triggered) or "NONE"
        c_res = build_canonical_case_result(
            case_record=rec,
            requested_mode=ablation,
            experiment_key=experiment_key,
            flag_threshold=flag_threshold,
            retention=eff_retention,
            elapsed_ms=int((time.monotonic() - t0) * 1000),
            findings=static_findings,
            fallback_mode="static_text_fallback",
            stage_reasons=["elab_error", err_msg],
            extra_meta={"model_used": f"ablation:{ablation}", "sci_pred": sci_pred},
        )
        l_row = project_legacy_row(
            c_res,
            source=source_val,
            dataset=dataset_val,
            elab_error_detail=err_msg,
            model_used=f"ablation:{ablation}",
            sci_pred=sci_pred,
            include_dataset_fields=include_ds,
        )
        return _finish(c_res, l_row)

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
            retention=RetentionPolicy(eff_retention),
        )
        all_findings = [*static_findings, *llm_findings]
        if verdict.blind_translation:
            sensitive.append(verdict.blind_translation)
        if verdict.summary:
            sensitive.append(verdict.summary)
        if verdict.suggested_lean_signature:
            sensitive.append(verdict.suggested_lean_signature)
        witness_desc = verdict.diverging_witness.object_description[:300] if verdict.diverging_witness else ""
        if witness_desc:
            sensitive.append(witness_desc)
        sci_pred = verdict.sci_category or (",".join(sorted({f.rule_id for f in all_findings})) or "NONE")
        c_res = build_canonical_case_result(
            case_record=rec,
            requested_mode=ablation,
            experiment_key=experiment_key,
            flag_threshold=flag_threshold,
            retention=eff_retention,
            elapsed_ms=int((time.monotonic() - t0) * 1000),
            findings=all_findings,
            fallback_mode="llm_uncompiled_fallback",
            stage_reasons=["elab_error", err_msg],
            extra_meta={
                "model_used": verdict.model or model,
                "sci_pred": sci_pred,
                "llm_verdict": verdict.verdict,
                "llm_stage_status": verdict.stage_status,
                "prompt_tokens": verdict.prompt_tokens,
                "completion_tokens": verdict.completion_tokens,
                "model_calls": verdict.model_calls,
            },
        )
        l_row = project_legacy_row(
            c_res,
            source=source_val,
            dataset=dataset_val,
            elab_error_detail=err_msg,
            model_used=verdict.model or model,
            sci_pred=sci_pred,
            missing_context=list(verdict.missing_context),
            summary=(verdict.summary or "")[:360],
            witness=witness_desc,
            include_dataset_fields=include_ds,
        )
        return _finish(c_res, l_row)
    except Exception as exc:
        err_s = str(exc)
        sensitive.append(err_s)
        c_res = build_canonical_case_result(
            case_record=rec,
            requested_mode=ablation,
            experiment_key=experiment_key,
            flag_threshold=flag_threshold,
            retention=eff_retention,
            elapsed_ms=int((time.monotonic() - t0) * 1000),
            execution_error=True,
            raw_error=err_s,
            extra_meta={"model_used": model},
        )
        l_row = project_legacy_row(
            c_res,
            source=source_val,
            dataset=dataset_val,
            error_detail=err_s,
            include_dataset_fields=include_ds,
        )
        l_row["execution_mode"] = "llm_uncompiled_error"
        return _finish(c_res, l_row)

def run_mixed_benchmark(
    sample_path: Path,
    total_limit: int | None = None,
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
    ablation: Literal["auto", "static", "kernel", "llm"] = "auto",
    run_llm: bool | None = None,
    split: str = "all",
    dev_ratio: float = 0.3,
    limit_explicit: bool | None = None,
    manifest_dir: Path | None = None,
    retention: str | None = None,
    allow_raw_retention: bool = False,
    toolchain: dict[str, Any] | None = None,
    git_info: dict[str, Any] | None = None,
    lockfile_info: dict[str, Any] | None = None,
    implementation_info: dict[str, Any] | None = None,
    out_path: Path | None = None,
    manifest_modes: list[Literal["static", "kernel", "llm"]] | None = None,
    requested_ablation: str | None = None,
    checkpoint_path: Path | None = None,
    retry_statuses: Sequence[str] = (),
    retry_failed: bool = False,
    on_canonical_run: Callable[[CanonicalBenchRun], None] | None = None,
    on_ordered_case_records: Callable[[list[dict[str, Any]]], None] | None = None,
    console: Console | None = None,
    repo_dir: Path | None = None,
    workers: int = 4,
) -> tuple[BenchMetrics | None, list[dict[str, Any]]]:
    """Prepare and (optionally) evaluate `lean-faith` on the mixed LeanReviewBench + FormalRx sample."""
    console = console or Console()
    resolved_modes, llm_pref_label = resolve_bench_modes(ablation, run_llm)
    eff_ablation: Literal["static", "kernel", "llm"] = resolved_modes[0]
    eff_limit, eff_limit_explicit = resolve_effective_limit("mixed", total_limit)
    if limit_explicit is not None:
        eff_limit_explicit = bool(limit_explicit)
    assert eff_limit is not None
    eff_retention = resolve_retention(retention, allow_raw_retention=allow_raw_retention)
    eff_retry = _resolve_retry_statuses(retry_statuses, retry_failed)

    eff_manifest_dir = (
        manifest_dir
        if manifest_dir is not None
        else (
            default_manifest_dir("mixed", out_path=out_path, sample_path=sample_path)
            if prepare_only
            else None
        )
    )
    if eff_manifest_dir is not None:
        preflight_manifest_targets(
            eff_manifest_dir,
            out_path=out_path,
            source_paths=(sample_path,),
            dataset_kind="mixed",
        )

    was_refreshed = False
    if force_refresh or not sample_path.exists():
        items = prepare_mixed_sample(sample_path, total_limit=eff_limit, seed=seed, console=console)
        was_refreshed = True
    else:
        items = json.loads(sample_path.read_text(encoding="utf-8"))

    if repo_dir is not None:
        items = [bind_project(it, repo_dir) for it in items]
    elif any(
        str(it.get("source")).startswith(LRB_PREFIX)
        and str(it.get("formal_code")).lstrip().startswith("-- TARGET DECLARATION UNDER REVIEW:")
        and not it.get("formal_dir")
        for it in items
    ):
        raise ValueError("LeanReviewBench review snippets require --repo-dir pointing to a trusted checkout")
    tc = toolchain if toolchain is not None else collect_toolchain_info()

    project_bound = repo_dir is not None and any(
        str(it.get("source")).startswith(LRB_PREFIX) for it in items
    )

    def _mixed_slices(it: dict[str, Any]) -> tuple[str, str]:
        rd = str(it.get("decl_root") or "")
        inf_s = _slice_informal_spec(str(it.get("informal_spec") or ""), rd, max_chars=8000)
        frm_s = _slice_formal_around_decl(str(it.get("formal_code") or ""), rd, max_chars=14500)
        return inf_s, frm_s

    subset, selection_meta = prepare_benchmark_cases(
        items,
        split=split,
        dev_ratio=dev_ratio,
        seed=seed,
        limit=eff_limit,
        toolchain_digest=tc["digest"],
        slice_fn=_mixed_slices,
    )

    manifest_obj: dict[str, Any] | None = None
    case_records: list[dict[str, Any]] = []
    if (
        eff_manifest_dir is not None
        or checkpoint_path is not None
        or on_canonical_run is not None
        or on_ordered_case_records is not None
    ):
        src_meta = describe_sample_source(
            sample_path,
            items,
            effective_limit=eff_limit,
            was_refreshed=was_refreshed,
            limit_explicit=eff_limit_explicit,
        )
        manifest_obj, case_records = build_bench_manifest(
            dataset=f"mixed({sample_path.name})",
            dataset_kind="mixed",
            source_meta=src_meta,
            selection_meta=selection_meta,
            modes=list(manifest_modes) if manifest_modes else resolved_modes,
            requested_ablation=requested_ablation or str(ablation).lower(),
            llm_preference=llm_pref_label,
            prepare_only=prepare_only,
            requested_limit=total_limit,
            limit_explicit=eff_limit_explicit,
            effective_limit=eff_limit,
            flag_threshold=flag_threshold,
            model=model,
            judge_model=judge_model,
            escalate_model=escalate_model,
            provider=provider,
            judge_provider=judge_provider,
            base_url=base_url,
            samples=samples,
            dealias=dealias,
            workers=None,
            requested_workers=workers,
            extra_config={"project_extract_timeout_s": PROJECT_TIMEOUT} if project_bound else None,
            timeout_s=180.0,
            retention=eff_retention,
            allow_raw_retention=allow_raw_retention,
            toolchain=tc,
            git_info=git_info if git_info is not None else collect_git_info(),
            lockfile_info=lockfile_info if lockfile_info is not None else collect_lockfile_info(),
            implementation_info=(
                implementation_info if implementation_info is not None else collect_implementation_info()
            ),
        )
        if eff_manifest_dir is not None:
            written_manifest, written_cases = write_bench_manifest(
                eff_manifest_dir,
                manifest_obj,
                case_records,
                out_path=out_path,
                source_paths=(sample_path,),
            )
            if prepare_only:
                console.print(f"Prepared manifest: {written_manifest}")
                console.print(f"Prepared cases: {written_cases}")

    if prepare_only:
        return None, subset

    if manifest_obj is not None:
        exp_key = str(manifest_obj["experiments"][eff_ablation]["experiment_key"])
        cases_digest = manifest_obj.get("cases_digest")
        impl_identity = (manifest_obj.get("implementation") or {}).get("identity_digest")
        case_records_by_pair = {str(r["pair_key"]): dict(r) for r in case_records}
        ordered_records = case_records
        mode_workers = int(read_mode_budget(manifest_obj, eff_ablation).get("workers") or 1)
    else:
        exp_key = ""
        cases_digest = None
        impl_identity = None
        ordered_records = [_case_record_for_item(it, mode=eff_ablation, fallback_idx=i) for i, it in enumerate(subset)]
        case_records_by_pair = {str(r["pair_key"]): r for r in ordered_records}
        mode_workers = resolve_mode_workers("mixed", eff_ablation, len(subset), requested_workers=workers)

    store: ExperimentAttemptStore | None = None
    if checkpoint_path is not None:
        store = ExperimentAttemptStore(
            checkpoint_path,
            mode=eff_ablation,
            experiment_key=exp_key,
            dataset=f"mixed({sample_path.name})",
            dataset_kind="mixed",
            cases_digest=cases_digest,
            retention=eff_retention,
            flag_threshold=flag_threshold.value,
        )
        store.initialize()

    pending, results_by_pair, legacy_by_pair, rejected_reuse = _plan_cases_with_store(
        items=subset,
        case_records_by_pair=case_records_by_pair,
        store=store,
        mode=eff_ablation,
        experiment_key=exp_key,
        retry_statuses=eff_retry,
        toolchain_digest=tc["digest"],
        impl_identity=impl_identity,
        slice_fn=_mixed_slices,
    )

    from concurrent.futures import ThreadPoolExecutor, as_completed

    def _eval_one(item: dict[str, Any]) -> tuple[str, dict[str, Any], CanonicalCaseResult]:
        t0 = time.monotonic()
        base_rec = _case_record_for_item(item, mode=eff_ablation)
        pk = str(base_rec["pair_key"])
        rec = case_records_by_pair.get(pk, base_rec)
        try:
            label_val = item.get("label")
            if label_val not in ("aligned", "misformalized"):
                raise ValueError("invalid_or_missing_label")
            formal_dir_raw = item.get("formal_dir")
            has_formal_dir = bool(formal_dir_raw and Path(str(formal_dir_raw)).is_dir())
            formal_code_raw = item.get("formal_code")
            if not has_formal_dir and (not isinstance(formal_code_raw, str) or not formal_code_raw.strip()):
                raise ValueError("missing_required_field:formal_code")
            formal_code = formal_code_raw if isinstance(formal_code_raw, str) else ""
            root_decl = str(item.get("decl_root") or "")
            informal_sliced, formal_sliced = _mixed_slices(item)
            gold_mis = label_val == "misformalized"
            err_cat = str(item.get("sci_gold") or item.get("dataset") or ("misaligned" if gold_mis else "aligned"))
            l_row, c_res, sensitive = _evaluate_external_benchmark_item(
                item=item,
                ablation=eff_ablation,
                flag_threshold=flag_threshold,
                root_decl=root_decl,
                informal_spec=informal_sliced,
                formal_code=formal_code,
                formal_sliced=formal_sliced,
                err_cat=err_cat,
                fallback_file_path=sample_path,
                formal_dir=Path(str(formal_dir_raw)) if formal_dir_raw else None,
                project_context=repo_dir is not None and str(item.get("source")).startswith(LRB_PREFIX),
                model=model,
                judge_model=judge_model,
                escalate_model=escalate_model,
                provider=provider,
                judge_provider=judge_provider,
                base_url=base_url,
                samples=samples,
                dealias=dealias,
                retention=eff_retention,
                case_record=rec,
                experiment_key=exp_key,
                return_canonical=True,
            )
        except Exception as exc:
            err_s = str(exc)
            sensitive = [err_s, str(item.get("informal_spec") or ""), str(item.get("formal_code") or "")]
            c_res = build_canonical_case_result(
                case_record=rec,
                requested_mode=eff_ablation,
                experiment_key=exp_key,
                flag_threshold=flag_threshold,
                retention=eff_retention,
                elapsed_ms=int((time.monotonic() - t0) * 1000),
                execution_error=True,
                raw_error=err_s,
            )
            l_row = project_legacy_row(
                c_res,
                source=str(item.get("source") or ""),
                dataset=str(item.get("dataset") or ""),
                error_detail=err_s,
            )
        if store is not None:
            store.commit_attempt(c_res, sensitive_texts=sensitive)
        return pk, l_row, c_res

    if pending:
        workers = max(1, min(mode_workers, len(pending)))
        if workers == 1:
            for item in pending:
                pk, l_row, c_res = _eval_one(item)
                results_by_pair[pk] = c_res
                legacy_by_pair[pk] = l_row
        else:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futs = [pool.submit(_eval_one, item) for item in pending]
                for fut in as_completed(futs):
                    pk, l_row, c_res = fut.result()
                    results_by_pair[pk] = c_res
                    legacy_by_pair[pk] = l_row

    details = [legacy_by_pair[str(r["pair_key"])] for r in ordered_records if str(r["pair_key"]) in legacy_by_pair]
    total_tokens = sum(
        int(results_by_pair[str(r["pair_key"])].usage.get("total_new_tokens") or 0)
        for r in ordered_records
        if str(r["pair_key"]) in results_by_pair
    )
    canonical_run = build_canonical_bench_run(
        dataset=f"mixed({sample_path.name})",
        dataset_kind="mixed",
        mode=eff_ablation,
        experiment_key=exp_key,
        cases_digest=cases_digest,
        flag_threshold=flag_threshold.value,
        retention=eff_retention,
        ordered_case_records=ordered_records,
        results_by_pair=results_by_pair,
        conflicts=(store.state.conflicts if store and store.state else ()),
        anomalies=([a.to_dict() for a in store.state.anomalies] if store and store.state else ()),
        rejected_reuse=rejected_reuse,
        attempt_history=(store.state.history_by_pair if store and store.state else None),
        experiment_dir=(store.experiment_dir.name if store else None),
    )
    if on_canonical_run is not None:
        on_canonical_run(canonical_run)
    if on_ordered_case_records is not None:
        on_ordered_case_records([dict(r) for r in ordered_records])

    metrics = project_legacy_metrics(
        dataset=f"mixed({sample_path.name})",
        total=len(subset),
        legacy_rows=details,
        ablation_mode=eff_ablation,
        project_split=split,
        flag_threshold=flag_threshold.value,
        total_tokens=total_tokens,
    )
    canonical_summary = summarize_canonical_run(
        canonical_run,
        ordered_case_records=ordered_records,
        expected_experiment_key=(exp_key or None),
        expected_mode=eff_ablation,
        expected_cases_digest=cases_digest,
        expected_flag_threshold=flag_threshold.value,
        bootstrap_seed=seed,
        legacy_metrics=metrics.to_dict(),
    )
    _print_bench_summary(metrics, details, console, canonical_summary=canonical_summary)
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
    ablation: Literal["auto", "static", "kernel", "llm"] = "auto",
    run_llm: bool | None = None,
    split: str = "all",
    dev_ratio: float = 0.3,
    split_seed: int = 42,
    limit_explicit: bool | None = None,
    prepare_only: bool = False,
    manifest_dir: Path | None = None,
    retention: str | None = None,
    allow_raw_retention: bool = False,
    toolchain: dict[str, Any] | None = None,
    git_info: dict[str, Any] | None = None,
    lockfile_info: dict[str, Any] | None = None,
    implementation_info: dict[str, Any] | None = None,
    out_path: Path | None = None,
    manifest_modes: list[Literal["static", "kernel", "llm"]] | None = None,
    requested_ablation: str | None = None,
    retry_statuses: Sequence[str] = (),
    retry_failed: bool = False,
    on_canonical_run: Callable[[CanonicalBenchRun], None] | None = None,
    on_ordered_case_records: Callable[[list[dict[str, Any]]], None] | None = None,
    console: Console | None = None,
) -> tuple[BenchMetrics | None, list[dict[str, Any]]]:
    """Run Layer 3 (+ Lean Compass review cone + L3b) across ALL 197 real projects in LeanReviewBench.

    Supports isolated D2 checkpoint/resume (`checkpoint_path`) so interrupted runs recover safely
    without mixing modes, experiments, or corrupt/orphan artifacts.
    """
    import csv
    import threading
    from concurrent.futures import ThreadPoolExecutor

    console = console or Console()
    resolved_modes, llm_pref_label = resolve_bench_modes(ablation, run_llm)
    eff_ablation: Literal["static", "kernel", "llm"] = resolved_modes[0]
    eff_limit, eff_limit_explicit = resolve_effective_limit("leanreviewbench", limit)
    if limit_explicit is not None:
        eff_limit_explicit = bool(limit_explicit)
    eff_retention = resolve_retention(retention, allow_raw_retention=allow_raw_retention)
    eff_retry = _resolve_retry_statuses(retry_statuses, retry_failed)

    eff_manifest_dir = (
        manifest_dir
        if manifest_dir is not None
        else (default_manifest_dir("leanreviewbench", out_path=out_path) if prepare_only else None)
    )
    if eff_manifest_dir is not None:
        preflight_manifest_targets(
            eff_manifest_dir,
            out_path=out_path,
            source_paths=(repo_dir,),
            dataset_kind="leanreviewbench",
        )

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
                        "project_group": ds_dir.name,
                        "error_category": err_cat,
                        "decl_root": root_decl,
                        "label": label,
                        "informal_spec": informal_text,
                        "formal_code": closure_code,
                        "formal_dir": str(formal_dir) if formal_dir.is_dir() else "",
                    }
                )

    # Older LRB exports have no project.json. Keep the original path for
    # those inputs, and require a validated binding for packaged projects.
    bound_sources = set()
    for i, item in enumerate(items):
        if item.get("formal_dir") and (Path(item["formal_dir"]).parent / "project.json").is_file():
            items[i] = bind_project(item, repo_dir)
            bound_sources.add(item["source"])
    project_bound = bool(bound_sources)
    all_items = items
    tc = toolchain if toolchain is not None else collect_toolchain_info()

    def _lrb_slices(it: dict[str, Any]) -> tuple[str, str]:
        rd = str(it.get("decl_root") or "")
        return str(it.get("informal_spec") or ""), _slice_formal_around_decl(
            str(it.get("formal_code") or ""), rd, max_chars=14500
        )

    items, selection_meta = prepare_benchmark_cases(
        all_items,
        split=split,
        dev_ratio=dev_ratio,
        seed=split_seed,
        limit=eff_limit,
        toolchain_digest=tc["digest"],
        slice_fn=_lrb_slices,
    )

    manifest_obj: dict[str, Any] | None = None
    case_records: list[dict[str, Any]] = []
    if (
        eff_manifest_dir is not None
        or checkpoint_path is not None
        or on_canonical_run is not None
        or on_ordered_case_records is not None
    ):
        from lean_faith.audit_result import canonical_digest

        src_meta = {
            "dataset_kind": "leanreviewbench",
            "source_kind": "local_clone",
            "entry_count": len(all_items),
            "is_subsample": False,
            "snapshot_digest": canonical_digest(
                sorted(
                    (
                        str(it.get("project_group") or ""),
                        str(it.get("id") or ""),
                        str(it.get("decl_root") or ""),
                    )
                    for it in all_items
                ),
                namespace="bench_lrb_source",
            ),
            "note": None,
        }
        manifest_obj, case_records = build_bench_manifest(
            dataset=f"LeanReviewBench({len(items)})",
            dataset_kind="leanreviewbench",
            source_meta=src_meta,
            selection_meta=selection_meta,
            modes=list(manifest_modes) if manifest_modes else resolved_modes,
            requested_ablation=requested_ablation or str(ablation).lower(),
            llm_preference=llm_pref_label,
            prepare_only=prepare_only,
            requested_limit=limit,
            limit_explicit=eff_limit_explicit,
            effective_limit=eff_limit,
            flag_threshold=flag_threshold,
            model=model,
            judge_model=judge_model,
            escalate_model=escalate_model,
            provider=provider,
            judge_provider=judge_provider,
            base_url=base_url,
            samples=samples,
            dealias=dealias,
            workers=None,
            requested_workers=workers,
            extra_config={"project_extract_timeout_s": PROJECT_TIMEOUT} if project_bound else None,
            timeout_s=180.0,
            retention=eff_retention,
            allow_raw_retention=allow_raw_retention,
            toolchain=tc,
            git_info=git_info if git_info is not None else collect_git_info(),
            lockfile_info=lockfile_info if lockfile_info is not None else collect_lockfile_info(),
            implementation_info=(
                implementation_info if implementation_info is not None else collect_implementation_info()
            ),
        )
        if eff_manifest_dir is not None:
            written_manifest, written_cases = write_bench_manifest(
                eff_manifest_dir,
                manifest_obj,
                case_records,
                out_path=out_path,
                source_paths=(repo_dir,),
            )
            if prepare_only:
                console.print(f"Prepared manifest: {written_manifest}")
                console.print(f"Prepared cases: {written_cases}")

    if prepare_only:
        return None, items

    if manifest_obj is not None:
        exp_key = str(manifest_obj["experiments"][eff_ablation]["experiment_key"])
        cases_digest = manifest_obj.get("cases_digest")
        impl_identity = (manifest_obj.get("implementation") or {}).get("identity_digest")
        case_records_by_pair = {str(r["pair_key"]): dict(r) for r in case_records}
        ordered_records = case_records
        mode_workers = int(read_mode_budget(manifest_obj, eff_ablation).get("workers") or 1)
    else:
        exp_key = ""
        cases_digest = None
        impl_identity = None
        ordered_records = [_case_record_for_item(it, mode=eff_ablation, fallback_idx=i) for i, it in enumerate(items)]
        case_records_by_pair = {str(r["pair_key"]): r for r in ordered_records}
        mode_workers = resolve_mode_workers("leanreviewbench", eff_ablation, len(items), requested_workers=workers)

    store: ExperimentAttemptStore | None = None
    if checkpoint_path is not None:
        store = ExperimentAttemptStore(
            checkpoint_path,
            mode=eff_ablation,
            experiment_key=exp_key,
            dataset=f"LeanReviewBench({len(items)})",
            dataset_kind="leanreviewbench",
            cases_digest=cases_digest,
            retention=eff_retention,
            flag_threshold=flag_threshold.value,
        )
        store.initialize()
        if store.recompute_reasons:
            console.print(
                f"[yellow]Checkpoint notice:[/yellow] {'; '.join(store.recompute_reasons)}"
            )

    pending, results_by_pair, legacy_by_pair, rejected_reuse = _plan_cases_with_store(
        items=items,
        case_records_by_pair=case_records_by_pair,
        store=store,
        mode=eff_ablation,
        experiment_key=exp_key,
        retry_statuses=eff_retry,
        toolchain_digest=tc["digest"],
        impl_identity=impl_identity,
        slice_fn=_lrb_slices,
    )

    console.print(
        f"[bold]LeanReviewBench Full Suite[/bold]: {len(items)} total cases "
        f"({len(results_by_pair)} resumed from checkpoint, {len(pending)} pending)"
    )

    progress_lock = threading.Lock()
    completed_count = len(results_by_pair)

    from concurrent.futures import as_completed as _lrb_as_completed

    def _eval_one(item: dict[str, Any]) -> tuple[str, dict[str, Any], CanonicalCaseResult]:
        nonlocal completed_count
        t0 = time.monotonic()
        base_rec = _case_record_for_item(item, mode=eff_ablation)
        pk = str(base_rec["pair_key"])
        rec = case_records_by_pair.get(pk, base_rec)
        try:
            label_val = item.get("label")
            if label_val not in ("aligned", "misformalized"):
                raise ValueError("invalid_or_missing_label")
            ds_val = str(item.get("dataset") or "")
            formal_dir_raw = item.get("formal_dir")
            has_formal_dir = bool(formal_dir_raw and Path(str(formal_dir_raw)).is_dir())
            formal_code_raw = item.get("formal_code")
            if not has_formal_dir and (not isinstance(formal_code_raw, str) or not formal_code_raw.strip()):
                raise ValueError("missing_required_field:formal_code")
            formal_code = formal_code_raw if isinstance(formal_code_raw, str) else ""
            informal_spec_val = str(item.get("informal_spec") or "")
            root_decl = str(item.get("decl_root") or "")
            formal_sliced = _slice_formal_around_decl(formal_code, root_decl, max_chars=14500)
            l_row, c_res, sensitive = _evaluate_external_benchmark_item(
                item=item,
                ablation=eff_ablation,
                flag_threshold=flag_threshold,
                root_decl=root_decl,
                informal_spec=informal_spec_val,
                formal_code=formal_code,
                formal_sliced=formal_sliced,
                err_cat=str(item.get("error_category") or ds_val),
                fallback_file_path=repo_dir,
                project_context=item.get("source") in bound_sources,
                formal_dir=Path(str(formal_dir_raw)) if formal_dir_raw else None,
                model=model,
                judge_model=judge_model,
                escalate_model=escalate_model,
                provider=provider,
                judge_provider=judge_provider,
                base_url=base_url,
                samples=samples,
                dealias=dealias,
                extra_fields={
                    "dataset": ds_val,
                    "project_group": item.get("project_group", ds_val),
                    "missing_context": [],
                },
                retention=eff_retention,
                case_record=rec,
                experiment_key=exp_key,
                return_canonical=True,
            )
        except Exception as exc:
            err_s = str(exc)
            sensitive = [err_s, str(item.get("informal_spec") or ""), str(item.get("formal_code") or "")]
            c_res = build_canonical_case_result(
                case_record=rec,
                requested_mode=eff_ablation,
                experiment_key=exp_key,
                flag_threshold=flag_threshold,
                retention=eff_retention,
                elapsed_ms=int((time.monotonic() - t0) * 1000),
                execution_error=True,
                raw_error=err_s,
            )
            l_row = project_legacy_row(
                c_res,
                source=str(item.get("source") or ""),
                dataset=str(item.get("dataset") or ""),
                error_detail=err_s,
                include_dataset_fields=True,
            )
        if store is not None:
            store.commit_attempt(c_res, sensitive_texts=sensitive)
        with progress_lock:
            completed_count += 1
            if completed_count % 10 == 0 or completed_count == len(items):
                console.print(
                    f"  [dim]Progress: {completed_count}/{len(items)} "
                    f"(latest: {l_row['id']} -> {l_row.get('outcome', c_res.terminal_status.upper())})[/dim]"
                )
        return pk, l_row, c_res

    if pending:
        workers = max(1, min(mode_workers, len(pending)))
        if workers == 1:
            for item in pending:
                pk, l_row, c_res = _eval_one(item)
                results_by_pair[pk] = c_res
                legacy_by_pair[pk] = l_row
        else:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futs = [pool.submit(_eval_one, item) for item in pending]
                for fut in _lrb_as_completed(futs):
                    pk, l_row, c_res = fut.result()
                    results_by_pair[pk] = c_res
                    legacy_by_pair[pk] = l_row

    details = [legacy_by_pair[str(r["pair_key"])] for r in ordered_records if str(r["pair_key"]) in legacy_by_pair]
    total_tokens = sum(
        int(results_by_pair[str(r["pair_key"])].usage.get("total_new_tokens") or 0)
        for r in ordered_records
        if str(r["pair_key"]) in results_by_pair
    )
    canonical_run = build_canonical_bench_run(
        dataset=f"LeanReviewBench({len(items)})",
        dataset_kind="leanreviewbench",
        mode=eff_ablation,
        experiment_key=exp_key,
        cases_digest=cases_digest,
        flag_threshold=flag_threshold.value,
        retention=eff_retention,
        ordered_case_records=ordered_records,
        results_by_pair=results_by_pair,
        conflicts=(store.state.conflicts if store and store.state else ()),
        anomalies=([a.to_dict() for a in store.state.anomalies] if store and store.state else ()),
        rejected_reuse=rejected_reuse,
        attempt_history=(store.state.history_by_pair if store and store.state else None),
        experiment_dir=(store.experiment_dir.name if store else None),
    )
    if on_canonical_run is not None:
        on_canonical_run(canonical_run)
    if on_ordered_case_records is not None:
        on_ordered_case_records([dict(r) for r in ordered_records])

    metrics = project_legacy_metrics(
        dataset=f"LeanReviewBench({len(items)})",
        total=len(items),
        legacy_rows=details,
        ablation_mode=eff_ablation,
        project_split=split,
        flag_threshold=flag_threshold.value,
        total_tokens=total_tokens,
    )
    canonical_summary = summarize_canonical_run(
        canonical_run,
        ordered_case_records=ordered_records,
        expected_experiment_key=(exp_key or None),
        expected_mode=eff_ablation,
        expected_cases_digest=cases_digest,
        expected_flag_threshold=flag_threshold.value,
        bootstrap_seed=split_seed,
        legacy_metrics=metrics.to_dict(),
    )
    _print_bench_summary(metrics, details, console, canonical_summary=canonical_summary)
    return metrics, details
