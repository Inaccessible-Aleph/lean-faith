"""End-to-end 4-layer audit orchestrator with batch extraction, config/suppressions,
declaration-level git diff + automatic BASE-vs-HEAD equivalence checking, and external gates.
"""

from __future__ import annotations

import contextlib
import subprocess
import tempfile
import threading
from dataclasses import dataclass
from pathlib import Path

from lean_faith.cache import VerdictCache
from lean_faith.config import (
    FileSuppressions,
    ProjectConfig,
    load_project_config,
    parse_inline_suppressions,
)
from lean_faith.dep_slicer import (
    DeclBlock,
    extract_review_cone_from_blocks,
    parse_project_blocks,
    parse_single_file_blocks,
)
from lean_faith.dynamic_probes import run_dynamic_probes_batch
from lean_faith.ecosystem import run_axiom_audit_gate, run_comparator_gate, run_safeverify_gate
from lean_faith.equiv import check_statement_equivalence
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DeclIR,
    DynamicProbeSummary,
    EquivalenceResult,
    Finding,
    LLMVerdict,
    ProbeOutput,
    ReviewConeSummary,
    SCIDimension,
    Severity,
    compute_fingerprint,
)
from lean_faith.lean_runner import extract_file_ir, extract_files_batch, find_lake_root
from lean_faith.llm_auditor import run_llm_audit
from lean_faith.spec_resolver import resolve_spec, resolve_spec_with_blueprint
from lean_faith.static_rules import evaluate_static_rules


@dataclass
class AuditConfig:
    decl_name: str | None = None
    roots: list[str] | None = None
    spec_path: Path | None = None
    inline_spec: str | None = None
    config_path: Path | None = None
    run_probes: bool = True
    enable_plausible: bool = True
    run_llm: bool = False
    model: str = "gpt-5.4-mini"
    judge_model: str | None = None
    escalate_model: str | None = None
    provider: str | None = None
    judge_provider: str | None = None
    base_url: str | None = None
    dealias: bool = True
    verify_witness: bool = False
    suggest_fix: bool = False
    numeric_check: bool = True
    samples: int = 1
    use_cache: bool = True
    cache_dir: Path | None = None
    with_axiom_audit: bool = False
    safeverify_spec: Path | None = None
    comparator_config: Path | None = None
    comparator_paranoid: bool = False
    check_diff_equiv: bool = True
    probe_timeout_s: float | None = None
    probe_chunk_size: int | None = None
    probe_total_timeout_s: float | None = None
    extract_timeout_s: float = 90.0


def apply_config_and_suppressions(
    decl_name: str,
    findings: list[Finding],
    project_cfg: ProjectConfig,
    file_sup: FileSuppressions,
) -> tuple[list[Finding], list[str]]:
    """Apply `lean-faith.toml` rule overrides and inline `-- lean-faith: ignore` suppressions."""
    kept: list[Finding] = []
    suppressed: list[str] = []

    for f in findings:
        rid = f.rule_id.upper()
        if rid in project_cfg.disabled_rules or file_sup.is_suppressed(decl_name, rid):
            suppressed.append(rid)
            continue
        if rid in project_cfg.severity_overrides:
            f = f.model_copy(update={"severity": project_cfg.severity_overrides[rid]})
        kept.append(f)

    return kept, sorted(set(suppressed))


def _compute_project_review_cone(
    file_path: Path,
    decl_name: str,
    block_cache: dict[Path, list[DeclBlock]],
    cache_lock: threading.Lock | None = None,
) -> ReviewConeSummary | None:
    """Compute Lean Compass asymmetric review cone using a per-run parsed block cache.

    When inside a Lake project (`lakefile.toml`/`lakefile.lean`), scans the project tree;
    for standalone `.lean` files outside any Lake project, parses only `file_path` itself
    so arbitrary directories (e.g. `/tmp`, `Desktop`, `benchmarks/seed_cases`) are never crawled.
    """
    resolved = file_path.resolve()
    lake_root = find_lake_root(resolved)
    cache_key = lake_root if lake_root is not None else resolved

    blocks: list[DeclBlock] | None
    if cache_lock is not None:
        with cache_lock:
            blocks = block_cache.get(cache_key)
    else:
        blocks = block_cache.get(cache_key)

    if blocks is None:
        parsed = (
            parse_project_blocks(lake_root, lake_root)
            if lake_root is not None
            else parse_single_file_blocks(resolved)
        )
        if cache_lock is not None:
            with cache_lock:
                blocks = block_cache.setdefault(cache_key, parsed)
        else:
            block_cache[cache_key] = parsed
            blocks = parsed

    if not blocks:
        return None
    _, summary = extract_review_cone_from_blocks(blocks, decl_name)
    return summary


def _audit_extracted_file(
    file_path: Path,
    probe: ProbeOutput,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    cache: VerdictCache | None = None,
    base_fingerprints: dict[str, str] | None = None,
    base_types: dict[str, str] | None = None,
    block_cache: dict[Path, list[DeclBlock]] | None = None,
    block_cache_lock: threading.Lock | None = None,
) -> tuple[list[DeclAuditResult], int, list[str]]:
    """Run Layers 1 -> 2 (batched) -> Diff Equiv -> Suppressions -> 3 on already-extracted IR."""
    errors: list[str] = []
    if not probe.ok and not probe.declarations:
        errors.append(probe.error or f"Failed to elaborate {file_path}")
        return [], 0, errors
    if probe.error:
        errors.append(probe.error)

    source_text = file_path.read_text(encoding="utf-8", errors="replace")
    file_sup = parse_inline_suppressions(source_text)

    active_decls: list[tuple[DeclIR, str | None, str | None, str | None, str]] = []
    skipped_unchanged = 0
    for decl in probe.declarations:
        spec_text, spec_source, bp_node_id = resolve_spec_with_blueprint(
            decl=decl,
            file_path=file_path,
            explicit_spec_path=cfg.spec_path,
            inline_spec_text=cfg.inline_spec,
        )
        fp = compute_fingerprint(decl, spec_text=spec_text)
        if base_fingerprints is not None and base_fingerprints.get(decl.declName) == fp:
            skipped_unchanged += 1
            continue
        active_decls.append((decl, spec_text, spec_source, bp_node_id, fp))

    if not active_decls:
        return [], skipped_unchanged, errors

    probe_timeout = cfg.probe_timeout_s if cfg.probe_timeout_s is not None else project_cfg.probe_timeout_s
    probe_chunk_size = cfg.probe_chunk_size if cfg.probe_chunk_size is not None else project_cfg.probe_chunk_size
    probe_total_timeout = (
        cfg.probe_total_timeout_s
        if cfg.probe_total_timeout_s is not None
        else project_cfg.probe_total_timeout_s
    )
    plausible_on = cfg.enable_plausible and project_cfg.enable_plausible
    if cfg.run_probes:
        batch_probes = run_dynamic_probes_batch(
            file_path=file_path,
            decls=[d for d, _, _, _, _ in active_decls],
            timeout_s=probe_timeout,
            enable_plausible=plausible_on,
            chunk_size=probe_chunk_size,
            total_timeout_s=probe_total_timeout,
        )
    else:
        batch_probes = {
            d.declName: (DynamicProbeSummary(ran=False, probe_status="skipped"), [])
            for d, _, _, _, _ in active_decls
        }

    local_block_cache = block_cache if block_cache is not None else {}
    results: list[DeclAuditResult] = []
    for decl, spec_text, spec_source, bp_node_id, fp in active_decls:
        lifecycle = "pre-proof" if decl.usesSorry else "post-proof"
        findings: list[Finding] = []
        findings.extend(
            evaluate_static_rules(
                decl,
                custom_junk_rules=project_cfg.custom_junk_rules,
                defer_nat_sub_to_probes=cfg.run_probes,
            )
        )
        probe_summary, probe_findings = batch_probes[decl.declName]
        findings.extend(probe_findings)
        review_cone = _compute_project_review_cone(
            file_path=file_path,
            decl_name=decl.declName,
            block_cache=local_block_cache,
            cache_lock=block_cache_lock,
        )

        # Automatic BASE-vs-HEAD semantic equivalence check on modified declarations
        diff_eq: EquivalenceResult | None = None
        if cfg.check_diff_equiv and base_types and decl.declName in base_types:
            diff_eq = check_statement_equivalence(
                candidate_prop=decl.probeType or decl.prettyType,
                reference_prop=base_types[decl.declName],
                context_file=file_path,
                timeout_s=probe_timeout,
            )
            if diff_eq.relation == "WEAKER":
                findings.append(
                    Finding(
                        rule_id="LSG207",
                        layer="L2-probe",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-StatementWeakenedInPR",
                        title="Modified theorem statement is strictly WEAKER than base branch",
                        detail=(
                            "Lean 4 proved `Base → Head` but NOT `Head → Base`. Verify that the "
                            "statement was not weakened to make the proof easier."
                        ),
                        evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                        machine_verified=True,
                    )
                )
            elif diff_eq.relation == "SEPARATED":
                findings.append(
                    Finding(
                        rule_id="LSG207",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-StatementDivergedInPR",
                        title="Modified theorem statement is provably NON-EQUIVALENT to base branch",
                        detail=(
                            "Lean 4 kernel proved `¬ (Head ↔ Base)`. This PR alters the "
                            "mathematical meaning of an existing theorem."
                        ),
                        evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                        machine_verified=True,
                    )
                )

        # Layer 3: Two-call blind back-translation + FormalRx-CC witness judge
        llm_verdict = LLMVerdict(ran=False)
        if cfg.run_llm:
            cached_verdict = cache.get(fp) if (cache and cfg.use_cache) else None
            if cached_verdict is not None:
                llm_verdict = cached_verdict
            else:
                llm_verdict, llm_findings = run_llm_audit(
                    decl=decl,
                    file_path=file_path,
                    spec_text=spec_text,
                    prior_findings=findings,
                    model=cfg.model,
                    judge_model=cfg.judge_model,
                    escalate_model=cfg.escalate_model,
                    provider=cfg.provider,
                    judge_provider=cfg.judge_provider,
                    base_url=cfg.base_url,
                    dealias=cfg.dealias,
                    verify_witness=cfg.verify_witness,
                    suggest_fix=cfg.suggest_fix,
                    numeric_check=cfg.numeric_check,
                    samples=cfg.samples,
                    project_cfg=project_cfg,
                )
                findings.extend(llm_findings)
                if cache and cfg.use_cache:
                    cache.put(
                        fp,
                        llm_verdict,
                        complete=(probe_summary.probe_status != "incomplete"),
                    )

        filtered_findings, suppressed_rules = apply_config_and_suppressions(
            decl_name=decl.declName,
            findings=findings,
            project_cfg=project_cfg,
            file_sup=file_sup,
        )

        results.append(
            DeclAuditResult(
                decl_name=decl.declName,
                file_path=str(file_path),
                lifecycle_stage=lifecycle,
                fingerprint=fp,
                pretty_type=decl.prettyType,
                spec_source=spec_source,
                spec_text=spec_text,
                blueprint_node_id=bp_node_id,
                local_defs=decl.localDefs,
                review_cone=review_cone,
                probe_status=probe_summary.probe_status,
                incomplete_probes=list(probe_summary.incomplete_probes),
                dynamic_probes=probe_summary,
                diff_equivalence=diff_eq,
                llm_verdict=llm_verdict,
                findings=filtered_findings,
                suppressed_rules=suppressed_rules,
            )
        )

    return results, skipped_unchanged, errors


def _attach_external_gates(report: AuditReport, target_path: Path, cfg: AuditConfig) -> None:
    """Optionally compose `axiom-audit --json` and `SafeVerify --save` into the unified report."""
    lake_root = find_lake_root(target_path) or (target_path.parent if target_path.is_file() else target_path)
    by_decl = {r.decl_name: r for r in report.results}

    def _merge(pairs: list[tuple[str, Finding]]) -> None:
        for decl_name, finding in pairs:
            hit = by_decl.get(decl_name) or next(
                (r for k, r in by_decl.items() if k.endswith("." + decl_name) or decl_name.endswith("." + k)),
                None,
            )
            if hit is not None:
                hit.findings.append(finding)
            else:
                report.errors.append(f"[{finding.rule_id}] {decl_name}: {finding.title} ({finding.evidence})")

    if cfg.with_axiom_audit:
        pairs, note = run_axiom_audit_gate(lake_root)
        report.external_gate_notes.append(note)
        _merge(pairs)

    if cfg.safeverify_spec is not None and target_path.is_file():
        pairs, note = run_safeverify_gate(cfg.safeverify_spec, target_path, lake_root)
        report.external_gate_notes.append(note)
        _merge(pairs)

    if cfg.comparator_config is not None:
        pairs, note = run_comparator_gate(
            cfg.comparator_config,
            lake_root,
            paranoid=cfg.comparator_paranoid,
        )
        report.external_gate_notes.append(note)
        _merge(pairs)


def _audit_joint_roots(
    file_path: Path,
    probe: ProbeOutput,
    roots: list[str],
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    cache: VerdictCache | None = None,
    block_cache: dict[Path, list[DeclBlock]] | None = None,
    block_cache_lock: threading.Lock | None = None,
) -> tuple[list[DeclAuditResult], list[str]]:
    """Multi-Root joint audit: merge related root declarations + shared review cone into one verdict."""
    errors: list[str] = []
    if not probe.ok and not probe.declarations:
        errors.append(probe.error or f"Failed to elaborate {file_path}")
        return [], errors

    matched_decls: list[DeclIR] = []
    for root in roots:
        hit = next(
            (
                d
                for d in probe.declarations
                if d.declName == root or d.declName.endswith("." + root)
            ),
            None,
        )
        if hit is not None and all(m.declName != hit.declName for m in matched_decls):
            matched_decls.append(hit)

    if not matched_decls:
        errors.append(f"None of the requested --roots ({', '.join(roots)}) were found in {file_path}")
        return [], errors

    source_text = file_path.read_text(encoding="utf-8", errors="replace")
    file_sup = parse_inline_suppressions(source_text)
    joint_name = "; ".join(d.declName for d in matched_decls)

    # Merge unique local definitions & signatures across all roots
    seen_defs: set[str] = set()
    merged_defs = []
    for d in matched_decls:
        for ld in d.localDefs:
            if ld.name not in seen_defs:
                seen_defs.add(ld.name)
                merged_defs.append(ld)

    merged_pretty = "\n\n".join(
        f"-- Root declaration `{d.declName}` ({d.kind})\n{d.kind} {d.declName} : {d.prettyType}"
        for d in matched_decls
    )
    joint_decl = DeclIR(
        declName=joint_name,
        kind=matched_decls[0].kind,
        usesSorry=any(d.usesSorry for d in matched_decls),
        axiomsUsed=sorted({ax for d in matched_decls for ax in d.axiomsUsed}),
        docstring="\n\n".join(d.docstring for d in matched_decls if d.docstring) or None,
        prettyType=merged_pretty,
        localDefs=merged_defs,
    )

    spec_text, spec_source, bp_node_id = resolve_spec_with_blueprint(
        decl=matched_decls[0],
        file_path=file_path,
        explicit_spec_path=cfg.spec_path,
        inline_spec_text=cfg.inline_spec,
    )
    fp = compute_fingerprint(joint_decl, spec_text=spec_text)

    findings: list[Finding] = []
    suppressed_all: set[str] = set()
    for d in matched_decls:
        d_static = evaluate_static_rules(
            d,
            custom_junk_rules=project_cfg.custom_junk_rules,
            defer_nat_sub_to_probes=cfg.run_probes,
        )
        d_kept, d_sup = apply_config_and_suppressions(
            decl_name=d.declName,
            findings=d_static,
            project_cfg=project_cfg,
            file_sup=file_sup,
        )
        findings.extend(d_kept)
        suppressed_all.update(d_sup)

    probe_timeout = cfg.probe_timeout_s if cfg.probe_timeout_s is not None else project_cfg.probe_timeout_s
    probe_chunk_size = cfg.probe_chunk_size if cfg.probe_chunk_size is not None else project_cfg.probe_chunk_size
    probe_total_timeout = (
        cfg.probe_total_timeout_s
        if cfg.probe_total_timeout_s is not None
        else project_cfg.probe_total_timeout_s
    )
    plausible_on = cfg.enable_plausible and project_cfg.enable_plausible
    probe_summary = DynamicProbeSummary(ran=False, probe_status="skipped")
    if cfg.run_probes:
        batch_probes = run_dynamic_probes_batch(
            file_path=file_path,
            decls=matched_decls,
            timeout_s=probe_timeout,
            enable_plausible=plausible_on,
            chunk_size=probe_chunk_size,
            total_timeout_s=probe_total_timeout,
        )
        agg_inc_probes: list[str] = []
        agg_inc_reasons: list[str] = []
        agg_redundant: list[str] = []
        agg_traps: list[str] = []
        agg_notes: list[str] = []
        merged_ps = DynamicProbeSummary(ran=True, batched=True, probe_status="complete")
        for d in matched_decls:
            ps, pf = batch_probes[d.declName]
            pf_kept, pf_sup = apply_config_and_suppressions(
                decl_name=d.declName,
                findings=pf,
                project_cfg=project_cfg,
                file_sup=file_sup,
            )
            findings.extend(pf_kept)
            suppressed_all.update(pf_sup)
            merged_ps.used_olean_import = merged_ps.used_olean_import or ps.used_olean_import
            merged_ps.vacuity_checked = merged_ps.vacuity_checked or ps.vacuity_checked
            merged_ps.premises_contradictory = merged_ps.premises_contradictory or ps.premises_contradictory
            merged_ps.falsifiability_checked = merged_ps.falsifiability_checked or ps.falsifiability_checked
            merged_ps.negation_provable = merged_ps.negation_provable or ps.negation_provable
            merged_ps.plausible_checked = merged_ps.plausible_checked or ps.plausible_checked
            if ps.plausible_counterexample and not merged_ps.plausible_counterexample:
                merged_ps.plausible_counterexample = ps.plausible_counterexample
            merged_ps.triviality_checked = merged_ps.triviality_checked or ps.triviality_checked
            merged_ps.conclusion_trivial_without_hyps = (
                merged_ps.conclusion_trivial_without_hyps or ps.conclusion_trivial_without_hyps
            )
            merged_ps.ablation_checked = merged_ps.ablation_checked or ps.ablation_checked
            merged_ps.reachability_checked = merged_ps.reachability_checked or ps.reachability_checked
            merged_ps.elapsed_ms += ps.elapsed_ms
            agg_redundant.extend(ps.redundant_hypotheses)
            agg_traps.extend(ps.reachable_traps)
            agg_notes.extend(ps.notes)
            for ip in ps.incomplete_probes:
                agg_inc_probes.append(f"{d.declName}:{ip}")
            agg_inc_reasons.extend(ps.incomplete_reasons)
        merged_ps.redundant_hypotheses = list(dict.fromkeys(agg_redundant))
        merged_ps.reachable_traps = list(dict.fromkeys(agg_traps))
        merged_ps.notes = list(dict.fromkeys(agg_notes))
        if agg_inc_probes:
            merged_ps.probe_status = "incomplete"
            merged_ps.incomplete_probes = list(dict.fromkeys(agg_inc_probes))
            merged_ps.incomplete_reasons = list(dict.fromkeys(agg_inc_reasons))
        probe_summary = merged_ps

    local_block_cache = block_cache if block_cache is not None else {}
    review_cone = _compute_project_review_cone(
        file_path=file_path,
        decl_name=joint_name,
        block_cache=local_block_cache,
        cache_lock=block_cache_lock,
    )

    llm_verdict = LLMVerdict(ran=False)
    if cfg.run_llm:
        cached_verdict = cache.get(fp) if (cache and cfg.use_cache) else None
        if cached_verdict is not None:
            llm_verdict = cached_verdict
        else:
            llm_verdict, llm_findings = run_llm_audit(
                decl=joint_decl,
                file_path=file_path,
                spec_text=spec_text,
                prior_findings=findings,
                model=cfg.model,
                judge_model=cfg.judge_model,
                escalate_model=cfg.escalate_model,
                provider=cfg.provider,
                judge_provider=cfg.judge_provider,
                base_url=cfg.base_url,
                dealias=cfg.dealias,
                verify_witness=cfg.verify_witness,
                suggest_fix=cfg.suggest_fix,
                numeric_check=cfg.numeric_check,
                samples=cfg.samples,
                project_cfg=project_cfg,
            )
            findings.extend(llm_findings)
            if cache and cfg.use_cache:
                cache.put(
                    fp,
                    llm_verdict,
                    complete=(probe_summary.probe_status != "incomplete"),
                )

    filtered_findings, extra_sup = apply_config_and_suppressions(
        decl_name=matched_decls[0].declName,
        findings=findings,
        project_cfg=project_cfg,
        file_sup=file_sup,
    )
    suppressed_rules = sorted(suppressed_all | set(extra_sup))
    lifecycle = "pre-proof" if joint_decl.usesSorry else "post-proof"
    return [
        DeclAuditResult(
            decl_name=joint_name,
            file_path=str(file_path),
            lifecycle_stage=lifecycle,
            fingerprint=fp,
            pretty_type=merged_pretty,
            joint_roots=[d.declName for d in matched_decls],
            spec_source=spec_source,
            spec_text=spec_text,
            blueprint_node_id=bp_node_id,
            local_defs=merged_defs,
            review_cone=review_cone,
            probe_status=probe_summary.probe_status,
            incomplete_probes=list(probe_summary.incomplete_probes),
            dynamic_probes=probe_summary,
            llm_verdict=llm_verdict,
            findings=filtered_findings,
            suppressed_rules=suppressed_rules,
        )
    ], errors


def audit_file(file_path: Path, cfg: AuditConfig) -> AuditReport:
    """Audit all target declarations (or joint `--roots`) in a single `.lean` file."""
    target = file_path.resolve()
    project_cfg = load_project_config(target, explicit_config=cfg.config_path)
    probe = extract_file_ir(
        target,
        decl_name=None if cfg.roots else cfg.decl_name,
        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
        timeout_s=cfg.extract_timeout_s,
    )
    report = AuditReport(lean_version=probe.leanVersion, target=str(file_path))
    cache = VerdictCache(cfg.cache_dir) if (cfg.run_llm and cfg.use_cache) else None
    if cfg.roots:
        results, errors = _audit_joint_roots(target, probe, cfg.roots, cfg, project_cfg, cache=cache)
        report.results.extend(results)
        report.errors.extend(errors)
    else:
        results, skipped, errors = _audit_extracted_file(target, probe, cfg, project_cfg, cache=cache)
        report.results.extend(results)
        report.skipped_unchanged_decls += skipped
        report.errors.extend(errors)
    _attach_external_gates(report, target, cfg)
    return report


def audit_path(target_path: Path, cfg: AuditConfig) -> AuditReport:
    """Audit a single `.lean` file or batch-audit all `.lean` files in a directory."""
    if target_path.is_file():
        return audit_file(target_path, cfg)

    project_cfg = load_project_config(target_path, explicit_config=cfg.config_path)
    lean_files = sorted(
        p
        for p in target_path.rglob("*.lean")
        if ".lake" not in p.parts and not project_cfg.is_path_excluded(p, base_dir=target_path)
    )
    combined = AuditReport(target=str(target_path))
    if not lean_files:
        return combined

    import os
    from concurrent.futures import ThreadPoolExecutor

    batch_ir = extract_files_batch(
        lean_files,
        decl_name=cfg.decl_name,
        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
        timeout_s=max(cfg.extract_timeout_s, 180.0),
    )
    cache = VerdictCache(cfg.cache_dir) if (cfg.run_llm and cfg.use_cache) else None
    block_cache: dict[Path, list[DeclBlock]] = {}
    block_cache_lock = threading.Lock()

    def _run_one_file(lf: Path) -> tuple[str, list[DeclAuditResult], int, list[str]]:
        probe = batch_ir[lf.resolve()]
        res, sk, errs = _audit_extracted_file(
            lf.resolve(),
            probe,
            cfg,
            project_cfg,
            cache=cache,
            block_cache=block_cache,
            block_cache_lock=block_cache_lock,
        )
        return probe.leanVersion, res, sk, errs

    workers = min(len(lean_files), max(2, min(6, os.cpu_count() or 4)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for lver, results, skipped, errors in pool.map(_run_one_file, lean_files):
            if lver and not combined.lean_version:
                combined.lean_version = lver
            combined.results.extend(results)
            combined.skipped_unchanged_decls += skipped
            combined.errors.extend(errors)
    _attach_external_gates(combined, target_path, cfg)
    return combined


def get_changed_lean_files(base_ref: str, repo_dir: Path) -> list[Path]:
    """Return `.lean` files added or modified relative to `base_ref`."""
    proc = subprocess.run(
        ["git", "diff", "--name-only", "--diff-filter=AM", f"{base_ref}...HEAD"],
        cwd=str(repo_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        proc = subprocess.run(
            ["git", "diff", "--name-only", "--diff-filter=AM", base_ref],
            cwd=str(repo_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    files: list[Path] = []
    for line in proc.stdout.splitlines():
        rel = line.strip()
        if rel.endswith(".lean"):
            p = (repo_dir / rel).resolve()
            if p.exists():
                files.append(p)
    return sorted(set(files))


def _read_git_blob(base_ref: str, rel_posix: str, repo_dir: Path) -> str | None:
    proc = subprocess.run(
        ["git", "show", f"{base_ref}:{rel_posix}"],
        cwd=str(repo_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        return None
    return proc.stdout


def _extract_base_snapshots(
    base_ref: str,
    changed_files: list[Path],
    repo_dir: Path,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
) -> tuple[dict[Path, dict[str, str]], dict[Path, dict[str, str]]]:
    """Extract both fingerprints AND pretty types from `base_ref` for declaration-level diff + equiv."""
    tmp_map: dict[Path, Path] = {}
    created_tmps: list[Path] = []
    try:
        for lf in changed_files:
            try:
                rel_posix = lf.resolve().relative_to(repo_dir.resolve()).as_posix()
            except ValueError:
                continue
            blob = _read_git_blob(base_ref, rel_posix, repo_dir)
            if blob is None:
                continue
            with tempfile.NamedTemporaryFile(
                mode="w",
                suffix=".lean",
                prefix="lean_faith_base_",
                encoding="utf-8",
                delete=False,
            ) as fh:
                fh.write(blob)
                tmp_path = Path(fh.name).resolve()
            tmp_map[tmp_path] = lf.resolve()
            created_tmps.append(tmp_path)

        if not created_tmps:
            return {}, {}

        base_ir = extract_files_batch(
            created_tmps,
            extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
            timeout_s=max(cfg.extract_timeout_s, 180.0),
        )
        fps_out: dict[Path, dict[str, str]] = {}
        types_out: dict[Path, dict[str, str]] = {}
        for tmp_p, orig_p in tmp_map.items():
            po = base_ir.get(tmp_p)
            if po is None or not po.declarations:
                continue
            fps: dict[str, str] = {}
            tys: dict[str, str] = {}
            for decl in po.declarations:
                spec_text, _ = resolve_spec(
                    decl=decl,
                    file_path=orig_p,
                    explicit_spec_path=cfg.spec_path,
                    inline_spec_text=cfg.inline_spec,
                )
                fps[decl.declName] = compute_fingerprint(decl, spec_text=spec_text)
                tys[decl.declName] = decl.probeType or decl.prettyType
            fps_out[orig_p] = fps
            types_out[orig_p] = tys
        return fps_out, types_out
    finally:
        for tp in created_tmps:
            with contextlib.suppress(OSError):
                tp.unlink()


def audit_git_diff(base_ref: str, repo_dir: Path, cfg: AuditConfig) -> AuditReport:
    """Incrementally audit ONLY added/changed declarations since `base_ref` (+ BASE-vs-HEAD equiv)."""
    repo = repo_dir.resolve()
    project_cfg = load_project_config(repo, explicit_config=cfg.config_path)
    changed = [
        p for p in get_changed_lean_files(base_ref, repo)
        if not project_cfg.is_path_excluded(p, base_dir=repo)
    ]
    combined = AuditReport(target=f"git-diff:{base_ref}")
    if not changed:
        return combined

    import os
    from concurrent.futures import ThreadPoolExecutor

    head_ir = extract_files_batch(
        changed,
        decl_name=cfg.decl_name,
        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
        timeout_s=max(cfg.extract_timeout_s, 180.0),
    )
    base_fps_by_file, base_types_by_file = _extract_base_snapshots(
        base_ref, changed, repo, cfg, project_cfg
    )
    cache = VerdictCache(cfg.cache_dir) if (cfg.run_llm and cfg.use_cache) else None
    block_cache: dict[Path, list[DeclBlock]] = {}
    block_cache_lock = threading.Lock()

    def _run_diff_file(lf: Path) -> tuple[str, list[DeclAuditResult], int, list[str]]:
        probe = head_ir[lf.resolve()]
        res, sk, errs = _audit_extracted_file(
            lf.resolve(),
            probe,
            cfg,
            project_cfg,
            cache=cache,
            base_fingerprints=base_fps_by_file.get(lf.resolve()),
            base_types=base_types_by_file.get(lf.resolve()),
            block_cache=block_cache,
            block_cache_lock=block_cache_lock,
        )
        return probe.leanVersion, res, sk, errs

    workers = min(len(changed), max(2, min(6, os.cpu_count() or 4)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for lver, results, skipped, errors in pool.map(_run_diff_file, changed):
            if lver and not combined.lean_version:
                combined.lean_version = lver
            combined.results.extend(results)
            combined.skipped_unchanged_decls += skipped
            combined.errors.extend(errors)
    _attach_external_gates(combined, repo, cfg)
    return combined
