"""Multi-root joint declaration auditing (merges related root declarations + shared review cone)."""

from __future__ import annotations

import threading
from pathlib import Path
from typing import TYPE_CHECKING

from lean_faith.cache import VerdictCache
from lean_faith.config import ProjectConfig, parse_inline_suppressions
from lean_faith.dep_slicer import DeclBlock
from lean_faith.dynamic_probes import run_dynamic_probes_batch
from lean_faith.ir import (
    DeclAuditResult,
    DeclIR,
    DynamicProbeSummary,
    Finding,
    LLMVerdict,
    ProbeOutput,
    compute_fingerprint,
)
from lean_faith.spec_resolver import resolve_spec_with_blueprint
from lean_faith.static_rules import evaluate_static_rules

if TYPE_CHECKING:
    from lean_faith.pipeline import AuditConfig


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
    from lean_faith import pipeline as _pl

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
        d_kept, d_sup = _pl.apply_config_and_suppressions(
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
            allow_meta_exec=project_cfg.allow_metaprogramming,
        )
        agg_inc_probes: list[str] = []
        agg_inc_reasons: list[str] = []
        agg_redundant: list[str] = []
        agg_traps: list[str] = []
        agg_notes: list[str] = []
        merged_ps = DynamicProbeSummary(ran=True, batched=True, probe_status="complete")
        for d in matched_decls:
            ps, pf = batch_probes[d.declName]
            pf_kept, pf_sup = _pl.apply_config_and_suppressions(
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
    review_cone = _pl._compute_project_review_cone(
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
            llm_verdict, llm_findings = _pl.run_llm_audit(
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

    filtered_findings, extra_sup = _pl.apply_config_and_suppressions(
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
