"""Multi-root joint declaration auditing (merges related root declarations + shared review cone)."""

from __future__ import annotations

import threading
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING

from lean_faith.cache import ModelCache, TargetBindingContext, VerdictCache
from lean_faith.config import FileSuppressions, ProjectConfig, parse_inline_suppressions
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
from lean_faith.target_resolution import (
    JointTargetResolution,
    MemberIdentityRef,
    build_target_index_from_probes,
    resolve_joint_targets,
)

if TYPE_CHECKING:
    from lean_faith.audit_result import CheckBatch, CheckSpec, TargetRef, TargetResolution
    from lean_faith.pipeline import AuditConfig


@dataclass
class JointRootRawRecord:
    """Raw pre-suppression execution record captured for Protocol 2.0 reporting."""

    file_path: Path
    requested_roots: list[str]
    missing_roots: list[str] = field(default_factory=list)
    matched_decls: list[DeclIR] = field(default_factory=list)
    probe_ok: bool = False
    probe_error: str | None = None
    lean_version: str = ""
    file_sup: FileSuppressions = field(default_factory=FileSuppressions)
    spec_source: str | None = None
    spec_text: str | None = None
    bp_node_id: str | None = None
    raw_static_by_decl: dict[str, list[Finding]] = field(default_factory=dict)
    probe_by_decl: dict[str, tuple[DynamicProbeSummary, list[Finding]]] = field(default_factory=dict)
    raw_llm_findings: list[Finding] = field(default_factory=list)
    llm_verdict: LLMVerdict = field(default_factory=LLMVerdict)
    llm_cached: bool = False
    extra_batches: list[CheckBatch] = field(default_factory=list)
    project_cfg: ProjectConfig = field(default_factory=ProjectConfig)
    plan_specs: list[CheckSpec] = field(default_factory=list)
    member_targets: list[TargetRef] = field(default_factory=list)
    candidate_targets: list[TargetRef] = field(default_factory=list)
    joint_target: TargetRef | None = None
    resolutions: list[TargetResolution] = field(default_factory=list)
    external_scope_ids: list[str] = field(default_factory=list)
    member_identity_map: dict[str, MemberIdentityRef] = field(default_factory=dict)
    member_id_by_name: dict[str, str] = field(default_factory=dict)
    stable_key_by_id: dict[str, str] = field(default_factory=dict)
    snapshot_by_id: dict[str, str] = field(default_factory=dict)


def _audit_joint_roots(
    file_path: Path,
    probe: ProbeOutput,
    roots: list[str],
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    cache: ModelCache | VerdictCache | None = None,
    block_cache: dict[Path, list[DeclBlock]] | None = None,
    block_cache_lock: threading.Lock | None = None,
    v2_collector: list[JointRootRawRecord] | None = None,
    pre_joint_resolution: JointTargetResolution | None = None,
    scope_decls: Sequence[str] | None = None,
) -> tuple[list[DeclAuditResult], list[str]]:
    """Multi-Root joint audit: merge related root declarations + shared review cone into one verdict."""
    from lean_faith import pipeline as _pl

    errors: list[str] = []
    from lean_faith.audit_result import TargetResolutionStatus as _TargetResolutionStatus

    if not probe.ok and not probe.declarations:
        err_msg = probe.error or f"Failed to elaborate {file_path}"
        errors.append(err_msg)
        if v2_collector is not None:
            from lean_faith.audit_result import TargetResolution as _TargetResolution

            err_resolutions = (
                list(pre_joint_resolution.resolutions)
                if pre_joint_resolution is not None
                else [
                    _TargetResolution(
                        request_id=f"req_root_{idx}",
                        requested_name=root_name,
                        status=_TargetResolutionStatus.ERROR,
                        reason=err_msg,
                    )
                    for idx, root_name in enumerate(roots)
                ]
            )
            v2_collector.append(
                JointRootRawRecord(
                    file_path=file_path,
                    requested_roots=list(roots),
                    missing_roots=list(roots),
                    probe_ok=False,
                    probe_error=err_msg,
                    lean_version=probe.leanVersion,
                    project_cfg=project_cfg,
                    resolutions=err_resolutions,
                )
            )
        return [], errors

    base_root = file_path.parent if file_path.is_file() else file_path
    if pre_joint_resolution is not None:
        joint_res = pre_joint_resolution
    else:
        target_index = build_target_index_from_probes(
            base_root,
            {file_path: probe},
            project=base_root.name or "lean-faith",
            snapshot_fn=_pl._file_snapshot_digest,
        )
        joint_res = resolve_joint_targets(
            roots,
            target_index,
            project=base_root.name or "lean-faith",
        )

    decl_by_name: dict[str, DeclIR] = {}
    for d in probe.declarations:
        decl_by_name.setdefault(d.declName, d)

    matched_decls: list[DeclIR] = []
    seen_decl_names: set[str] = set()
    for mt in joint_res.members:
        if mt.full_name and mt.full_name in decl_by_name and mt.full_name not in seen_decl_names:
            matched_decls.append(decl_by_name[mt.full_name])
            seen_decl_names.add(mt.full_name)

    missing_roots = list(joint_res.missing_names)
    for res in joint_res.resolutions:
        if res.status == _TargetResolutionStatus.RESOLVED:
            continue
        reason = res.reason or f"Root declaration {res.requested_name!r} resolution status: {res.status.value}"
        msg = f"Root declaration {res.requested_name!r} ({res.status.value}): {reason}"
        if msg not in errors:
            errors.append(msg)

    if not matched_decls:
        if not errors:
            errors.append(
                f"None of the requested --roots ({', '.join(roots)}) were found in {file_path}"
            )
        if v2_collector is not None:
            v2_collector.append(
                JointRootRawRecord(
                    file_path=file_path,
                    requested_roots=list(roots),
                    missing_roots=missing_roots,
                    probe_ok=probe.ok,
                    probe_error=errors[0],
                    lean_version=probe.leanVersion,
                    project_cfg=project_cfg,
                    candidate_targets=list(joint_res.candidate_targets),
                    resolutions=list(joint_res.resolutions),
                    member_identity_map=dict(joint_res.member_identity_map),
                    member_id_by_name=dict(joint_res.member_id_by_name),
                    stable_key_by_id=dict(joint_res.stable_key_by_id),
                    snapshot_by_id=dict(joint_res.snapshot_by_id),
                )
            )
        return [], errors

    source_text = file_path.read_text(encoding="utf-8", errors="replace")
    ignore_inline_v1 = cfg.ignore_inline_suppressions or cfg.strict
    # Keep parsed inline suppressions under strict mode (when not explicitly ignored)
    # so v2 decide_report can emit DENY_SUPPRESSION dispositions.
    file_sup = (
        FileSuppressions()
        if cfg.ignore_inline_suppressions
        else parse_inline_suppressions(source_text)
    )
    file_level_sup = FileSuppressions(
        file_all=file_sup.file_all,
        file_rules=file_sup.file_rules,
    )
    # Order joint_decl canonically by declName so permuting --roots preserves the model cache key.
    canonical_decls = sorted(matched_decls, key=lambda d: d.declName)
    joint_name = "; ".join(d.declName for d in canonical_decls)

    seen_defs: set[str] = set()
    merged_defs = []
    for d in canonical_decls:
        for ld in d.localDefs:
            if ld.name not in seen_defs:
                seen_defs.add(ld.name)
                merged_defs.append(ld)

    merged_pretty = "\n\n".join(
        f"-- Root declaration `{d.declName}` ({d.kind})\n{d.kind} {d.declName} : {d.prettyType}"
        for d in canonical_decls
    )
    joint_decl = DeclIR(
        declName=joint_name,
        kind=canonical_decls[0].kind,
        usesSorry=any(d.usesSorry for d in canonical_decls),
        axiomsUsed=sorted({ax for d in canonical_decls for ax in d.axiomsUsed}),
        docstring="\n\n".join(d.docstring for d in canonical_decls if d.docstring) or None,
        prettyType=merged_pretty,
        localDefs=merged_defs,
    )

    spec_text, spec_source, bp_node_id = resolve_spec_with_blueprint(
        decl=matched_decls[0],
        file_path=file_path,
        explicit_spec_path=cfg.spec_path,
        inline_spec_text=cfg.inline_spec,
        scope_decls=list(scope_decls) if scope_decls is not None else [d.declName for d in probe.declarations],
    )
    fp = compute_fingerprint(joint_decl, spec_text=spec_text)

    # Pre-allocate targets, resolutions, and execution plan STRICTLY BEFORE running any check.
    plan_specs: list = []
    member_targets: list = []
    joint_target = None
    resolutions: list = []
    external_scope_ids: list[str] = []
    member_targets = list(joint_res.members)
    resolutions = list(joint_res.resolutions)
    joint_target = joint_res.joint_target
    if joint_target is not None and not probe.ok and joint_target.snapshot_complete:
        joint_target = joint_target.model_copy(update={"snapshot_complete": False})
    if v2_collector is not None and joint_target is not None:
        has_ext = bool(
            cfg.with_axiom_audit
            or (cfg.safeverify_spec is not None and file_path.is_file())
            or cfg.comparator_config is not None
        )
        external_scope_ids = [t.target_id for t in member_targets] or [joint_target.target_id]
        plan_specs = _pl.build_plan(
            cfg,
            [*member_targets, joint_target],
            project_cfg,
            is_diff=False,
            target_is_file=file_path.is_file(),
            external_scope_ids=external_scope_ids,
            include_external_gates=has_ext,
        )

    findings: list[Finding] = []
    raw_prior_findings: list[Finding] = []
    suppressed_all: set[str] = set()
    raw_static_by_decl: dict[str, list[Finding]] = {}
    for d in matched_decls:
        d_static = evaluate_static_rules(
            d,
            custom_junk_rules=project_cfg.custom_junk_rules,
            defer_nat_sub_to_probes=cfg.run_probes,
        )
        raw_static_by_decl[d.declName] = list(d_static)
        raw_prior_findings.extend(d_static)
        d_kept, d_sup = _pl.apply_config_and_suppressions(
            decl_name=d.declName,
            findings=d_static,
            project_cfg=project_cfg,
            file_sup=file_sup,
            ignore_inline=ignore_inline_v1,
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
    raw_probe_by_decl: dict[str, tuple[DynamicProbeSummary, list[Finding]]] = {}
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
            entry = batch_probes.get(d.declName)
            if entry is None:
                miss_msg = f"Dynamic probe runner returned no result for joint root declaration {d.declName!r}"
                ps = DynamicProbeSummary(
                    ran=False,
                    batched=True,
                    probe_status="incomplete",
                    incomplete_probes=["missing_result"],
                    incomplete_reasons=[miss_msg],
                )
                pf = []
                errors.append(miss_msg)
            else:
                ps, pf = entry
            raw_probe_by_decl[d.declName] = (ps, list(pf))
            raw_prior_findings.extend(pf)
            pf_kept, pf_sup = _pl.apply_config_and_suppressions(
                decl_name=d.declName,
                findings=pf,
                project_cfg=project_cfg,
                file_sup=file_sup,
                ignore_inline=ignore_inline_v1,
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
    else:
        for d in matched_decls:
            raw_probe_by_decl[d.declName] = (
                DynamicProbeSummary(ran=False, probe_status="skipped"),
                [],
            )

    local_block_cache = block_cache if block_cache is not None else {}
    review_cone = _pl._compute_project_review_cone(
        file_path=file_path,
        decl_name=joint_name,
        block_cache=local_block_cache,
        cache_lock=block_cache_lock,
        resolved_targets=member_targets,
    )

    llm_verdict = LLMVerdict(ran=False)
    llm_findings: list[Finding] = []
    llm_extra_batches: list = []
    llm_cached = False
    if cfg.run_llm:
        if joint_target is not None:
            _jbinding = TargetBindingContext.from_targets(joint_target.snapshot, member_targets)
            _joint_snap_ok = bool(
                joint_target.snapshot_complete and all(m.snapshot_complete for m in member_targets)
            )
        else:
            from lean_faith.audit_result import (
                canonical_digest as _cd,
            )
            from lean_faith.audit_result import (
                make_declaration_ref as _mk_decl,
            )
            from lean_faith.audit_result import (
                make_joint_ref as _mk_joint,
            )

            _base_root = file_path.parent if file_path.is_file() else file_path
            _rel = _pl._safe_rel_path(file_path, _base_root)
            _snap, _snap_ok = _pl._file_snapshot_digest(file_path, fallback=_rel)
            _tmp_members = [
                _mk_decl(
                    project=_base_root.name or "lean-faith",
                    path=_rel,
                    snapshot=_snap,
                    full_name=d.declName,
                    type_digest=_cd({"decl": d.declName, "type": d.prettyType}, namespace="decl_type"),
                    snapshot_complete=_snap_ok,
                )
                for d in matched_decls
            ]
            _tmp_joint = _mk_joint(
                project=_base_root.name or "lean-faith",
                request_ids=[f"req_root_{i}" for i in range(len(roots))],
                members=_tmp_members,
                path=_rel,
                snapshot_complete=bool(probe.ok and not missing_roots and _snap_ok),
            )
            _jbinding = TargetBindingContext.from_targets(_tmp_joint.snapshot, _tmp_members)
            _joint_snap_ok = bool(_tmp_joint.snapshot_complete)
        _has_unresolved = any(r.status != _TargetResolutionStatus.RESOLVED for r in resolutions)
        _cache_complete = bool(
            probe.ok
            and not probe.missedSourceDecls
            and not missing_roots
            and not _has_unresolved
            and _joint_snap_ok
            and probe_summary.probe_status != "incomplete"
        )
        _source_bytes = file_path.read_bytes() if file_path.is_file() else None
        _member_decls_by_name = {d.declName: d for d in matched_decls}
        _j_verify_ev_id = (
            f"ev_chk_llm_{joint_target.target_id}_verdict"
            if joint_target is not None
            else None
        )
        if _pl._run_l3_with_cache is not _pl._ORIG_RUN_L3_WITH_CACHE:
            llm_verdict, llm_findings = _pl._run_l3_with_cache(
                decl=joint_decl,
                file_path=file_path,
                spec_text=spec_text,
                prior_findings=raw_prior_findings,
                cfg=cfg,
                project_cfg=project_cfg,
                cache=cache,
                binding=_jbinding,
                cache_complete=_cache_complete,
            )
            llm_extra_batches = []
        else:
            llm_verdict, llm_findings, llm_extra_batches = _pl._run_l3_with_cache_and_evidence(
                decl=joint_decl,
                file_path=file_path,
                spec_text=spec_text,
                prior_findings=raw_prior_findings,
                cfg=cfg,
                project_cfg=project_cfg,
                cache=cache,
                binding=_jbinding,
                cache_complete=_cache_complete,
                member_targets=member_targets if member_targets else None,
                member_decls_by_name=_member_decls_by_name,
                member_identity_map=dict(joint_res.member_identity_map) if joint_res.member_identity_map else None,
                source_bytes=_source_bytes,
                verify_source_evidence_id=_j_verify_ev_id,
                numeric_target_ref=joint_target,
            )
        if llm_verdict.error_reason:
            err_line = f"[llm:{llm_verdict.error_reason}] {llm_verdict.summary}"
            if err_line not in errors:
                errors.append(err_line)
        llm_kept, llm_sup = _pl.apply_config_and_suppressions(
            decl_name=joint_name,
            findings=llm_findings,
            project_cfg=project_cfg,
            file_sup=file_level_sup,
            ignore_inline=ignore_inline_v1,
        )
        findings.extend(llm_kept)
        suppressed_all.update(llm_sup)
        llm_cached = bool(llm_verdict.cached)

    if v2_collector is not None:
        v2_collector.append(
            JointRootRawRecord(
                file_path=file_path,
                requested_roots=list(roots),
                missing_roots=missing_roots,
                matched_decls=list(matched_decls),
                probe_ok=probe.ok,
                probe_error=probe.error,
                lean_version=probe.leanVersion,
                file_sup=file_sup,
                spec_source=spec_source,
                spec_text=spec_text,
                bp_node_id=bp_node_id,
                raw_static_by_decl=raw_static_by_decl,
                probe_by_decl=raw_probe_by_decl,
                raw_llm_findings=list(llm_findings),
                llm_verdict=llm_verdict,
                llm_cached=llm_cached,
                extra_batches=list(llm_extra_batches),
                project_cfg=project_cfg,
                plan_specs=plan_specs,
                member_targets=member_targets,
                candidate_targets=list(joint_res.candidate_targets),
                joint_target=joint_target,
                resolutions=resolutions,
                external_scope_ids=external_scope_ids,
                member_identity_map=dict(joint_res.member_identity_map),
                member_id_by_name=dict(joint_res.member_id_by_name),
                stable_key_by_id=dict(joint_res.stable_key_by_id),
                snapshot_by_id=dict(joint_res.snapshot_by_id),
            )
        )

    # Findings are already filtered per member (L1/L2) and at file/joint scope (L3);
    # never re-filter the merged list against matched_decls[0].
    filtered_findings = findings
    suppressed_rules = sorted(suppressed_all)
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
