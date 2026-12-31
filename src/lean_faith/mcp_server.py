"""Read-only MCP Server for Codex CLI / Claude Code / Antigravity integration.

Exposes six token-efficient, strictly read-only tools:
  1. `audit_declaration` — full Layers 0-2 (+ optional Layer 3) semantic audit on a declaration
  2. `check_vacuity_and_negation` — fast 0-token kernel vacuity, falsifiability, ablation & reachability
  3. `extract_spec_slice` — compact signature + expanded local definitions (proof bodies stripped)
  4. `check_equivalence` — machine-checked `BEq+` / ShadowBench bidirectional equivalence check
  5. `audit_project_diff` — declaration-level incremental git diff audit with BASE-vs-HEAD equivalence
  6. `audit_paper_coverage` — LeanTrail 5-state Paper/Blueprint coverage matrix + agent task queue
"""

from __future__ import annotations

import json
from pathlib import Path

from lean_faith.audit_policy import resolve_effective_policy
from lean_faith.audit_result import TargetResolutionStatus, dump_audit_report_v2
from lean_faith.dep_slicer import (
    extract_review_cone,
    extract_review_cone_from_blocks,
    parse_single_file_blocks,
)
from lean_faith.dynamic_probes import run_dynamic_probes
from lean_faith.equiv import check_shadow_alignment, check_statement_equivalence
from lean_faith.ir import Severity, render_dealiased_declaration
from lean_faith.lean_runner import extract_file_ir, find_lake_root
from lean_faith.pipeline import AuditConfig, AuditRequest, audit_v2_with_v1
from lean_faith.report_compat import (
    extract_display_status,
    parse_output_format,
    project_v1,
)
from lean_faith.spec_resolver import resolve_spec_with_blueprint
from lean_faith.target_resolution import build_target_index_from_probes, resolve_targets

_SEV_ORDER = {
    Severity.INFO: 0,
    Severity.WARN: 1,
    Severity.HIGH: 2,
    Severity.CRITICAL: 3,
}


def _serialize_audit_output(report_v2, v1_report, output_format: str) -> str:
    """Serialize one sealed ``AuditReportV2`` without re-executing or re-deciding."""
    if output_format == "v2":
        return dump_audit_report_v2(report_v2)
    projected = project_v1(report_v2, base_v1=v1_report)
    payload = projected.model_dump(mode="json")
    status = extract_display_status(report_v2)
    # Append orthogonal status fields after legacy v1 keys so v1 callers stay compatible.
    for key in (
        "request_ok",
        "completeness",
        "scope",
        "alignment",
        "max_severity",
        "threshold_hit",
        "exit_code",
        "empty_reason",
        "legacy_unverified",
    ):
        payload[key] = status[key]
    return json.dumps(payload, indent=2, ensure_ascii=False)


def build_mcp_server(output_format: str = "v1"):
    fmt = parse_output_format(output_format)
    try:
        from mcp.server.fastmcp import FastMCP
    except ImportError as exc:
        raise RuntimeError(
            "MCP extra is not installed or incompatible (requires `mcp>=1.2.0,<2`). "
            "Run `uv sync --extra mcp` to enable `lean-faith mcp`."
        ) from exc

    server = FastMCP("lean-faith")

    @server.tool()
    def audit_declaration(
        file_path: str,
        decl_name: str = "",
        roots: list[str] | None = None,
        spec_text: str | None = None,
        use_llm: bool = False,
        dealias: bool = True,
        verify_witness: bool = False,
    ) -> str:
        """Audit a Lean 4 theorem declaration (or multi-root `roots` jointly; works on sorry-stubbed and proved theorems)."""
        cfg = AuditConfig(
            decl_name=decl_name or None,
            roots=roots or None,
            inline_spec=spec_text,
            run_probes=True,
            run_llm=use_llm,
            dealias=dealias,
            verify_witness=verify_witness,
        )
        req = AuditRequest(target=Path(file_path), config=cfg, mode="audit")
        policy = resolve_effective_policy(command="audit")
        report_v2, v1_report = audit_v2_with_v1(req, policy)
        return _serialize_audit_output(report_v2, v1_report, fmt)

    def _resolve_single_decl_for_mcp(path: Path, decl_name: str):
        resolved = path.resolve()
        probe = extract_file_ir(resolved, decl_name=None)
        if not probe.ok and not probe.declarations:
            return None, None, None, json.dumps(
                {
                    "ok": False,
                    "status": "error",
                    "request_ok": False,
                    "completeness": "fatal",
                    "error": probe.error or "Extraction failed",
                }
            )
        base_root = find_lake_root(resolved) or resolved.parent
        idx = build_target_index_from_probes(base_root, {resolved: probe})
        resolutions, refs = resolve_targets([decl_name], idx)
        res = resolutions[0]
        if res.status != TargetResolutionStatus.RESOLVED or not refs:
            candidates = []
            for cid in res.candidate_ids:
                ent = idx.entry_for_id(cid)
                candidates.append(ent.full_name if (ent and ent.full_name) else cid)
            return None, None, None, json.dumps(
                {
                    "ok": False,
                    "status": res.status.value,
                    "request_ok": False,
                    "completeness": "fatal",
                    "error": res.reason or f"Target {decl_name!r} could not be uniquely resolved",
                    "candidates": candidates,
                    "resolution": res.model_dump(mode="json"),
                },
                indent=2,
            )
        entry = idx.entry_for_id(refs[0].target_id)
        if entry is None or entry.decl is None:
            return None, None, None, json.dumps(
                {
                    "ok": False,
                    "status": "error",
                    "request_ok": False,
                    "completeness": "fatal",
                    "error": f"Resolved target {refs[0].target_id} missing IR",
                }
            )
        return probe, entry.decl, (res, refs[0]), None

    @server.tool()
    def check_vacuity_and_negation(file_path: str, decl_name: str) -> str:
        """Fast 0-token kernel check for vacuity, falsifiability, premise ablation, and trap reachability."""
        path = Path(file_path)
        probe, decl, meta, err_json = _resolve_single_decl_for_mcp(path, decl_name)
        if err_json is not None or decl is None or meta is None:
            return err_json or json.dumps(
                {
                    "ok": False,
                    "request_ok": False,
                    "completeness": "fatal",
                    "error": "Declaration not found",
                }
            )
        summary, findings = run_dynamic_probes(path, decl)
        extract_incomplete = probe is not None and (not probe.ok or bool(probe.error))
        probe_incomplete = summary.probe_status == "incomplete"
        probe_skipped = summary.probe_status == "skipped" or not summary.ran
        inc_probes = list(summary.incomplete_probes)
        inc_reasons = list(summary.incomplete_reasons)
        if extract_incomplete:
            if "extract" not in inc_probes:
                inc_probes.insert(0, "extract")
            err_msg = (probe.error if probe is not None else None) or "Partial/incomplete file extraction"
            if err_msg not in inc_reasons:
                inc_reasons.insert(0, err_msg)
        if probe_skipped and not probe_incomplete:
            if "dynamic_probes" not in inc_probes:
                inc_probes.append("dynamic_probes")
            skip_msg = "required dynamic probes were skipped"
            if skip_msg not in inc_reasons:
                inc_reasons.append(skip_msg)
        not_complete = extract_incomplete or probe_incomplete or probe_skipped
        if extract_incomplete:
            status_label = "ERROR"
        elif probe_incomplete or probe_skipped:
            status_label = "INCOMPLETE"
        else:
            status_label = "COMPLETE"
        max_sev = (
            max(findings, key=lambda f: _SEV_ORDER.get(f.severity, -1)).severity.value
            if findings
            else None
        )
        payload = {
            "ok": not not_complete,
            "status": status_label,
            "probe_status": summary.probe_status,
            "incomplete_probes": inc_probes,
            "incomplete_reasons": inc_reasons,
            "decl_name": decl.declName,
            "probes": summary.model_dump(),
            "findings": [f.model_dump() for f in findings],
        }
        if fmt == "v2":
            payload["request_ok"] = True
            payload["completeness"] = "incomplete" if not_complete else "complete"
            payload["scope"] = "STATIC_ONLY" if probe_skipped else "CONFIGURED"
            payload["max_severity"] = max_sev
        return json.dumps(payload, indent=2)

    @server.tool()
    def extract_spec_slice(
        file_path: str,
        decl_name: str,
        dealias: bool = False,
        max_chars: int = 14000,
    ) -> str:
        """Return a token-minimal Lean Compass review cone: type + semantic local definitions (proof bodies pruned)."""
        path = Path(file_path).resolve()
        probe, decl, meta, err_json = _resolve_single_decl_for_mcp(path, decl_name)
        if err_json is not None or probe is None or decl is None or meta is None:
            return err_json or json.dumps({"ok": False, "error": "Declaration not found"})
        res, tref = meta
        scope_decls = [d.declName for d in probe.declarations]
        sig_text, defs = render_dealiased_declaration(decl, dealias=dealias)
        spec_text, spec_source, bp_node_id = resolve_spec_with_blueprint(
            decl,
            path,
            scope_decls=scope_decls,
        )
        lake_root = find_lake_root(path)
        if lake_root is not None:
            cone_code, cone_summary = extract_review_cone(
                lake_root,
                lake_root,
                decl.declName,
                max_chars=max_chars,
                resolved_targets=[tref],
            )
        else:
            cone_code, cone_summary = extract_review_cone_from_blocks(
                parse_single_file_blocks(path),
                decl.declName,
                max_chars=max_chars,
                resolved_targets=[tref],
            )
        return json.dumps(
            {
                "ok": True,
                "decl_name": decl.declName,
                "target_id": tref.target_id,
                "stable_key": tref.stable_key,
                "snapshot": tref.snapshot,
                "resolution": res.model_dump(mode="json"),
                "uses_sorry": decl.usesSorry,
                "docstring": decl.docstring,
                "spec_source": spec_source,
                "spec_text": spec_text,
                "blueprint_node_id": bp_node_id,
                "signature": sig_text,
                "local_defs": defs,
                "review_cone": cone_summary.model_dump() if cone_summary else None,
                "project_slice": cone_code,
                "ast_signals": decl.astSignals.model_dump(),
            },
            indent=2,
        )

    @server.tool()
    def check_equivalence(
        candidate_prop: str,
        reference_prop: str = "",
        shadows: list[str] | None = None,
        context_file: str | None = None,
    ) -> str:
        """Check whether a candidate Lean 4 statement is EQUIVALENT, STRONGER, WEAKER, or SEPARATED against a reference or ShadowBench SA-Pass shadows."""
        ctx = Path(context_file) if context_file else None
        if shadows:
            res = check_shadow_alignment(
                candidate_prop=candidate_prop,
                shadow_props=shadows,
                context_file=ctx,
            )
        else:
            res = check_statement_equivalence(
                candidate_prop=candidate_prop,
                reference_prop=reference_prop,
                context_file=ctx,
            )
        return res.model_dump_json(indent=2)

    @server.tool()
    def audit_project_diff(repo_path: str, base_ref: str = "origin/main") -> str:
        """Audit only newly added or semantically modified Lean 4 declarations since `base_ref`."""
        resolved_repo = Path(repo_path).resolve()
        cfg = AuditConfig(run_probes=True, run_llm=False, check_diff_equiv=True)
        req = AuditRequest(
            target=resolved_repo,
            config=cfg,
            mode="diff",
            git_base=base_ref,
            repo_dir=resolved_repo,
        )
        policy = resolve_effective_policy(command="diff")
        report_v2, v1_report = audit_v2_with_v1(req, policy)
        return _serialize_audit_output(report_v2, v1_report, fmt)

    @server.tool()
    def audit_paper_coverage(
        target_path: str,
        paper_path: str | None = None,
        include_task_queue: bool = True,
    ) -> str:
        """Compute LeanTrail 5-state Paper/Blueprint coverage matrix + dependency-ordered Agent task queue."""
        from lean_faith.coverage import audit_paper_coverage as _run_cov
        from lean_faith.coverage import export_agent_task_queue

        cov = _run_cov(
            target_path=Path(target_path),
            paper_path=Path(paper_path) if paper_path else None,
            run_probes=False,
            run_llm=False,
        )
        payload = cov.model_dump()
        if include_task_queue:
            payload["task_queue"] = json.loads(export_agent_task_queue(cov))
        return json.dumps(payload, indent=2, ensure_ascii=False)

    return server


def run_mcp_server(output_format: str = "v1") -> None:
    server = build_mcp_server(output_format=output_format)
    server.run()
