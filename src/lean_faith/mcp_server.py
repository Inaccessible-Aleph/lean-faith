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

from lean_faith.dep_slicer import (
    extract_review_cone,
    extract_review_cone_from_blocks,
    parse_single_file_blocks,
)
from lean_faith.dynamic_probes import run_dynamic_probes
from lean_faith.equiv import check_shadow_alignment, check_statement_equivalence
from lean_faith.ir import render_dealiased_declaration
from lean_faith.lean_runner import extract_file_ir, find_lake_root
from lean_faith.pipeline import AuditConfig, audit_file, audit_git_diff
from lean_faith.spec_resolver import resolve_spec_with_blueprint


def build_mcp_server():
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
        report = audit_file(Path(file_path), cfg)
        return report.model_dump_json(indent=2)

    @server.tool()
    def check_vacuity_and_negation(file_path: str, decl_name: str) -> str:
        """Fast 0-token kernel check for vacuity, falsifiability, premise ablation, and trap reachability."""
        path = Path(file_path)
        probe = extract_file_ir(path, decl_name=decl_name)
        if not probe.declarations:
            return json.dumps({"ok": False, "error": probe.error or "Declaration not found"})
        summary, findings = run_dynamic_probes(path, probe.declarations[0])
        return json.dumps(
            {
                "ok": summary.probe_status != "incomplete",
                "status": "INCOMPLETE" if summary.probe_status == "incomplete" else "COMPLETE",
                "probe_status": summary.probe_status,
                "incomplete_probes": summary.incomplete_probes,
                "incomplete_reasons": summary.incomplete_reasons,
                "decl_name": probe.declarations[0].declName,
                "probes": summary.model_dump(),
                "findings": [f.model_dump() for f in findings],
            },
            indent=2,
        )

    @server.tool()
    def extract_spec_slice(
        file_path: str,
        decl_name: str,
        dealias: bool = False,
        max_chars: int = 14000,
    ) -> str:
        """Return a token-minimal Lean Compass review cone: type + semantic local definitions (proof bodies pruned)."""
        path = Path(file_path).resolve()
        probe = extract_file_ir(path, decl_name=decl_name)
        if not probe.declarations:
            return json.dumps({"ok": False, "error": probe.error or "Declaration not found"})
        decl = probe.declarations[0]
        sig_text, defs = render_dealiased_declaration(decl, dealias=dealias)
        spec_text, spec_source, bp_node_id = resolve_spec_with_blueprint(decl, path)
        lake_root = find_lake_root(path)
        if lake_root is not None:
            cone_code, cone_summary = extract_review_cone(
                lake_root,
                lake_root,
                decl.declName,
                max_chars=max_chars,
            )
        else:
            cone_code, cone_summary = extract_review_cone_from_blocks(
                parse_single_file_blocks(path),
                decl.declName,
                max_chars=max_chars,
            )
        return json.dumps(
            {
                "ok": True,
                "decl_name": decl.declName,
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
        cfg = AuditConfig(run_probes=True, run_llm=False, check_diff_equiv=True)
        report = audit_git_diff(base_ref, Path(repo_path).resolve(), cfg)
        return report.model_dump_json(indent=2)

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


def run_mcp_server() -> None:
    server = build_mcp_server()
    server.run()
