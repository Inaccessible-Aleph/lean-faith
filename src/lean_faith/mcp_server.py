"""Read-only MCP Server for Codex CLI / Claude Code / Antigravity integration.

Exposes five token-efficient, strictly read-only tools:
  1. `audit_declaration` — full Layers 0-2 (+ optional Layer 3) semantic audit on a declaration
  2. `check_vacuity_and_negation` — fast 0-token kernel vacuity, falsifiability, ablation & reachability
  3. `extract_spec_slice` — compact signature + expanded local definitions (proof bodies stripped)
  4. `check_equivalence` — machine-checked `BEq+` / ShadowBench bidirectional equivalence check
  5. `audit_project_diff` — declaration-level incremental git diff audit with BASE-vs-HEAD equivalence
"""

from __future__ import annotations

import json
from pathlib import Path

from lean_faith.dynamic_probes import run_dynamic_probes
from lean_faith.equiv import check_statement_equivalence
from lean_faith.ir import render_dealiased_declaration
from lean_faith.lean_runner import extract_file_ir
from lean_faith.pipeline import AuditConfig, audit_file, audit_git_diff


def run_mcp_server() -> None:
    try:
        from mcp.server.fastmcp import FastMCP
    except ImportError as exc:
        raise RuntimeError(
            "MCP extra is not installed. Run `uv sync --extra mcp` to enable `lean-faith mcp`."
        ) from exc

    server = FastMCP("lean-faith")

    @server.tool()
    def audit_declaration(
        file_path: str,
        decl_name: str,
        spec_text: str | None = None,
        use_llm: bool = False,
        dealias: bool = True,
        verify_witness: bool = False,
    ) -> str:
        """Audit a Lean 4 theorem declaration (works on sorry-stubbed and proved theorems)."""
        cfg = AuditConfig(
            decl_name=decl_name,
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
                "ok": True,
                "decl_name": probe.declarations[0].declName,
                "probes": summary.model_dump(),
                "findings": [f.model_dump() for f in findings],
            },
            indent=2,
        )

    @server.tool()
    def extract_spec_slice(file_path: str, decl_name: str, dealias: bool = False) -> str:
        """Return a token-minimal slice: declaration type + expanded local definitions only."""
        probe = extract_file_ir(Path(file_path), decl_name=decl_name)
        if not probe.declarations:
            return json.dumps({"ok": False, "error": probe.error or "Declaration not found"})
        decl = probe.declarations[0]
        sig_text, defs = render_dealiased_declaration(decl, dealias=dealias)
        return json.dumps(
            {
                "ok": True,
                "decl_name": decl.declName,
                "uses_sorry": decl.usesSorry,
                "docstring": decl.docstring,
                "signature": sig_text,
                "local_defs": defs,
                "ast_signals": decl.astSignals.model_dump(),
            },
            indent=2,
        )

    @server.tool()
    def check_equivalence(
        candidate_prop: str,
        reference_prop: str,
        context_file: str | None = None,
    ) -> str:
        """Check whether two Lean 4 statements are EQUIVALENT, STRONGER, WEAKER, or SEPARATED in the kernel."""
        res = check_statement_equivalence(
            candidate_prop=candidate_prop,
            reference_prop=reference_prop,
            context_file=Path(context_file) if context_file else None,
        )
        return res.model_dump_json(indent=2)

    @server.tool()
    def audit_project_diff(repo_path: str, base_ref: str = "origin/main") -> str:
        """Audit only newly added or semantically modified Lean 4 declarations since `base_ref`."""
        cfg = AuditConfig(run_probes=True, run_llm=False, check_diff_equiv=True)
        report = audit_git_diff(base_ref, Path(repo_path).resolve(), cfg)
        return report.model_dump_json(indent=2)

    server.run()
