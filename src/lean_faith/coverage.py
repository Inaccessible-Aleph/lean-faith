r"""LeanTrail-inspired 5-state Paper/Blueprint Coverage Engine + Agent Task Queue.

Combines deterministic Lean 4 kernel extraction (transitive `sorry`, untrusted axioms `LSG009`,
`@[csimp]`/`@[implemented_by]` TCB expansion `LSG010`, and Guard-Aware rules `LSG001`-`LSG015`)
with `verso-blueprint` / LaTeX / Markdown paper items to produce:
  1. Five-state coverage matrix:
       - `Formalized`     : Lean declaration exists, 0 sorry, 0 untrusted/TCB taint, semantically clean
       - `Partial`        : Proof started or incomplete, OR TCB/axiom tainted, OR semantic/vacuity defect
       - `Statement only` : Lean statement exists with `sorry` (pre-proof stub)
       - `Blueprint only` : Tracked in Verso/LaTeX Blueprint, Lean declaration not yet written
       - `Missing`        : Present in source paper with no Blueprint node and no Lean declaration
  2. Dependency-ordered Agent Task Queue (`--export-tasks tasks.json`) for Claude Code / Codex CLI / Antigravity.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field
from rich.console import Console
from rich.panel import Panel
from rich.table import Table

from lean_faith import __version__
from lean_faith.ir import DeclAuditResult, Severity
from lean_faith.pipeline import AuditConfig, audit_path
from lean_faith.spec_resolver import (
    BlueprintNode,
    collect_project_blueprint_nodes,
)

CoverageState = Literal["Formalized", "Partial", "Statement only", "Blueprint only", "Missing"]

_STATE_STYLE = {
    "Formalized": "bold green",
    "Partial": "yellow",
    "Statement only": "cyan",
    "Blueprint only": "magenta",
    "Missing": "bold red",
}

_TASK_PRIORITY = {
    "Partial": 1,
    "Statement only": 2,
    "Blueprint only": 3,
    "Missing": 4,
}


class PaperItem(BaseModel):
    item_id: str
    kind: str
    title: str
    informal_text: str = ""
    source: str = "paper"
    declared_lean_decls: list[str] = Field(default_factory=list)
    uses: list[str] = Field(default_factory=list)
    in_blueprint: bool = False


class CoverageItemResult(BaseModel):
    item_id: str
    kind: str
    title: str
    state: CoverageState
    tcb_tainted: bool = False
    matched_decls: list[str] = Field(default_factory=list)
    uses: list[str] = Field(default_factory=list)
    finding_rules: list[str] = Field(default_factory=list)
    max_severity: str = "none"
    evidence: str = ""
    next_action: str = ""


class CoverageReport(BaseModel):
    tool: str = "lean-faith"
    version: str = __version__
    target: str
    paper_source: str | None = None
    total_items: int = 0
    counts: dict[str, int] = Field(default_factory=dict)
    items: list[CoverageItemResult] = Field(default_factory=list)
    errors: list[str] = Field(default_factory=list)


def _normalize_id(s: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", s.lower())


def _extract_latex_paper_items(content: str, source: str) -> list[PaperItem]:
    """Extract ALL LaTeX theorem/lemma/proposition/corollary/definition environments (even without `\\lean{}`)."""
    env_pat = re.compile(
        r"\\begin\{(theorem|lemma|proposition|corollary|claim|definition)\}(?:\[([^\]]*)\])?(.*?)\\end\{\1\}",
        re.DOTALL | re.IGNORECASE,
    )
    items: list[PaperItem] = []
    for idx, m in enumerate(env_pat.finditer(content)):
        kind = m.group(1).lower()
        opt_title = (m.group(2) or "").strip()
        block = m.group(3)
        lean_matches = re.findall(r"\\lean\{([^}]*)\}", block)
        decls = [s.strip() for grp in lean_matches for s in grp.split(",") if s.strip()]
        label_m = re.search(r"\\label\{([^}]*)\}", block)
        uses_matches = re.findall(r"\\uses\{([^}]*)\}", block)
        uses = [s.strip() for grp in uses_matches for s in grp.split(",") if s.strip()]
        cleaned = re.sub(r"\\(lean|leanok|uses|label)\{[^}]*\}", "", block).strip()
        cleaned = re.sub(r"\s+", " ", cleaned)
        item_id = label_m.group(1).strip() if label_m else (decls[0] if decls else f"{kind}_{idx + 1}")
        title = opt_title or item_id
        items.append(
            PaperItem(
                item_id=item_id,
                kind=kind,
                title=title,
                informal_text=cleaned[:1200],
                source=source,
                declared_lean_decls=decls,
                uses=uses,
                in_blueprint=bool(decls or uses),
            )
        )
    return items


def _extract_markdown_paper_items(content: str, source: str) -> list[PaperItem]:
    """Extract theorem/lemma/definition headings from a Markdown spec or paper outline."""
    items: list[PaperItem] = []
    lines = content.splitlines()
    pat = re.compile(
        r"^#{1,6}\s+(?:(Theorem|Lemma|Proposition|Corollary|Claim|Definition)\b[:.\s-]*)?(.*)$",
        re.IGNORECASE,
    )
    for idx, line in enumerate(lines):
        m = pat.match(line.strip())
        if not m:
            continue
        kind = (m.group(1) or "statement").lower()
        rest = m.group(2).strip("` ")
        if not m.group(1) and not re.search(r"\b(thm|lem|prop|def|cor)\b", rest, re.IGNORECASE):
            continue
        body_lines: list[str] = []
        for j in range(idx + 1, len(lines)):
            if re.match(r"^#{1,6}\s+", lines[j].strip()):
                break
            body_lines.append(lines[j])
        body = " ".join(x.strip() for x in body_lines if x.strip())[:1200]
        lean_hint = re.findall(r"`([A-Za-z_][A-Za-z0-9_.']*)`", rest)
        item_id = lean_hint[0] if lean_hint else re.sub(r"\s+", "_", rest[:48]).strip("_") or f"{kind}_{idx}"
        items.append(
            PaperItem(
                item_id=item_id,
                kind=kind,
                title=rest or item_id,
                informal_text=body,
                source=source,
                declared_lean_decls=lean_hint,
                in_blueprint=False,
            )
        )
    return items


def _blueprint_node_to_item(node: BlueprintNode) -> PaperItem:
    return PaperItem(
        item_id=node.node_id,
        kind=node.title.lower() if node.title.lower() in ("theorem", "lemma", "proposition", "corollary", "definition") else "blueprint",
        title=node.title,
        informal_text=node.informal_text[:1200],
        source=node.source,
        declared_lean_decls=list(node.lean_decls),
        uses=list(node.uses),
        in_blueprint=True,
    )


def extract_paper_items(target_path: Path, paper_path: Path | None = None) -> list[PaperItem]:
    """Collect paper & Blueprint items from `verso-blueprint`, `blueprint/`, and/or `--paper`."""
    items_by_id: dict[str, PaperItem] = {}
    for bp_node in collect_project_blueprint_nodes(target_path):
        it = _blueprint_node_to_item(bp_node)
        items_by_id[it.item_id] = it

    if paper_path is not None and paper_path.is_file():
        content = paper_path.read_text(encoding="utf-8", errors="replace")
        src = f"paper:{paper_path.name}"
        extracted = (
            _extract_latex_paper_items(content, src)
            if paper_path.suffix.lower() in (".tex", ".ltx")
            else _extract_markdown_paper_items(content, src)
        )
        for it in extracted:
            if it.item_id in items_by_id:
                # Merge richer informal text/title without losing blueprint status
                existing = items_by_id[it.item_id]
                if not existing.informal_text and it.informal_text:
                    existing.informal_text = it.informal_text
            else:
                items_by_id[it.item_id] = it
    return list(items_by_id.values())


def _match_item_to_results(item: PaperItem, results: list[DeclAuditResult]) -> list[DeclAuditResult]:
    """Deterministic multi-stage matching from a PaperItem to audited Lean declarations."""
    matched: list[DeclAuditResult] = []
    seen: set[str] = set()

    def _add(r: DeclAuditResult) -> None:
        if r.decl_name not in seen:
            seen.add(r.decl_name)
            matched.append(r)

    # 1. Exact Blueprint node ID match or declared `\lean{...}` match
    for r in results:
        if r.blueprint_node_id and r.blueprint_node_id == item.item_id:
            _add(r)
            continue
        short = r.decl_name.split(".")[-1]
        for ref in item.declared_lean_decls:
            if ref in (r.decl_name, short) or ref.endswith("." + short) or r.decl_name.endswith("." + ref):
                _add(r)
                break

    if matched:
        return matched

    # 2. Normalized identifier match against item_id / title
    want_norms = {_normalize_id(item.item_id)}
    if item.title and len(item.title) <= 64:
        want_norms.add(_normalize_id(item.title))
    want_norms.discard("")
    for r in results:
        short_norm = _normalize_id(r.decl_name.split(".")[-1])
        full_norm = _normalize_id(r.decl_name)
        if len(short_norm) >= 5 and (short_norm in want_norms or full_norm in want_norms):
            _add(r)
    return matched


def audit_paper_coverage(
    target_path: Path,
    paper_path: Path | None = None,
    run_probes: bool = False,
    run_llm: bool = False,
    model: str = "deepseek-chat",
    judge_model: str | None = None,
    provider: str | None = None,
    base_url: str | None = None,
) -> CoverageReport:
    """Compute the LeanTrail 5-state coverage matrix enriched with TCB & semantic findings."""
    items = extract_paper_items(target_path, paper_path=paper_path)
    audit_cfg = AuditConfig(
        run_probes=run_probes,
        run_llm=run_llm,
        model=model,
        judge_model=judge_model,
        provider=provider,
        base_url=base_url,
    )
    report = audit_path(target_path, audit_cfg)

    counts: dict[str, int] = {
        "Formalized": 0,
        "Partial": 0,
        "Statement only": 0,
        "Blueprint only": 0,
        "Missing": 0,
    }
    cov_items: list[CoverageItemResult] = []

    for item in items:
        matched = _match_item_to_results(item, report.results)
        if not matched:
            state: CoverageState = "Blueprint only" if item.in_blueprint else "Missing"
            action = (
                f"Create Lean 4 statement stub(s) for `{', '.join(item.declared_lean_decls) or item.item_id}` "
                "and run `lean-faith audit` before proving."
                if item.in_blueprint
                else f"Add Blueprint entry and formalize `{item.title}` in Lean 4."
            )
            counts[state] += 1
            cov_items.append(
                CoverageItemResult(
                    item_id=item.item_id,
                    kind=item.kind,
                    title=item.title,
                    state=state,
                    uses=item.uses,
                    evidence=f"Source: {item.source} (no matching Lean declaration found)",
                    next_action=action,
                )
            )
            continue

        all_findings = [f for r in matched for f in r.findings]
        rules = sorted({f.rule_id for f in all_findings})
        tcb_tainted = any(f.rule_id in ("LSG009", "LSG010", "EXT-COMPARATOR") for f in all_findings)
        severe_defect = any(
            f.severity.rank() >= Severity.HIGH.rank()
            and f.rule_id in ("LSG201", "LSG202", "LSG204", "LSG301", "LSG302")
            for f in all_findings
        )
        all_pre_proof = all(r.lifecycle_stage == "pre-proof" for r in matched)
        any_pre_proof = any(r.lifecycle_stage == "pre-proof" for r in matched)
        any_incomplete = any(r.probe_status == "incomplete" for r in matched)
        max_sev = (
            max((f.severity for f in all_findings), key=lambda s: s.rank()).value
            if all_findings
            else ("incomplete" if any_incomplete else "pass")
        )

        if all_pre_proof:
            state = "Statement only"
            action = (
                f"Fix specification defect(s) ({', '.join(rules)}) then prove `{', '.join(r.decl_name for r in matched)}`."
                if severe_defect
                else f"Prove sorry-stubbed declaration(s): {', '.join(r.decl_name for r in matched)}."
            )
        elif any_pre_proof or tcb_tainted or severe_defect or any_incomplete:
            state = "Partial"
            if tcb_tainted:
                action = f"Eliminate untrusted axioms / TCB expansion ({', '.join(rules)}) in {', '.join(r.decl_name for r in matched)}."
            elif severe_defect:
                action = f"Repair semantic/vacuity defect ({', '.join(rules)}) in {', '.join(r.decl_name for r in matched)}."
            elif any_incomplete:
                action = f"Re-run incomplete Layer 2 probes for {', '.join(r.decl_name for r in matched)}."
            else:
                action = f"Complete remaining sorry sub-declarations for `{item.item_id}`."
        else:
            state = "Formalized"
            action = "Done"

        counts[state] += 1
        ev_parts = [f"Matched {len(matched)} decl(s): {', '.join(r.decl_name for r in matched)}"]
        if tcb_tainted:
            ev_parts.append("TCB_TAINTED")
        if any_incomplete:
            ev_parts.append("PROBES_INCOMPLETE")
        if rules:
            ev_parts.append(f"Rules: {', '.join(rules)}")
        cov_items.append(
            CoverageItemResult(
                item_id=item.item_id,
                kind=item.kind,
                title=item.title,
                state=state,
                tcb_tainted=tcb_tainted,
                matched_decls=[r.decl_name for r in matched],
                uses=item.uses,
                finding_rules=rules,
                max_severity=max_sev,
                evidence=" | ".join(ev_parts),
                next_action=action,
            )
        )

    return CoverageReport(
        target=str(target_path),
        paper_source=str(paper_path) if paper_path else None,
        total_items=len(cov_items),
        counts=counts,
        items=cov_items,
        errors=list(report.errors),
    )


def export_agent_task_queue(report: CoverageReport) -> str:
    """Export non-Formalized items as a dependency-prioritized JSON task queue for AI coding agents."""
    formalized_ids = {it.item_id for it in report.items if it.state == "Formalized"}
    tasks: list[dict[str, object]] = []
    for it in report.items:
        if it.state == "Formalized":
            continue
        unmet_deps = [u for u in it.uses if u not in formalized_ids]
        ready = len(unmet_deps) == 0
        tasks.append(
            {
                "item_id": it.item_id,
                "title": it.title,
                "state": it.state,
                "ready": ready,
                "tcb_tainted": it.tcb_tainted,
                "priority_rank": 0 if it.tcb_tainted else _TASK_PRIORITY.get(it.state, 5),
                "matched_decls": it.matched_decls,
                "unmet_dependencies": unmet_deps,
                "finding_rules": it.finding_rules,
                "next_action": it.next_action,
            }
        )
    tasks.sort(key=lambda t: (not bool(t["ready"]), int(t["priority_rank"]), str(t["item_id"])))
    payload = {
        "tool": report.tool,
        "version": report.version,
        "target": report.target,
        "total_tasks": len(tasks),
        "ready_tasks": sum(1 for t in tasks if t["ready"]),
        "coverage_counts": report.counts,
        "tasks": tasks,
    }
    return json.dumps(payload, indent=2, ensure_ascii=False)


def render_coverage_terminal(report: CoverageReport, console: Console | None = None) -> None:
    console = console or Console()
    summary_str = " | ".join(f"{k}: {report.counts.get(k, 0)}" for k in ("Formalized", "Partial", "Statement only", "Blueprint only", "Missing"))
    console.print(
        Panel(
            f"[bold]lean-faith v{report.version} Coverage Matrix[/bold] | Target: [cyan]{report.target}[/cyan]\n{summary_str}",
            expand=False,
        )
    )
    for err in report.errors:
        console.print(f"[bold red]ERROR:[/bold red] {err}")
    if not report.items:
        console.print("[dim]No Blueprint or paper items found (pass `--paper <file.tex|.md>` or ensure `blueprint/` exists).[/dim]")
        return

    table = Table(show_header=True, header_style="bold")
    table.add_column("Item ID", style="bold")
    table.add_column("State")
    table.add_column("Lean Decl(s)")
    table.add_column("Evidence / Next Action")
    for it in report.items:
        st_style = _STATE_STYLE.get(it.state, "white")
        badge = " [bold red][TCB][/bold red]" if it.tcb_tainted else ""
        table.add_row(
            it.item_id,
            f"[{st_style}]{it.state}[/{st_style}]{badge}",
            ", ".join(it.matched_decls) or "—",
            f"{it.evidence}\n[dim]Next: {it.next_action}[/dim]",
        )
    console.print(table)


def render_coverage_markdown(report: CoverageReport) -> str:
    lines = [
        f"## `lean-faith` Paper/Blueprint Coverage Matrix (`{report.target}`)",
        "",
        " | ".join(
            f"**{k}**: `{report.counts.get(k, 0)}`"
            for k in ("Formalized", "Partial", "Statement only", "Blueprint only", "Missing")
        ),
        "",
    ]
    if report.errors:
        lines.append("> **Audit Errors Encountered:**")
        for err in report.errors:
            lines.append(f"> - {err}")
        lines.append("")
    lines.extend([
        "| Item | State | Lean Declaration(s) | Rules | Next Action |",
        "| --- | --- | --- | --- | --- |",
    ])
    for it in report.items:
        tcb = " `[TCB_TAINTED]`" if it.tcb_tainted else ""
        decls = ", ".join(f"`{d}`" for d in it.matched_decls) or "—"
        rules = ", ".join(f"`{r}`" for r in it.finding_rules) or "—"
        lines.append(f"| `{it.item_id}` | `{it.state}`{tcb} | {decls} | {rules} | {it.next_action} |")
    return "\n".join(lines)
