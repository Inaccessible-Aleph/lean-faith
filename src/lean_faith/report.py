"""Report renderers: Rich Terminal, JSON, Markdown PR comment (with GitHub suggestion), SARIF 2.1.0, and Interactive HTML."""

from __future__ import annotations

import html
import json
from typing import Any

from rich.console import Console
from rich.panel import Panel
from rich.table import Table

from lean_faith.ir import AuditReport, DeclAuditResult, Severity
from lean_faith.spec_resolver import BlueprintNode

_SEV_STYLE = {
    Severity.CRITICAL: "bold red",
    Severity.HIGH: "red",
    Severity.WARN: "yellow",
    Severity.INFO: "cyan",
}

_SARIF_LEVEL = {
    Severity.CRITICAL: "error",
    Severity.HIGH: "error",
    Severity.WARN: "warning",
    Severity.INFO: "note",
}


def render_terminal(report: AuditReport, console: Console | None = None) -> None:
    console = console or Console()
    header = (
        f"[bold]lean-faith v{report.version}[/bold] | Target: [cyan]{report.target}[/cyan] | "
        f"Declarations: {len(report.results)} | Tokens: {report.total_tokens}"
    )
    if report.skipped_unchanged_decls:
        header += f" | Skipped unchanged: {report.skipped_unchanged_decls}"
    if report.incomplete_count:
        header += f" | [bold magenta]Incomplete: {report.incomplete_count}[/bold magenta]"
    if report.lean_version:
        header += f" | Lean: {report.lean_version}"
    console.print(Panel(header, expand=False))

    for gate_note in report.external_gate_notes:
        console.print(f"[dim]External gate: {gate_note}[/dim]")

    if report.errors:
        for err in report.errors:
            console.print(f"[bold red]ERROR:[/bold red] {err}")

    if not report.results:
        console.print("[dim]No target declarations found.[/dim]")
        return

    table = Table(show_header=True, header_style="bold")
    table.add_column("Declaration", style="bold")
    table.add_column("Stage")
    table.add_column("Risk")
    table.add_column("Findings / Verdict")

    for r in report.results:
        sev = r.max_severity
        is_inc = r.probe_status == "incomplete"
        is_skip = r.probe_status == "skipped"
        if sev is None:
            if is_inc:
                risk_str = "[bold magenta]INCOMPLETE[/bold magenta]"
            elif is_skip:
                risk_str = "[cyan]STATIC-ONLY[/cyan]"
            else:
                risk_str = "[green]PASS[/green]"
        else:
            inc_tag = " [bold magenta](INCOMPLETE)[/bold magenta]" if is_inc else ""
            risk_str = f"[{_SEV_STYLE[sev]}]{sev.value.upper()}[/{_SEV_STYLE[sev]}]{inc_tag}"

        notes: list[str] = []
        if is_inc:
            inc_list = ", ".join(r.incomplete_probes) or "unknown"
            reasons = ", ".join(r.dynamic_probes.incomplete_reasons) or "incomplete"
            notes.append(
                f"[bold magenta][INCOMPLETE][/bold magenta] Probes unfinished: {inc_list} ({reasons})"
            )
        elif is_skip:
            notes.append("[dim]Dynamic kernel probes skipped (--no-probes); L1 static checks only.[/dim]")
        if r.diff_equivalence is not None:
            notes.append(f"[bold blue][DIFF-EQUIV: {r.diff_equivalence.relation}][/bold blue] {r.diff_equivalence.note}")
        for f in r.findings:
            badge = " [bold magenta][KERNEL][/bold magenta]" if f.machine_verified else ""
            notes.append(f"[{_SEV_STYLE[f.severity]}]{f.rule_id}[/{_SEV_STYLE[f.severity]}]{badge} {f.title}")
            if f.evidence:
                notes.append(f"  [dim]{f.evidence}[/dim]")
        if r.llm_verdict.ran and r.llm_verdict.blind_translation:
            cache_tag = " (cached)" if r.llm_verdict.cached else ""
            notes.append(
                f"[dim]LLM{cache_tag}: {r.llm_verdict.verdict} — {r.llm_verdict.blind_translation[:160]}[/dim]"
            )
        if r.blueprint_node_id:
            notes.append(f"[dim]Blueprint node: {r.blueprint_node_id}[/dim]")
        if r.review_cone and r.review_cone.total_project_decls > 1:
            rc = r.review_cone
            notes.append(
                f"[dim]Review cone: {rc.review_cone_nodes}/{rc.total_project_decls} nodes "
                f"(-{rc.compression_ratio * 100:.1f}%, {rc.pruned_theorem_count} thms pruned, "
                f"{len(rc.key_local_defs)} local defs)[/dim]"
            )
        if r.suppressed_rules:
            notes.append(f"[dim]Suppressed: {', '.join(r.suppressed_rules)}[/dim]")
        if not notes:
            notes.append("[green]No semantic or vacuity issues detected.[/green]")

        table.add_row(r.decl_name, r.lifecycle_stage, risk_str, "\n".join(notes))

    console.print(table)
    if report.excluded_constants:
        by_reason: dict[str, list[str]] = {}
        for ex in report.excluded_constants:
            by_reason.setdefault(ex.reason, []).append(ex.name)
        parts = [
            f"{reason}={len(names)}"
            for reason, names in sorted(by_reason.items(), key=lambda kv: (-len(kv[1]), kv[0]))
        ]
        sample = ", ".join(f"{e.name} ({e.reason})" for e in report.excluded_constants[:6])
        more = f", +{len(report.excluded_constants) - 6} more" if len(report.excluded_constants) > 6 else ""
        console.print(
            f"[dim]Excluded non-target constants ({len(report.excluded_constants)}): "
            f"{', '.join(parts)} — e.g. {sample}{more}[/dim]"
        )


def render_markdown(report: AuditReport) -> str:
    """Render a concise GitHub PR comment Markdown summary with native `suggestion` blocks."""
    all_skipped = bool(report.results) and all(r.probe_status == "skipped" for r in report.results)
    if report.max_severity is not None:
        highest_label = (
            f"{report.max_severity.value.upper()} (INCOMPLETE)"
            if report.has_incomplete
            else report.max_severity.value.upper()
        )
    elif report.has_incomplete:
        highest_label = "INCOMPLETE"
    elif all_skipped:
        highest_label = "STATIC-ONLY"
    else:
        highest_label = "PASS"

    lines = [
        "<!-- lean-faith-report -->",
        f"## `lean-faith` Semantic Specification Audit (`{report.target}`)",
        "",
        f"- **Declarations audited**: {len(report.results)}",
        f"- **Excluded constants (metadata/provenance)**: `{len(report.excluded_constants)}`",
        f"- **Skipped unchanged (proof-only edits)**: `{report.skipped_unchanged_decls}`",
        f"- **Incomplete declarations**: `{report.incomplete_count}`",
        f"- **Highest risk**: `{highest_label}`",
        f"- **Total LLM tokens**: `{report.total_tokens}`",
        "",
    ]

    if report.external_gate_notes:
        lines.append("### External Kernel Gates")
        for n in report.external_gate_notes:
            lines.append(f"- {n}")
        lines.append("")

    if report.errors:
        lines.append("> **Errors encountered:**")
        for e in report.errors:
            lines.append(f"> - {e}")
        lines.append("")

    if not report.results:
        lines.append("_No declarations audited._")
        return "\n".join(lines)

    lines.extend([
        "| Declaration | Stage | Max Risk | Top Findings |",
        "| --- | --- | --- | --- |",
    ])
    for r in report.results:
        is_inc = r.probe_status == "incomplete"
        is_skip = r.probe_status == "skipped"
        if r.max_severity is not None:
            risk = f"{r.max_severity.value.upper()} (INCOMPLETE)" if is_inc else r.max_severity.value.upper()
        elif is_inc:
            risk = "INCOMPLETE"
        elif is_skip:
            risk = "STATIC-ONLY"
        else:
            risk = "PASS"
        summary_items: list[str] = []
        if is_inc:
            inc_list = ", ".join(r.incomplete_probes) or "unknown"
            summary_items.append(f"**INCOMPLETE**: probes did not finish (`{inc_list}`)")
        if r.diff_equivalence is not None:
            summary_items.append(f"`[DIFF: {r.diff_equivalence.relation}]`")
        for f in r.findings:
            tag = " `[MACHINE_VERIFIED]`" if f.machine_verified else ""
            summary_items.append(f"**{f.rule_id}**{tag}: {f.title}")
        finding_col = (
            "<br/>".join(summary_items)
            if summary_items
            else ("L1 static only (probes skipped)" if is_skip else "Clean")
        )
        lines.append(f"| `{r.decl_name}` | `{r.lifecycle_stage}` | `{risk}` | {finding_col} |")

    for r in report.results:
        has_cone_info = bool(r.review_cone and (r.review_cone.key_local_defs or r.review_cone.pruned_theorem_count > 0))
        if not r.findings and not r.llm_verdict.ran and r.diff_equivalence is None and not r.blueprint_node_id and not has_cone_info:
            continue
        lines.extend(["", f"<details><summary>Details for <code>{r.decl_name}</code></summary>", ""])
        lines.append(f"- **Fingerprint**: `{r.fingerprint[:24]}...`")
        lines.append(f"- **Signature**: `{r.pretty_type}`")
        if r.blueprint_node_id:
            lines.append(f"- **Blueprint Node**: `{r.blueprint_node_id}`")
        if r.review_cone:
            c = r.review_cone
            lines.append(
                f"- **Semantic Review Cone (Lean Compass)**: `{c.review_cone_nodes}/{c.total_project_decls}` nodes "
                f"(`-{c.compression_ratio * 100:.1f}%` pruned; `{c.pruned_theorem_count}` kernel-verified theorems pruned)"
            )
            if c.key_local_defs:
                lines.append("- **Priority Project Definitions to Review**:")
                for d in c.key_local_defs:
                    shadow = " `[SHADOWS STD]`" if d.shadows_standard else ""
                    lines.append(f"  - `{d.name}` ({d.kind}, `{d.file}`, depth {d.depth}){shadow}")
        if r.diff_equivalence is not None:
            lines.append(
                f"- **Base-vs-Head Equivalence**: `{r.diff_equivalence.relation}` — {r.diff_equivalence.note}"
            )
        if r.spec_text:
            lines.append(f"- **Spec ({r.spec_source})**: {r.spec_text}")
        if r.llm_verdict.ran and r.llm_verdict.blind_translation:
            lines.append(f"- **Blind Back-Translation**: {r.llm_verdict.blind_translation}")
            if r.llm_verdict.verdict == "UNDECIDABLE" and r.llm_verdict.missing_context:
                lines.append(
                    f"- **FaithAlign Missing Context (`UNDECIDABLE`)**: `{', '.join(r.llm_verdict.missing_context)}`"
                )
            if r.llm_verdict.diverging_witness:
                w = r.llm_verdict.diverging_witness
                lines.append(f"- **Diverging Witness**: {w.object_description}")
            if r.llm_verdict.suggested_lean_signature:
                lines.extend([
                    "",
                    "**Suggested Repaired Lean 4 Signature:**",
                    "```suggestion",
                    r.llm_verdict.suggested_lean_signature,
                    "```",
                ])
                if r.llm_verdict.fix_recheck and r.llm_verdict.fix_recheck.ran:
                    rc = r.llm_verdict.fix_recheck
                    badge = "L0-2 VERIFIED CLEAN" if rc.l0_2_clean else ("COMPILES WITH WARNINGS" if rc.compiles else "FAILED TO COMPILE")
                    lines.append(f"- **Fix L0-2 Re-Audit**: `{badge}` — {rc.note}")
                    if rc.unified_diff:
                        lines.extend(["```diff", rc.unified_diff, "```"])
        if r.local_defs:
            lines.append("- **Expanded Local Definitions**:")
            for d in r.local_defs:
                lines.append(f"  - `{d.name}` (`{d.alias}`): `{d.prettyBody}`")
        if r.suppressed_rules:
            lines.append(f"- **Suppressed Rules**: `{', '.join(r.suppressed_rules)}`")
        lines.append("")
        lines.append("</details>")

    if report.excluded_constants:
        lines.extend([
            "",
            f"<details><summary>Excluded non-target constants ({len(report.excluded_constants)})</summary>",
            "",
            "| Constant | Kind | Reason | Has Source Range |",
            "| --- | --- | --- | --- |",
        ])
        for ex in report.excluded_constants[:100]:
            lines.append(f"| `{ex.name}` | `{ex.kind}` | `{ex.reason}` | `{ex.hasDeclRange}` |")
        if len(report.excluded_constants) > 100:
            lines.append(f"| _... +{len(report.excluded_constants) - 100} more_ | | | |")
        lines.extend(["", "</details>"])

    return "\n".join(lines)


def render_sarif(report: AuditReport) -> str:
    """Render a SARIF 2.1.0 document for GitHub Code Scanning."""
    rules_map: dict[str, dict[str, Any]] = {}
    results_list: list[dict[str, Any]] = []

    for r in report.results:
        if r.probe_status == "incomplete":
            if "LSG900" not in rules_map:
                rules_map["LSG900"] = {
                    "id": "LSG900",
                    "name": "IncompleteProbeAudit",
                    "shortDescription": {"text": "Dynamic kernel probes did not complete"},
                    "fullDescription": {
                        "text": (
                            "One or more Layer 2 kernel probes timed out, hit maxHeartbeats, "
                            "or failed to elaborate. Unchecked declarations are never treated as PASS."
                        )
                    },
                    "properties": {"sci_dimension": "H", "layer": "L2-probe"},
                }
            inc_list = ", ".join(r.incomplete_probes) or "unknown"
            reasons = ", ".join(r.dynamic_probes.incomplete_reasons) or "incomplete"
            results_list.append(
                {
                    "ruleId": "LSG900",
                    "level": "warning",
                    "message": {
                        "text": (
                            f"[{r.decl_name}] INCOMPLETE: dynamic probes did not complete "
                            f"({inc_list}; reasons: {reasons})."
                        )
                    },
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": r.file_path.replace("\\", "/")},
                            }
                        }
                    ],
                    "properties": {
                        "declaration": r.decl_name,
                        "probe_status": "incomplete",
                        "incomplete_probes": r.incomplete_probes,
                        "fingerprint": r.fingerprint,
                    },
                }
            )
        for f in r.findings:
            if f.rule_id not in rules_map:
                rules_map[f.rule_id] = {
                    "id": f.rule_id,
                    "name": f.sci_category,
                    "shortDescription": {"text": f.title},
                    "fullDescription": {"text": f.detail},
                    "properties": {
                        "sci_dimension": f.sci_dimension.value,
                        "layer": f.layer,
                    },
                }
            msg = f"[{r.decl_name}] {f.title}. {f.detail}"
            if f.evidence:
                msg += f" Evidence: {f.evidence}"
            results_list.append(
                {
                    "ruleId": f.rule_id,
                    "level": _SARIF_LEVEL[f.severity],
                    "message": {"text": msg},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": r.file_path.replace("\\", "/")},
                            }
                        }
                    ],
                    "properties": {
                        "declaration": r.decl_name,
                        "machine_verified": f.machine_verified,
                        "fingerprint": r.fingerprint,
                    },
                }
            )

    if report.errors:
        rules_map["LSG901"] = {
            "id": "LSG901",
            "name": "AuditElaborationError",
            "shortDescription": {"text": "Lean file extraction or elaboration failed"},
            "fullDescription": {
                "text": (
                    "One or more target Lean 4 files failed to elaborate or produced fatal "
                    "audit errors. Unaudited files are reported explicitly and never treated as PASS."
                )
            },
            "properties": {"sci_dimension": "H", "layer": "L0-extract"},
        }
        for err in report.errors:
            results_list.append(
                {
                    "ruleId": "LSG901",
                    "level": "error",
                    "message": {"text": err},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": report.target.replace("\\", "/")},
                            }
                        }
                    ],
                }
            )

    sarif = {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "lean-faith",
                        "version": report.version,
                        "informationUri": "https://github.com/Inaccessible-Aleph/lean-faith",
                        "rules": list(rules_map.values()),
                    }
                },
                "results": results_list,
            }
        ],
    }
    return json.dumps(sarif, indent=2, ensure_ascii=False)


def render_html(report: AuditReport) -> str:
    """Render a zero-dependency interactive HTML audit dashboard."""
    cards: list[str] = []
    counts = {"critical": 0, "high": 0, "warn": 0, "info": 0, "incomplete": 0, "skipped": 0, "pass": 0}
    for r in report.results:
        is_inc = r.probe_status == "incomplete"
        is_skip = r.probe_status == "skipped"
        if r.max_severity is not None:
            sev_key = r.max_severity.value
        elif is_inc:
            sev_key = "incomplete"
        elif is_skip:
            sev_key = "skipped"
        else:
            sev_key = "pass"
        counts[sev_key] += 1
        findings_html = ""
        if is_inc:
            inc_list = html.escape(", ".join(r.incomplete_probes) or "unknown")
            reasons = html.escape(", ".join(r.dynamic_probes.incomplete_reasons) or "incomplete")
            findings_html += (
                f'<div class="finding sev-incomplete">'
                f'<strong>INCOMPLETE</strong> — Dynamic probes did not complete: '
                f'<code>{inc_list}</code> ({reasons})</div>'
            )
        for f in r.findings:
            badge = '<span class="badge kernel">MACHINE_VERIFIED</span>' if f.machine_verified else ""
            ev = f'<div class="ev">{html.escape(f.evidence)}</div>' if f.evidence else ""
            findings_html += (
                f'<div class="finding sev-{f.severity.value}">'
                f'<strong>{html.escape(f.rule_id)}</strong> {badge} '
                f'<span class="sci">{html.escape(f.sci_category)}</span> — '
                f'{html.escape(f.title)}{ev}</div>'
            )
        if not findings_html:
            if is_skip:
                findings_html = '<div class="finding sev-skipped">L1 static checks clean (Layer 2 kernel probes skipped).</div>'
            else:
                findings_html = '<div class="finding sev-pass">Clean — no semantic or vacuity findings.</div>'

        extra_blocks = ""
        if r.llm_verdict.ran and r.llm_verdict.blind_translation:
            extra_blocks += (
                f'<div class="diff-grid">'
                f'<div><h4>Informal Spec</h4><p>{html.escape(r.spec_text or "(none)")}</p></div>'
                f'<div><h4>Blind Back-Translation</h4><p>{html.escape(r.llm_verdict.blind_translation)}</p></div>'
                f'</div>'
            )
        if r.llm_verdict.fix_recheck and r.llm_verdict.fix_recheck.ran:
            rc = r.llm_verdict.fix_recheck
            rc_badge = "L0-2 VERIFIED CLEAN" if rc.l0_2_clean else ("COMPILES WITH WARNINGS" if rc.compiles else "FAILED")
            diff_pre = f'<pre class="sig">{html.escape(rc.unified_diff)}</pre>' if rc.unified_diff else ""
            extra_blocks += (
                f'<div class="finding sev-{"pass" if rc.l0_2_clean else "warn"}">'
                f'<strong>Fix L0-2 Re-Audit</strong> <span class="badge kernel">{rc_badge}</span> — '
                f'{html.escape(rc.note)}{diff_pre}</div>'
            )
        if r.review_cone and (r.review_cone.key_local_defs or r.review_cone.total_project_decls > 1):
            c = r.review_cone
            shadow_badge = ' <span class="pill sev-warn">SHADOWS STD</span>'
            cone_li = "".join(
                f'<li><code>{html.escape(d.name)}</code> ({html.escape(d.kind)}, '
                f'<code>{html.escape(d.file)}</code>, depth {d.depth})'
                f'{shadow_badge if d.shadows_standard else ""}</li>'
                for d in c.key_local_defs
            )
            cone_body = f"<ul>{cone_li}</ul>" if cone_li else "<p class=\"ev\">No transitive local definitions outside target.</p>"
            extra_blocks += (
                f"<details><summary>Lean Compass Review Cone ({c.review_cone_nodes}/{c.total_project_decls} nodes, "
                f"-{c.compression_ratio * 100:.1f}% pruned · {c.pruned_theorem_count} theorems pruned · "
                f"{len(c.key_local_defs)} local defs)</summary>{cone_body}</details>"
            )
        if r.local_defs:
            defs_li = "".join(
                f"<li><code>{html.escape(d.name)}</code> ({html.escape(d.alias)}): "
                f"<code>{html.escape(d.prettyBody)}</code></li>"
                for d in r.local_defs
            )
            extra_blocks += f"<details><summary>Local Definitions ({len(r.local_defs)})</summary><ul>{defs_li}</ul></details>"

        meta_pills = [f'<span class="pill">{html.escape(r.lifecycle_stage)}</span>']
        if r.blueprint_node_id:
            meta_pills.append(f'<span class="pill bp">BP: {html.escape(r.blueprint_node_id)}</span>')
        if r.review_cone and r.review_cone.total_project_decls > 1:
            c = r.review_cone
            meta_pills.append(
                f'<span class="pill cone">Cone {c.review_cone_nodes}/{c.total_project_decls} '
                f'(-{c.compression_ratio * 100:.0f}%)</span>'
            )
        pill_label = "STATIC-ONLY" if sev_key == "skipped" else sev_key.upper()
        meta_pills.append(f'<span class="pill sev-{sev_key}">{pill_label}</span>')
        if is_inc and sev_key != "incomplete":
            meta_pills.append('<span class="pill sev-incomplete">INCOMPLETE</span>')

        cards.append(
            f'<section class="card" data-sev="{sev_key}">'
            f'<div class="card-head"><h3>{html.escape(r.decl_name)}</h3>'
            f'<div>{" ".join(meta_pills)}</div></div>'
            f'<pre class="sig">{html.escape(r.pretty_type)}</pre>'
            f'{findings_html}{extra_blocks}</section>'
        )

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1"/>
<title>lean-faith Audit Report — {html.escape(report.target)}</title>
<style>
:root {{ --bg:#0d1117; --card:#161b22; --fg:#e6edf3; --muted:#8b949e; --border:#30363d;
        --crit:#f85149; --high:#ff7b72; --warn:#d29922; --info:#58a6ff; --inc:#d2a8ff; --pass:#3fb950; --kern:#bc8cff; }}
body {{ margin:0; font-family:system-ui,-apple-system,Segoe UI,sans-serif; background:var(--bg); color:var(--fg); padding:24px; }}
.wrap {{ max-width:1040px; margin:0 auto; }}
header {{ display:flex; justify-content:space-between; align-items:center; flex-wrap:wrap; gap:12px; border-bottom:1px solid var(--border); padding-bottom:16px; margin-bottom:20px; }}
.stats {{ display:flex; gap:10px; flex-wrap:wrap; margin-bottom:16px; }}
.filter-btn {{ background:var(--card); color:var(--fg); border:1px solid var(--border); padding:6px 12px; border-radius:999px; cursor:pointer; font-size:13px; }}
.filter-btn.active {{ border-color:var(--info); color:var(--info); }}
.card {{ background:var(--card); border:1px solid var(--border); border-radius:10px; padding:16px; margin-bottom:14px; }}
.card-head {{ display:flex; justify-content:space-between; align-items:center; gap:12px; }}
.card-head h3 {{ margin:0; font-size:16px; font-family:ui-monospace,Consolas,monospace; }}
.sig {{ background:#090c10; padding:10px; border-radius:6px; overflow-x:auto; font-size:13px; border:1px solid var(--border); }}
.pill {{ padding:2px 8px; border-radius:999px; font-size:11px; border:1px solid var(--border); }}
.pill.sev-critical {{ color:var(--crit); border-color:var(--crit); }}
.pill.sev-high {{ color:var(--high); border-color:var(--high); }}
.pill.sev-warn {{ color:var(--warn); border-color:var(--warn); }}
.pill.sev-incomplete {{ color:var(--inc); border-color:var(--inc); }}
.pill.sev-skipped {{ color:var(--info); border-color:var(--info); }}
.pill.sev-pass {{ color:var(--pass); border-color:var(--pass); }}
.pill.bp {{ color:var(--info); border-color:var(--info); }}
.pill.cone {{ color:var(--kern); border-color:var(--kern); }}
.finding {{ padding:8px 10px; border-left:3px solid var(--border); margin:6px 0; background:#0f141b; border-radius:4px; font-size:13px; }}
.finding.sev-critical {{ border-left-color:var(--crit); }}
.finding.sev-high {{ border-left-color:var(--high); }}
.finding.sev-warn {{ border-left-color:var(--warn); }}
.finding.sev-info {{ border-left-color:var(--info); }}
.finding.sev-incomplete {{ border-left-color:var(--inc); color:var(--inc); }}
.finding.sev-skipped {{ border-left-color:var(--info); color:var(--info); }}
.finding.sev-pass {{ border-left-color:var(--pass); color:var(--pass); }}
.badge.kernel {{ background:rgba(188,140,255,.15); color:var(--kern); padding:1px 6px; border-radius:4px; font-size:11px; }}
.sci {{ color:var(--muted); font-family:ui-monospace,monospace; font-size:12px; }}
.ev {{ color:var(--muted); margin-top:4px; font-family:ui-monospace,monospace; font-size:12px; }}
.diff-grid {{ display:grid; grid-template-columns:1fr 1fr; gap:12px; margin-top:10px; }}
.diff-grid > div {{ background:#090c10; padding:10px; border-radius:6px; border:1px solid var(--border); }}
.diff-grid h4 {{ margin:0 0 6px 0; font-size:12px; color:var(--muted); text-transform:uppercase; }}
</style>
</head>
<body>
<div class="wrap">
<header>
  <div><h1 style="margin:0;font-size:22px">lean-faith v{html.escape(report.version)} Audit Dashboard</h1>
  <div style="color:var(--muted);font-size:13px">Target: {html.escape(report.target)} · Lean {html.escape(report.lean_version or "?")} · Tokens: {report.total_tokens} · Skipped unchanged: {report.skipped_unchanged_decls}</div></div>
</header>
<div class="stats">
  <button class="filter-btn active" onclick="filterCards('all',this)">All ({len(report.results)})</button>
  <button class="filter-btn" onclick="filterCards('critical',this)">Critical ({counts['critical']})</button>
  <button class="filter-btn" onclick="filterCards('high',this)">High ({counts['high']})</button>
  <button class="filter-btn" onclick="filterCards('warn',this)">Warn ({counts['warn']})</button>
  <button class="filter-btn" onclick="filterCards('incomplete',this)">Incomplete ({counts['incomplete']})</button>
  <button class="filter-btn" onclick="filterCards('skipped',this)">Static-Only ({counts['skipped']})</button>
  <button class="filter-btn" onclick="filterCards('pass',this)">Pass ({counts['pass']})</button>
</div>
{"".join(cards)}
</div>
<script>
function filterCards(sev, btn) {{
  document.querySelectorAll('.filter-btn').forEach(b => b.classList.remove('active'));
  btn.classList.add('active');
  document.querySelectorAll('.card').forEach(c => {{
    c.style.display = (sev === 'all' || c.dataset.sev === sev) ? '' : 'none';
  }});
}}
</script>
</body>
</html>"""


def render_blueprint_summary(
    report: AuditReport,
    blueprint_nodes: list[BlueprintNode] | None = None,
) -> str:
    """Export audit findings grouped by `verso-blueprint` / LaTeX Blueprint node."""
    nodes_by_id: dict[str, BlueprintNode] = {}
    for n in blueprint_nodes or []:
        nodes_by_id[n.node_id] = n

    node_results: dict[str, list[DeclAuditResult]] = {nid: [] for nid in nodes_by_id}
    unmapped: list[DeclAuditResult] = []

    for r in report.results:
        matched_ids: list[str] = []
        if r.blueprint_node_id:
            matched_ids.append(r.blueprint_node_id)
            if r.blueprint_node_id not in node_results:
                node_results[r.blueprint_node_id] = []
        else:
            for nid, node in nodes_by_id.items():
                if node.matches_decl(r.decl_name):
                    matched_ids.append(nid)
        if not matched_ids:
            unmapped.append(r)
        else:
            for nid in dict.fromkeys(matched_ids):
                node_results[nid].append(r)

    def _decl_entry(r: DeclAuditResult) -> dict[str, Any]:
        return {
            "decl_name": r.decl_name,
            "file_path": r.file_path,
            "lifecycle_stage": r.lifecycle_stage,
            "probe_status": r.probe_status,
            "incomplete_probes": list(r.incomplete_probes),
            "max_severity": (
                r.max_severity.value
                if r.max_severity
                else (
                    "incomplete"
                    if r.probe_status == "incomplete"
                    else ("skipped" if r.probe_status == "skipped" else "pass")
                )
            ),
            "finding_rules": [f.rule_id for f in r.findings],
            "review_cone_compression": (
                r.review_cone.compression_ratio if r.review_cone else None
            ),
        }

    grouped_nodes: list[dict[str, Any]] = []
    audited_nodes = 0
    failing_nodes = 0
    for nid, decls in node_results.items():
        bp = nodes_by_id.get(nid)
        sevs = [d.max_severity for d in decls if d.max_severity is not None]
        max_sev = max(sevs, key=lambda s: s.rank()) if sevs else None
        any_inc = any(d.probe_status == "incomplete" for d in decls)
        all_skip = bool(decls) and all(d.probe_status == "skipped" for d in decls)
        if not decls:
            status = "UNAUDITED"
        elif max_sev is None:
            status = "INCOMPLETE" if any_inc else ("STATIC-ONLY" if all_skip else "PASS")
            audited_nodes += 1
        elif max_sev.rank() >= Severity.HIGH.rank():
            status = "FAIL"
            audited_nodes += 1
            failing_nodes += 1
        else:
            status = "WARN"
            audited_nodes += 1

        grouped_nodes.append(
            {
                "node_id": nid,
                "title": bp.title if bp else nid,
                "source": bp.source if bp else "declaration",
                "uses": list(bp.uses) if bp else [],
                "declared_lean_decls": list(bp.lean_decls) if bp else [d.decl_name for d in decls],
                "status": status,
                "max_severity": (
                    max_sev.value
                    if max_sev
                    else (
                        "unaudited"
                        if not decls
                        else ("incomplete" if any_inc else ("skipped" if all_skip else "pass"))
                    )
                ),
                "finding_count": sum(len(d.findings) for d in decls),
                "declarations": [_decl_entry(d) for d in decls],
            }
        )

    payload = {
        "tool": report.tool,
        "version": report.version,
        "target": report.target,
        "total_nodes": len(grouped_nodes),
        "audited_nodes": audited_nodes,
        "failing_nodes": failing_nodes,
        "nodes": grouped_nodes,
        "unmapped_declarations": [_decl_entry(r) for r in unmapped],
    }
    return json.dumps(payload, indent=2, ensure_ascii=False)
