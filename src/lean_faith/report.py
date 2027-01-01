"""Report renderers: Rich Terminal, JSON, Markdown PR comment (with GitHub suggestion), SARIF 2.1.0, and Interactive HTML."""

from __future__ import annotations

import html
import json
from dataclasses import dataclass, field
from typing import Any

from rich.console import Console
from rich.panel import Panel
from rich.table import Table

from lean_faith.audit_result import (
    AuditReportV2,
    CheckLayer,
    CheckStatus,
    CompletenessStatus,
    DiagnosticImpact,
    DispositionAction,
    ProvenanceScope,
    TargetKind,
)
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


@dataclass
class _DisplayContext:
    has_v2: bool = False
    request_ok: bool = True
    completeness: str = "complete"
    scope: str = "configured"
    alignment: str = "not_requested"
    max_severity: str | None = None
    threshold_hit: bool = False
    exit_code: int = 0
    empty_reason: str | None = None
    legacy_unverified: bool = False
    incomplete_reasons: list[str] = field(default_factory=list)
    non_l2_incomplete_by_decl: dict[str, list[str]] = field(default_factory=dict)
    alignment_by_decl: dict[str, str] = field(default_factory=dict)
    dispositions: dict[str, int] = field(default_factory=dict)
    sarif_extra_incomplete: list[dict[str, Any]] = field(default_factory=list)


def _decl_key_names_for_target(
    tid: str,
    targets_by_id: dict[str, Any],
) -> list[str]:
    tref = targets_by_id.get(tid)
    if tref is None:
        return []
    names: list[str] = []
    if tref.full_name:
        names.append(tref.full_name)
    if tref.kind == TargetKind.JOINT:
        member_names = [
            targets_by_id[mid].full_name
            for mid in tref.member_ids
            if mid in targets_by_id and targets_by_id[mid].full_name
        ]
        if member_names:
            names.append(f"joint({', '.join(member_names)})")
            names.extend(member_names)
    elif tref.kind == TargetKind.DIFF_PAIR and tref.head_id and tref.head_id in targets_by_id:
        ht = targets_by_id[tref.head_id]
        if ht.full_name and ht.full_name not in names:
            names.append(ht.full_name)
    return names


def _build_display_context(
    report: AuditReport,
    report_v2: AuditReportV2 | None,
) -> _DisplayContext:
    if report_v2 is None:
        all_skipped = bool(report.results) and all(r.probe_status == "skipped" for r in report.results)
        has_inc = report.has_incomplete
        return _DisplayContext(
            has_v2=False,
            request_ok=not (bool(report.errors) and not report.results),
            completeness="fatal" if (bool(report.errors) and not report.results) else ("incomplete" if has_inc else "complete"),
            scope="STATIC_ONLY" if all_skipped else "configured",
            alignment="not_requested",
            max_severity=report.max_severity.value if report.max_severity else None,
            legacy_unverified=any("legacy_unverified" in e for e in report.errors),
            incomplete_reasons=[
                r for res in report.results for r in res.dynamic_probes.incomplete_reasons
            ],
        )

    decision = report_v2.decision
    scope = (
        "STATIC_ONLY"
        if report_v2.provenance.scope == ProvenanceScope.STATIC_ONLY
        else report_v2.provenance.scope.value
    )
    legacy = any(d.code == "legacy_unverified" for d in report_v2.errors)
    targets_by_id = {t.target_id: t for t in report_v2.targets}
    member_to_joint: dict[str, str] = {}
    for t in report_v2.targets:
        if t.kind == TargetKind.JOINT:
            for mid in t.member_ids:
                member_to_joint[mid] = t.target_id

    non_l2_inc: dict[str, list[str]] = {}
    extra_sarif_inc: list[dict[str, Any]] = []
    inc_reasons: list[str] = []
    seen_reasons: set[str] = set()
    seen_sarif_keys: set[tuple[str | None, str]] = set()

    def _add_reason(msg: str) -> None:
        clean = msg.strip()
        if clean and clean not in seen_reasons:
            seen_reasons.add(clean)
            inc_reasons.append(clean)

    for diag in report_v2.errors:
        if diag.impact == DiagnosticImpact.INCOMPLETE:
            msg = f"[{diag.code}] {diag.message}"
            _add_reason(msg)
            uri = report.target
            if diag.target_id and diag.target_id in targets_by_id and targets_by_id[diag.target_id].path:
                uri = str(targets_by_id[diag.target_id].path)
            skey = (diag.check_id, diag.message)
            if skey not in seen_sarif_keys:
                seen_sarif_keys.add(skey)
                extra_sarif_inc.append(
                    {
                        "uri": uri.replace("\\", "/"),
                        "message": msg,
                        "properties": {
                            "code": diag.code,
                            "check_id": diag.check_id,
                            "target_id": diag.target_id,
                            "completeness": decision.completeness.value,
                            "impact": diag.impact.value,
                        },
                    }
                )
        elif diag.impact == DiagnosticImpact.FATAL:
            _add_reason(f"[{diag.code}] {diag.message}")

    for chk in report_v2.checks:
        if chk.status not in {CheckStatus.INCOMPLETE, CheckStatus.ERROR}:
            continue
        detail_parts = list(chk.reasons)
        if not detail_parts and chk.reason_code:
            detail_parts.append(chk.reason_code)
        detail = "; ".join(detail_parts) if detail_parts else chk.status.value
        tag = f"{chk.layer.value}:{chk.status.value} {chk.check_kind} ({detail})"
        _add_reason(f"[{chk.layer.value}:{chk.status.value}] {chk.check_kind} ({chk.check_id}): {detail}")

        if chk.layer != CheckLayer.L2_PROBE:
            # Map non-L2 incomplete checks onto matching declaration / joint rows.
            for tid in chk.target_ids:
                names = _decl_key_names_for_target(tid, targets_by_id)
                if tid in member_to_joint:
                    names.extend(_decl_key_names_for_target(member_to_joint[tid], targets_by_id))
                for nm in dict.fromkeys(names):
                    non_l2_inc.setdefault(nm, [])
                    if tag not in non_l2_inc[nm]:
                        non_l2_inc[nm].append(tag)

            uri = report.target
            for tid in chk.target_ids:
                tref = targets_by_id.get(tid)
                if tref is not None and tref.path:
                    uri = tref.path
                    break
            # External gates also emit a structured diagnostic for this same failure.
            if chk.layer == CheckLayer.EXTERNAL and (chk.check_id, detail) in seen_sarif_keys:
                continue
            skey = (chk.check_id, f"{chk.check_kind}:{detail}")
            if skey not in seen_sarif_keys:
                seen_sarif_keys.add(skey)
                extra_sarif_inc.append(
                    {
                        "uri": uri.replace("\\", "/"),
                        "message": f"INCOMPLETE ({chk.layer.value} / {chk.check_kind}): {detail}",
                        "properties": {
                            "check_id": chk.check_id,
                            "check_kind": chk.check_kind,
                            "layer": chk.layer.value,
                            "reason_code": chk.reason_code,
                            "reasons": list(chk.reasons),
                            "target_ids": list(chk.target_ids),
                            "completeness": decision.completeness.value,
                        },
                    }
                )

    align_by_decl: dict[str, str] = {}
    for tr in report_v2.results:
        for nm in _decl_key_names_for_target(tr.target_id, targets_by_id):
            if tr.alignment.value != "not_requested":
                align_by_decl[nm] = tr.alignment.value

    disp_counts = {"keep": 0, "suppress": 0, "deny_suppression": 0, "duplicate": 0}
    for d in decision.dispositions:
        if d.action == DispositionAction.KEEP:
            disp_counts["keep"] += 1
        elif d.action == DispositionAction.SUPPRESS:
            disp_counts["suppress"] += 1
        elif d.action == DispositionAction.DENY_SUPPRESSION:
            disp_counts["deny_suppression"] += 1
        elif d.action == DispositionAction.DUPLICATE:
            disp_counts["duplicate"] += 1

    return _DisplayContext(
        has_v2=True,
        request_ok=decision.completeness != CompletenessStatus.FATAL,
        completeness=decision.completeness.value,
        scope=scope,
        alignment=decision.alignment.value,
        max_severity=decision.max_severity.value if decision.max_severity else None,
        threshold_hit=decision.threshold_hit,
        exit_code=decision.exit_code,
        empty_reason=report_v2.empty_reason.value if report_v2.empty_reason else None,
        legacy_unverified=legacy,
        incomplete_reasons=inc_reasons,
        non_l2_incomplete_by_decl=non_l2_inc,
        alignment_by_decl=align_by_decl,
        dispositions=disp_counts,
        sarif_extra_incomplete=extra_sarif_inc,
    )


def _row_non_l2_incomplete(r: DeclAuditResult, ctx: _DisplayContext) -> list[str]:
    msgs: list[str] = []
    for key in [r.decl_name, *r.joint_roots]:
        for m in ctx.non_l2_incomplete_by_decl.get(key, []):
            if m not in msgs:
                msgs.append(m)
    return msgs


def _is_scope_row(r: DeclAuditResult) -> bool:
    return r.decl_name.startswith("<scope:") and r.decl_name.endswith(">")


def _scope_meta(r: DeclAuditResult, finding: Any = None) -> tuple[str | None, str | None]:
    if not _is_scope_row(r):
        return None, None
    scope_name = r.decl_name[len("<scope:") : -1] or "global"
    reason: str | None = None
    if finding is not None and getattr(finding, "evidence", None):
        for part in str(finding.evidence).split(";"):
            part = part.strip()
            if part.startswith("unattributed_reason="):
                reason = part.split("=", 1)[1].strip() or None
                break
    if reason is None and r.pretty_type.startswith(f"scope:{scope_name} (") and r.pretty_type.endswith(")"):
        reason = r.pretty_type[len(f"scope:{scope_name} (") : -1].strip() or None
    return scope_name, reason


def _row_alignment(r: DeclAuditResult, ctx: _DisplayContext) -> str | None:
    if r.decl_name in ctx.alignment_by_decl:
        return ctx.alignment_by_decl[r.decl_name]
    if r.joint_roots:
        jkey = f"joint({', '.join(r.joint_roots)})"
        if jkey in ctx.alignment_by_decl:
            return ctx.alignment_by_decl[jkey]
    return None


def render_terminal(
    report: AuditReport,
    console: Console | None = None,
    *,
    report_v2: AuditReportV2 | None = None,
) -> None:
    console = console or Console()
    ctx = _build_display_context(report, report_v2)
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
    if ctx.has_v2:
        req_lbl = "OK" if ctx.request_ok else "FATAL"
        comp_lbl = ctx.completeness.upper()
        if ctx.scope == "STATIC_ONLY":
            comp_lbl += " (STATIC_ONLY)"
        if ctx.legacy_unverified:
            comp_lbl += " [LEGACY_UNVERIFIED]"
        risk_lbl = ctx.max_severity.upper() if ctx.max_severity else "NONE"
        header += (
            f"\nRequest: {req_lbl} | Completeness: {comp_lbl} | "
            f"Risk: {risk_lbl} | Alignment: {ctx.alignment} | Exit: {ctx.exit_code}"
        )
        if ctx.empty_reason:
            header += f" | Empty: {ctx.empty_reason}"
    console.print(Panel(header, expand=False))

    for gate_note in report.external_gate_notes:
        console.print(f"[dim]External gate: {gate_note}[/dim]")

    if report.errors:
        for err in report.errors:
            console.print(f"[bold red]ERROR:[/bold red] {err}")

    if not report.results:
        if ctx.has_v2 and ctx.completeness == "no_changes":
            console.print("[green]NO_CHANGES: valid git diff with no pending declaration changes.[/green]")
        elif ctx.has_v2 and ctx.empty_reason == "allowed_empty":
            console.print("[dim]ALLOWED_EMPTY: no target declarations found (explicitly allowed).[/dim]")
        elif ctx.has_v2 and ctx.completeness == "fatal":
            console.print("[bold red]FATAL: audit could not complete.[/bold red]")
        elif ctx.has_v2 and ctx.completeness == "incomplete":
            console.print("[bold magenta]INCOMPLETE: audit finished with unresolved gaps.[/bold magenta]")
        else:
            console.print("[dim]No target declarations found.[/dim]")
        return

    table = Table(show_header=True, header_style="bold")
    table.add_column("Declaration", style="bold")
    table.add_column("Stage")
    table.add_column("Risk")
    table.add_column("Findings / Verdict")

    for r in report.results:
        sev = r.max_severity
        extra_inc = _row_non_l2_incomplete(r, ctx)
        is_inc = r.probe_status == "incomplete" or bool(extra_inc)
        is_skip = r.probe_status == "skipped"
        if sev is None:
            if is_inc or (ctx.has_v2 and ctx.completeness == "incomplete"):
                risk_str = "[bold magenta]INCOMPLETE[/bold magenta]"
            elif ctx.has_v2 and ctx.completeness == "fatal":
                risk_str = "[bold red]FATAL[/bold red]"
            elif ctx.legacy_unverified:
                risk_str = "[yellow]LEGACY_UNVERIFIED[/yellow]"
            elif is_skip:
                risk_str = "[cyan]STATIC-ONLY[/cyan]"
            else:
                risk_str = "[green]PASS[/green]"
        else:
            inc_tag = " [bold magenta](INCOMPLETE)[/bold magenta]" if is_inc else ""
            risk_str = f"[{_SEV_STYLE[sev]}]{sev.value.upper()}[/{_SEV_STYLE[sev]}]{inc_tag}"

        notes: list[str] = []
        if r.probe_status == "incomplete":
            inc_list = ", ".join(r.incomplete_probes) or "unknown"
            reasons = ", ".join(r.dynamic_probes.incomplete_reasons) or "incomplete"
            notes.append(
                f"[bold magenta][INCOMPLETE][/bold magenta] Probes unfinished: {inc_list} ({reasons})"
            )
        elif is_skip:
            notes.append("[dim]Dynamic kernel probes skipped (--no-probes); L1 static checks only.[/dim]")
        for inc_msg in extra_inc:
            notes.append(f"[bold magenta][INCOMPLETE][/bold magenta] {inc_msg}")
        if r.diff_equivalence is not None:
            notes.append(f"[bold blue][DIFF-EQUIV: {r.diff_equivalence.relation}][/bold blue] {r.diff_equivalence.note}")
        row_align = _row_alignment(r, ctx)
        if row_align is not None:
            notes.append(f"[dim]Alignment: {row_align}[/dim]")
        scope_name, _ = _scope_meta(r)
        if scope_name is not None:
            notes.append(f"[bold yellow][SCOPE / UNATTRIBUTED][/bold yellow] {r.pretty_type}")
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


def render_markdown(
    report: AuditReport,
    *,
    report_v2: AuditReportV2 | None = None,
) -> str:
    """Render a concise GitHub PR comment Markdown summary with native `suggestion` blocks."""
    ctx = _build_display_context(report, report_v2)
    all_skipped = bool(report.results) and all(r.probe_status == "skipped" for r in report.results)
    any_v2_inc = ctx.has_v2 and ctx.completeness == "incomplete"
    any_v2_fatal = ctx.has_v2 and ctx.completeness == "fatal"
    if report.max_severity is not None:
        if any_v2_fatal:
            highest_label = f"{report.max_severity.value.upper()} (FATAL)"
        elif report.has_incomplete or any_v2_inc:
            highest_label = f"{report.max_severity.value.upper()} (INCOMPLETE)"
        else:
            highest_label = report.max_severity.value.upper()
    elif any_v2_fatal:
        highest_label = "FATAL"
    elif report.has_incomplete or any_v2_inc:
        highest_label = "INCOMPLETE"
    elif ctx.has_v2 and ctx.completeness == "no_changes":
        highest_label = "NO_CHANGES"
    elif ctx.legacy_unverified:
        highest_label = "LEGACY_UNVERIFIED"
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
    ]
    if ctx.has_v2:
        comp_desc = ctx.completeness.upper()
        if ctx.scope == "STATIC_ONLY":
            comp_desc += " (STATIC_ONLY)"
        if ctx.legacy_unverified:
            comp_desc += " (legacy_unverified)"
        lines.extend([
            f"- **Request status**: `{'OK' if ctx.request_ok else 'FATAL'}`",
            f"- **Audit completeness**: `{comp_desc}`",
            f"- **Alignment**: `{ctx.alignment}`",
            f"- **Decision exit code**: `{ctx.exit_code}`",
        ])
        if ctx.empty_reason:
            lines.append(f"- **Empty reason**: `{ctx.empty_reason}`")
        if ctx.dispositions.get("suppress") or ctx.dispositions.get("duplicate") or ctx.dispositions.get("deny_suppression"):
            lines.append(
                f"- **Dispositions**: `keep={ctx.dispositions['keep']}, "
                f"suppress={ctx.dispositions['suppress']}, "
                f"duplicate={ctx.dispositions['duplicate']}, "
                f"deny_suppression={ctx.dispositions['deny_suppression']}`"
            )
    lines.append("")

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
        if ctx.has_v2 and ctx.completeness == "no_changes":
            lines.append("_NO_CHANGES: valid git diff with no pending declaration changes._")
        elif ctx.has_v2 and ctx.empty_reason == "allowed_empty":
            lines.append("_ALLOWED_EMPTY: no declarations audited (explicitly allowed)._")
        elif ctx.has_v2 and ctx.completeness == "fatal":
            lines.append("_FATAL: audit could not complete._")
        elif ctx.has_v2 and ctx.completeness == "incomplete":
            lines.append("_INCOMPLETE: audit finished with unresolved gaps._")
        else:
            lines.append("_No declarations audited._")
        return "\n".join(lines)

    lines.extend([
        "| Declaration | Stage | Max Risk | Top Findings |",
        "| --- | --- | --- | --- |",
    ])
    for r in report.results:
        extra_inc = _row_non_l2_incomplete(r, ctx)
        is_inc = r.probe_status == "incomplete" or bool(extra_inc)
        is_skip = r.probe_status == "skipped"
        if r.max_severity is not None:
            risk = f"{r.max_severity.value.upper()} (INCOMPLETE)" if is_inc else r.max_severity.value.upper()
        elif is_inc or any_v2_inc:
            risk = "INCOMPLETE"
        elif any_v2_fatal:
            risk = "FATAL"
        elif ctx.legacy_unverified:
            risk = "LEGACY_UNVERIFIED"
        elif is_skip:
            risk = "STATIC-ONLY"
        else:
            risk = "PASS"
        summary_items: list[str] = []
        if r.probe_status == "incomplete":
            inc_list = ", ".join(r.incomplete_probes) or "unknown"
            summary_items.append(f"**INCOMPLETE**: probes did not finish (`{inc_list}`)")
        for inc_msg in extra_inc:
            summary_items.append(f"**INCOMPLETE**: {inc_msg}")
        if r.diff_equivalence is not None:
            summary_items.append(f"`[DIFF: {r.diff_equivalence.relation}]`")
        row_align = _row_alignment(r, ctx)
        if row_align is not None:
            summary_items.append(f"`[ALIGN: {row_align}]`")
        scope_name, _ = _scope_meta(r)
        if scope_name is not None:
            summary_items.append(f"`[SCOPE / UNATTRIBUTED: {r.pretty_type}]`")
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


def _ensure_lsg900_rule(rules_map: dict[str, dict[str, Any]]) -> None:
    if "LSG900" not in rules_map:
        rules_map["LSG900"] = {
            "id": "LSG900",
            "name": "IncompleteProbeAudit",
            "shortDescription": {"text": "Audit check did not complete"},
            "fullDescription": {
                "text": (
                    "One or more required audit checks (Layer 2 probes, diff equivalence, "
                    "witness verification, LLM audit, or external gates) timed out, hit "
                    "resource limits, or did not complete. Unchecked items are never treated as PASS."
                )
            },
            "properties": {"sci_dimension": "H", "layer": "L2-probe"},
        }


def render_sarif(
    report: AuditReport,
    *,
    report_v2: AuditReportV2 | None = None,
) -> str:
    """Render a SARIF 2.1.0 document for GitHub Code Scanning."""
    ctx = _build_display_context(report, report_v2)
    rules_map: dict[str, dict[str, Any]] = {}
    results_list: list[dict[str, Any]] = []
    emitted_inc_msgs: set[str] = set()
    emitted_err_msgs: set[str] = set()

    for r in report.results:
        if r.probe_status == "incomplete":
            _ensure_lsg900_rule(rules_map)
            inc_list = ", ".join(r.incomplete_probes) or "unknown"
            reasons = ", ".join(r.dynamic_probes.incomplete_reasons) or "incomplete"
            msg_text = (
                f"[{r.decl_name}] INCOMPLETE: dynamic probes did not complete "
                f"({inc_list}; reasons: {reasons})."
            )
            emitted_inc_msgs.add(msg_text)
            results_list.append(
                {
                    "ruleId": "LSG900",
                    "level": "warning",
                    "message": {"text": msg_text},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": (r.file_path or report.target).replace("\\", "/")},
                            }
                        }
                    ],
                    "properties": {
                        "declaration": r.decl_name,
                        "probe_status": "incomplete",
                        "incomplete_probes": r.incomplete_probes,
                        "incomplete_reasons": r.dynamic_probes.incomplete_reasons,
                        "completeness": ctx.completeness,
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
            scope_name, scope_reason = _scope_meta(r, f)
            msg = f"[{r.decl_name}] {f.title}. {f.detail}"
            if f.evidence:
                msg += f" Evidence: {f.evidence}"
            if scope_name is not None:
                props: dict[str, Any] = {
                    "declaration": None,
                    "scope": scope_name,
                    "unattributed": True,
                    "unattributed_reason": scope_reason,
                    "machine_verified": f.machine_verified,
                    "fingerprint": r.fingerprint,
                    "completeness": ctx.completeness,
                    "alignment": ctx.alignment,
                }
                locations: list[dict[str, Any]] = [
                    {
                        "logicalLocations": [
                            {
                                "name": r.decl_name,
                                "fullyQualifiedName": r.decl_name,
                                "kind": "scope",
                            }
                        ]
                    }
                ]
            else:
                props = {
                    "declaration": r.decl_name,
                    "machine_verified": f.machine_verified,
                    "fingerprint": r.fingerprint,
                    "completeness": ctx.completeness,
                    "alignment": ctx.alignment,
                }
                locations = [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": (r.file_path or report.target).replace("\\", "/")},
                        }
                    }
                ]
            if r.diff_equivalence is not None and f.rule_id.upper() == "LSG207":
                props["diff_relation"] = r.diff_equivalence.relation
                props["separated_proved"] = r.diff_equivalence.separated_proved
                props["structural_risk"] = r.diff_equivalence.structural_risk
            results_list.append(
                {
                    "ruleId": f.rule_id,
                    "level": _SARIF_LEVEL[f.severity],
                    "message": {"text": msg},
                    "locations": locations,
                    "properties": props,
                }
            )

    # Preserve non-L2 incomplete checks and v2 incomplete diagnostics in SARIF
    # alongside any effective risk findings.
    for item in ctx.sarif_extra_incomplete:
        if item["message"] in emitted_inc_msgs:
            continue
        emitted_inc_msgs.add(item["message"])
        _ensure_lsg900_rule(rules_map)
        results_list.append(
            {
                "ruleId": "LSG900",
                "level": "warning",
                "message": {"text": item["message"]},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": item["uri"]},
                        }
                    }
                ],
                "properties": item["properties"],
            }
        )

    if report.errors:
        rules_map["LSG901"] = {
            "id": "LSG901",
            "name": "AuditElaborationError",
            "shortDescription": {"text": "Lean file extraction, elaboration, or audit error"},
            "fullDescription": {
                "text": (
                    "One or more target Lean 4 files failed to elaborate or produced audit "
                    "errors. Unaudited or incomplete items are reported explicitly and never treated as PASS."
                )
            },
            "properties": {"sci_dimension": "H", "layer": "L0-extract"},
        }
        for err in report.errors:
            if err in emitted_err_msgs or err in emitted_inc_msgs:
                continue
            emitted_err_msgs.add(err)
            results_list.append(
                {
                    "ruleId": "LSG901",
                    "level": "warning" if (ctx.has_v2 and ctx.completeness == "incomplete" and not err.startswith("[extract_failed]")) else "error",
                    "message": {"text": err},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": report.target.replace("\\", "/")},
                            }
                        }
                    ],
                    "properties": {
                        "completeness": ctx.completeness,
                        "legacy_unverified": ctx.legacy_unverified,
                    },
                }
            )

    if ctx.has_v2 and ctx.completeness == "incomplete" and not any(
        item["ruleId"] in ("LSG900", "LSG901") for item in results_list
    ):
        _ensure_lsg900_rule(rules_map)
        results_list.append(
            {
                "ruleId": "LSG900",
                "level": "warning",
                "message": {"text": f"Audit completeness is INCOMPLETE for {report.target}."},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": report.target.replace("\\", "/")},
                        }
                    }
                ],
                "properties": {
                    "completeness": ctx.completeness,
                    "incomplete_reasons": ctx.incomplete_reasons,
                },
            }
        )

    run_obj: dict[str, Any] = {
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
    if ctx.has_v2:
        run_obj["properties"] = {
            "schema_version": report_v2.schema_version if report_v2 is not None else "1.0",
            "request_ok": ctx.request_ok,
            "completeness": ctx.completeness,
            "scope": ctx.scope,
            "max_severity": ctx.max_severity,
            "alignment": ctx.alignment,
            "threshold_hit": ctx.threshold_hit,
            "exit_code": ctx.exit_code,
            "empty_reason": ctx.empty_reason,
            "legacy_unverified": ctx.legacy_unverified,
            "incomplete_reasons": ctx.incomplete_reasons,
        }

    sarif = {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [run_obj],
    }
    return json.dumps(sarif, indent=2, ensure_ascii=False)


def render_html(
    report: AuditReport,
    *,
    report_v2: AuditReportV2 | None = None,
) -> str:
    """Render a zero-dependency interactive HTML audit dashboard."""
    ctx = _build_display_context(report, report_v2)
    cards: list[str] = []
    counts = {"critical": 0, "high": 0, "warn": 0, "info": 0, "incomplete": 0, "skipped": 0, "pass": 0}
    any_v2_inc = ctx.has_v2 and ctx.completeness == "incomplete"
    any_v2_fatal = ctx.has_v2 and ctx.completeness == "fatal"
    for r in report.results:
        extra_inc = _row_non_l2_incomplete(r, ctx)
        is_inc = r.probe_status == "incomplete" or bool(extra_inc)
        is_skip = r.probe_status == "skipped"
        if r.max_severity is not None:
            sev_key = r.max_severity.value
        elif is_inc or any_v2_inc or any_v2_fatal or ctx.legacy_unverified:
            sev_key = "incomplete"
        elif is_skip:
            sev_key = "skipped"
        else:
            sev_key = "pass"
        counts[sev_key] += 1
        findings_html = ""
        if r.probe_status == "incomplete":
            inc_list = html.escape(", ".join(r.incomplete_probes) or "unknown")
            reasons = html.escape(", ".join(r.dynamic_probes.incomplete_reasons) or "incomplete")
            findings_html += (
                f'<div class="finding sev-incomplete">'
                f'<strong>INCOMPLETE</strong> — Dynamic probes did not complete: '
                f'<code>{inc_list}</code> ({reasons})</div>'
            )
        for inc_msg in extra_inc:
            findings_html += (
                f'<div class="finding sev-incomplete">'
                f'<strong>INCOMPLETE</strong> — {html.escape(inc_msg)}</div>'
            )
        scope_name, _ = _scope_meta(r)
        if scope_name is not None:
            findings_html += (
                f'<div class="finding sev-warn">'
                f'<strong>SCOPE / UNATTRIBUTED</strong> — {html.escape(r.pretty_type)}</div>'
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
            elif ctx.legacy_unverified:
                findings_html = '<div class="finding sev-incomplete">LEGACY_UNVERIFIED — imported report not re-verified.</div>'
            elif any_v2_inc or any_v2_fatal:
                findings_html = f'<div class="finding sev-incomplete">{html.escape(ctx.completeness.upper())} — audit did not complete cleanly.</div>'
            else:
                findings_html = '<div class="finding sev-pass">Clean — no semantic or vacuity findings.</div>'

        extra_blocks = ""
        if r.diff_equivalence is not None:
            extra_blocks += (
                f'<div class="finding sev-info">'
                f'<strong>DIFF-EQUIV: {html.escape(r.diff_equivalence.relation)}</strong> — '
                f'{html.escape(r.diff_equivalence.note)}</div>'
            )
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
        row_align = _row_alignment(r, ctx)
        if row_align is not None:
            meta_pills.append(f'<span class="pill">ALIGN: {html.escape(row_align)}</span>')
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

    status_bar = ""
    if ctx.has_v2:
        req_lbl = "OK" if ctx.request_ok else "FATAL"
        comp_lbl = ctx.completeness.upper()
        risk_lbl = ctx.max_severity.upper() if ctx.max_severity else "NONE"
        comp_cls = "sev-pass" if ctx.completeness in ("complete", "no_changes") else ("sev-critical" if ctx.completeness == "fatal" else "sev-incomplete")
        extra_pills = ""
        if ctx.scope == "STATIC_ONLY":
            extra_pills += ' <span class="pill sev-skipped">STATIC_ONLY</span>'
        if ctx.legacy_unverified:
            extra_pills += ' <span class="pill sev-incomplete">LEGACY_UNVERIFIED</span>'
        if ctx.empty_reason:
            extra_pills += f' <span class="pill">{html.escape(ctx.empty_reason)}</span>'
        status_bar = (
            f'<div class="stats">'
            f'<span class="pill">Request: {req_lbl}</span>'
            f'<span class="pill {comp_cls}">Completeness: {comp_lbl}</span>'
            f'<span class="pill">Risk: {risk_lbl}</span>'
            f'<span class="pill">Alignment: {html.escape(ctx.alignment)}</span>'
            f'<span class="pill">Exit: {ctx.exit_code}</span>'
            f'{extra_pills}</div>'
        )

    errors_banner = ""
    if report.errors:
        err_items = "".join(f"<li>{html.escape(e)}</li>" for e in report.errors)
        errors_banner = f'<div class="finding sev-critical"><strong>Diagnostics / Errors</strong><ul>{err_items}</ul></div>'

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
{status_bar}
{errors_banner}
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
    *,
    report_v2: AuditReportV2 | None = None,
) -> str:
    """Export audit findings grouped by `verso-blueprint` / LaTeX Blueprint node."""
    ctx = _build_display_context(report, report_v2)
    nodes_by_id: dict[str, BlueprintNode] = {}
    for n in blueprint_nodes or []:
        nodes_by_id[n.node_id] = n

    node_results: dict[str, list[DeclAuditResult]] = {nid: [] for nid in nodes_by_id}
    unmapped: list[DeclAuditResult] = []

    for r in report.results:
        if _is_scope_row(r):
            unmapped.append(r)
            continue
        matched_ids: list[str] = []
        if r.blueprint_node_id:
            matched_ids.append(r.blueprint_node_id)
            if r.blueprint_node_id not in node_results:
                node_results[r.blueprint_node_id] = []
        if not matched_ids:
            unmapped.append(r)
        else:
            for nid in dict.fromkeys(matched_ids):
                node_results[nid].append(r)

    def _decl_entry(r: DeclAuditResult) -> dict[str, Any]:
        extra_inc = _row_non_l2_incomplete(r, ctx)
        is_inc = r.probe_status == "incomplete" or bool(extra_inc)
        entry: dict[str, Any] = {
            "decl_name": r.decl_name,
            "file_path": r.file_path,
            "lifecycle_stage": r.lifecycle_stage,
            "probe_status": r.probe_status,
            "incomplete_probes": list(r.incomplete_probes),
            "incomplete": is_inc or (ctx.has_v2 and ctx.completeness == "incomplete"),
            "incomplete_reasons": list(dict.fromkeys([*r.dynamic_probes.incomplete_reasons, *extra_inc])),
            "max_severity": (
                r.max_severity.value
                if r.max_severity
                else (
                    "incomplete"
                    if is_inc
                    else ("skipped" if r.probe_status == "skipped" else "pass")
                )
            ),
            "finding_rules": [f.rule_id for f in r.findings],
            "review_cone_compression": (
                r.review_cone.compression_ratio if r.review_cone else None
            ),
        }
        scope_name, scope_reason = _scope_meta(r, r.findings[0] if r.findings else None)
        if scope_name is not None:
            entry["scope"] = scope_name
            entry["unattributed"] = True
            entry["unattributed_reason"] = scope_reason
        row_align = _row_alignment(r, ctx)
        if row_align is not None:
            entry["alignment"] = row_align
        return entry

    grouped_nodes: list[dict[str, Any]] = []
    audited_nodes = 0
    failing_nodes = 0
    for nid, decls in node_results.items():
        bp = nodes_by_id.get(nid)
        sevs = [d.max_severity for d in decls if d.max_severity is not None]
        max_sev = max(sevs, key=lambda s: s.rank()) if sevs else None
        any_inc = any(
            d.probe_status == "incomplete" or bool(_row_non_l2_incomplete(d, ctx))
            for d in decls
        )
        all_skip = bool(decls) and all(d.probe_status == "skipped" for d in decls)
        if not decls:
            status = "UNAUDITED"
        elif max_sev is None:
            status = (
                "INCOMPLETE"
                if (any_inc or (ctx.has_v2 and ctx.completeness in ("incomplete", "fatal")) or ctx.legacy_unverified)
                else ("STATIC-ONLY" if all_skip else "PASS")
            )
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
                "incomplete": any_inc,
                "max_severity": (
                    max_sev.value
                    if max_sev
                    else (
                        "unaudited"
                        if not decls
                        else ("incomplete" if (any_inc or ctx.legacy_unverified) else ("skipped" if all_skip else "pass"))
                    )
                ),
                "finding_count": sum(len(d.findings) for d in decls),
                "declarations": [_decl_entry(d) for d in decls],
            }
        )

    payload: dict[str, Any] = {
        "tool": report.tool,
        "version": report.version,
        "target": report.target,
        "request_ok": ctx.request_ok,
        "completeness": ctx.completeness,
        "scope": ctx.scope,
        "alignment": ctx.alignment,
        "max_severity": ctx.max_severity,
        "threshold_hit": ctx.threshold_hit,
        "exit_code": ctx.exit_code,
        "empty_reason": ctx.empty_reason,
        "legacy_unverified": ctx.legacy_unverified,
        "incomplete_reasons": ctx.incomplete_reasons,
        "errors": list(report.errors),
        "total_nodes": len(grouped_nodes),
        "audited_nodes": audited_nodes,
        "failing_nodes": failing_nodes,
        "nodes": grouped_nodes,
        "unmapped_declarations": [_decl_entry(r) for r in unmapped],
    }
    return json.dumps(payload, indent=2, ensure_ascii=False)
