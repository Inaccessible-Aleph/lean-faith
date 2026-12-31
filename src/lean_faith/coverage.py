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
from lean_faith.audit_policy import resolve_effective_policy
from lean_faith.audit_result import (
    AuditReportV2,
    CheckStatus,
    CompletenessStatus,
    TargetKind,
    TargetResolutionStatus,
    canonical_digest,
    make_declaration_ref,
    normalize_rel_path,
)
from lean_faith.ir import AuditReport, DeclAuditResult, Severity
from lean_faith.pipeline import AuditConfig, AuditRequest, audit_v2_with_v1
from lean_faith.report_compat import extract_display_status, project_v1
from lean_faith.spec_resolver import (
    BlueprintNode,
    collect_project_blueprint_nodes,
)
from lean_faith.target_resolution import (
    TargetIndex,
    TargetIndexEntry,
    resolve_targets,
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
    missing_refs: list[str] = Field(default_factory=list)
    ambiguous_refs: list[str] = Field(default_factory=list)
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
    request_ok: bool = True
    completeness: str = "complete"
    scope: str = "configured"
    alignment: str = "not_requested"
    max_severity: str | None = None
    exit_code: int = 0
    empty_reason: str | None = None
    legacy_unverified: bool = False
    incomplete_reasons: list[str] = Field(default_factory=list)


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


def _build_coverage_index(
    results: list[DeclAuditResult],
    base_root: Path | None = None,
) -> tuple[TargetIndex, dict[str, DeclAuditResult]]:
    proj = (base_root.name if base_root is not None else "") or "lean-faith"
    entries: list[TargetIndexEntry] = []
    by_tid: dict[str, DeclAuditResult] = {}
    seen_tids: dict[str, int] = {}

    for r in results:
        raw_fp = Path(r.file_path)
        if base_root is not None:
            try:
                rel = normalize_rel_path(raw_fp.resolve().relative_to(base_root.resolve()).as_posix())
            except ValueError:
                rel = normalize_rel_path(raw_fp.name)
        else:
            rel = normalize_rel_path(raw_fp.name or "unknown.lean")
        snap = canonical_digest({"path": rel, "fp": r.fingerprint}, namespace="cov_snapshot")
        td = canonical_digest({"decl": r.decl_name, "type": r.pretty_type}, namespace="decl_type")
        ref = make_declaration_ref(
            project=proj,
            path=rel,
            snapshot=snap,
            full_name=r.decl_name,
            type_digest=td,
            snapshot_complete=(r.probe_status != "incomplete"),
        )
        cnt = seen_tids.get(ref.target_id, 0) + 1
        seen_tids[ref.target_id] = cnt
        if cnt > 1:
            ref = ref.model_copy(update={"target_id": f"{ref.target_id}_{cnt}"})
        by_tid[ref.target_id] = r
        entries.append(
            TargetIndexEntry(
                target=ref,
                file_path=raw_fp,
                full_name=r.decl_name,
                short_name=r.decl_name.rsplit(".", 1)[-1],
                excluded=False,
            )
        )
    entries.sort(key=lambda e: (e.target.path or "", e.full_name or "", e.target.target_id))
    return TargetIndex(project=proj, entries=entries), by_tid


def _resolve_item_references(
    item: PaperItem,
    results: list[DeclAuditResult],
    *,
    index: TargetIndex | None = None,
    by_tid: dict[str, DeclAuditResult] | None = None,
) -> tuple[list[DeclAuditResult], list[str], list[str]]:
    """Resolve explicit Lean references strictly without suffix or title guessing.

    Returns ``(matched_results, missing_refs, ambiguous_refs)``.
    When ``item.declared_lean_decls`` is present, every reference is checked individually
    via :func:`target_resolution.resolve_targets` and title guessing is disabled.
    """
    if index is None or by_tid is None:
        index, by_tid = _build_coverage_index(results)

    matched: list[DeclAuditResult] = []
    seen_keys: set[tuple[str, str]] = set()
    missing_refs: list[str] = []
    ambiguous_refs: list[str] = []

    def _add(r: DeclAuditResult) -> None:
        key = (r.file_path, r.decl_name)
        if key not in seen_keys:
            seen_keys.add(key)
            matched.append(r)

    if item.declared_lean_decls:
        resolutions, _ = resolve_targets(item.declared_lean_decls, index)
        for res in resolutions:
            if res.status == TargetResolutionStatus.RESOLVED:
                for tid in res.matched_ids:
                    hit = by_tid.get(tid)
                    if hit is not None:
                        _add(hit)
            elif res.status == TargetResolutionStatus.AMBIGUOUS:
                ambiguous_refs.append(res.requested_name)
            else:
                missing_refs.append(res.requested_name)
        return matched, missing_refs, ambiguous_refs

    # No explicit \lean{...} references: honor exact bound Blueprint node ID first.
    for r in results:
        if r.blueprint_node_id and r.blueprint_node_id == item.item_id:
            _add(r)
    if matched:
        return matched, [], []

    # Fallback only when no explicit reference was declared and unambiguous.
    want_norms = {_normalize_id(item.item_id)}
    if item.title and len(item.title) <= 64:
        want_norms.add(_normalize_id(item.title))
    want_norms.discard("")
    norm_hits: list[DeclAuditResult] = []
    for r in results:
        short_norm = _normalize_id(r.decl_name.split(".")[-1])
        full_norm = _normalize_id(r.decl_name)
        if len(short_norm) >= 5 and (short_norm in want_norms or full_norm in want_norms):
            norm_hits.append(r)
    if len(norm_hits) == 1:
        _add(norm_hits[0])
    elif len(norm_hits) > 1:
        ambiguous_refs.append(item.item_id)
    return matched, missing_refs, ambiguous_refs


def _match_item_to_results(item: PaperItem, results: list[DeclAuditResult]) -> list[DeclAuditResult]:
    """Backwards-compatible helper returning strictly matched declarations for ``item``."""
    matched, _, _ = _resolve_item_references(item, results)
    return matched


def _collect_incomplete_decl_names(report_v2: AuditReportV2) -> dict[str, list[str]]:
    """Map incomplete/error required checks (including non-L2) onto declaration names."""
    targets_by_id = {t.target_id: t for t in report_v2.targets}
    by_decl: dict[str, list[str]] = {}
    for chk in report_v2.checks:
        if not chk.required or chk.status not in {CheckStatus.INCOMPLETE, CheckStatus.ERROR}:
            continue
        detail = "; ".join(chk.reasons) if chk.reasons else (chk.reason_code or chk.status.value)
        label = f"{chk.layer.value}:{chk.check_kind} ({detail})"
        for tid in chk.target_ids:
            tref = targets_by_id.get(tid)
            if tref is None:
                continue
            names: list[str] = []
            if tref.full_name:
                names.append(tref.full_name)
            if tref.kind == TargetKind.JOINT:
                for mid in tref.member_ids:
                    mt = targets_by_id.get(mid)
                    if mt is not None and mt.full_name:
                        names.append(mt.full_name)
            elif tref.kind == TargetKind.DIFF_PAIR and tref.head_id in targets_by_id:
                ht = targets_by_id[tref.head_id]
                if ht.full_name:
                    names.append(ht.full_name)
            for nm in dict.fromkeys(names):
                by_decl.setdefault(nm, [])
                if label not in by_decl[nm]:
                    by_decl[nm].append(label)
    return by_decl


def consume(
    report_v2: AuditReportV2,
    target_path: Path,
    paper_path: Path | None = None,
    *,
    base_v1: AuditReport | None = None,
    requested_mode: str = "auto",
) -> CoverageReport:
    """Consume a sealed :class:`AuditReportV2` into a LeanTrail 5-state coverage matrix."""
    _ = requested_mode
    items = extract_paper_items(target_path, paper_path=paper_path)
    status = extract_display_status(report_v2)
    report = project_v1(report_v2, base_v1=base_v1)
    inc_by_decl = _collect_incomplete_decl_names(report_v2)
    is_legacy = bool(status["legacy_unverified"])
    is_fatal = report_v2.decision.completeness == CompletenessStatus.FATAL

    counts: dict[str, int] = {
        "Formalized": 0,
        "Partial": 0,
        "Statement only": 0,
        "Blueprint only": 0,
        "Missing": 0,
    }
    cov_items: list[CoverageItemResult] = []

    base_root = target_path if target_path.is_dir() else target_path.parent
    cov_index, cov_by_tid = _build_coverage_index(report.results, base_root=base_root)

    for item in items:
        matched, missing_refs, ambiguous_refs = _resolve_item_references(
            item,
            report.results,
            index=cov_index,
            by_tid=cov_by_tid,
        )
        if not matched:
            state: CoverageState = "Blueprint only" if item.in_blueprint else "Missing"
            if ambiguous_refs:
                ev_msg = f"Source: {item.source} (ambiguous reference(s): {', '.join(ambiguous_refs)})"
                action = (
                    f"Disambiguate Lean reference(s) `{', '.join(ambiguous_refs)}` using full qualified names."
                )
            else:
                ev_msg = f"Source: {item.source} (no matching Lean declaration found)"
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
                    missing_refs=missing_refs,
                    ambiguous_refs=ambiguous_refs,
                    uses=item.uses,
                    evidence=ev_msg,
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
        extra_inc_labels = [
            lbl for r in matched for lbl in inc_by_decl.get(r.decl_name, [])
        ]
        any_incomplete = (
            any(r.probe_status == "incomplete" for r in matched)
            or bool(extra_inc_labels)
            or is_legacy
            or is_fatal
        )
        has_missing_or_ambig = bool(missing_refs or ambiguous_refs)
        max_sev = (
            max((f.severity for f in all_findings), key=lambda s: s.rank()).value
            if all_findings
            else ("incomplete" if (any_incomplete or has_missing_or_ambig) else "pass")
        )

        if has_missing_or_ambig:
            state = "Partial"
            gap_parts: list[str] = []
            if missing_refs:
                gap_parts.append(f"missing: {', '.join(missing_refs)}")
            if ambiguous_refs:
                gap_parts.append(f"ambiguous: {', '.join(ambiguous_refs)}")
            action = f"Resolve remaining Lean reference(s) for `{item.item_id}` ({'; '.join(gap_parts)})."
        elif all_pre_proof:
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
            elif is_legacy:
                action = f"Re-run live audit for {', '.join(r.decl_name for r in matched)} (legacy_unverified)."
            elif extra_inc_labels:
                action = f"Re-run incomplete checks ({', '.join(dict.fromkeys(extra_inc_labels))}) for {', '.join(r.decl_name for r in matched)}."
            elif any_incomplete:
                action = f"Re-run incomplete checks for {', '.join(r.decl_name for r in matched)}."
            else:
                action = f"Complete remaining sorry sub-declarations for `{item.item_id}`."
        else:
            state = "Formalized"
            action = "Done"

        counts[state] += 1
        ev_parts = [f"Matched {len(matched)} decl(s): {', '.join(r.decl_name for r in matched)}"]
        if missing_refs:
            ev_parts.append(f"MISSING_REFS: {', '.join(missing_refs)}")
        if ambiguous_refs:
            ev_parts.append(f"AMBIGUOUS_REFS: {', '.join(ambiguous_refs)}")
        if tcb_tainted:
            ev_parts.append("TCB_TAINTED")
        if is_legacy:
            ev_parts.append("LEGACY_UNVERIFIED")
        if extra_inc_labels:
            ev_parts.append(f"CHECKS_INCOMPLETE: {', '.join(dict.fromkeys(extra_inc_labels))}")
        elif any(r.probe_status == "incomplete" for r in matched):
            ev_parts.append("PROBES_INCOMPLETE")
        elif is_fatal:
            ev_parts.append("AUDIT_FATAL")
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
                missing_refs=missing_refs,
                ambiguous_refs=ambiguous_refs,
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
        request_ok=bool(status["request_ok"]),
        completeness=str(status["completeness"]),
        scope=str(status["scope"]),
        alignment=str(status["alignment"]),
        max_severity=status["max_severity"],
        exit_code=int(status["exit_code"]),
        empty_reason=status["empty_reason"],
        legacy_unverified=is_legacy,
        incomplete_reasons=list(status["incomplete_reasons"]),
    )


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
    audit_cfg = AuditConfig(
        run_probes=run_probes,
        run_llm=run_llm,
        model=model,
        judge_model=judge_model,
        provider=provider,
        base_url=base_url,
    )
    policy = resolve_effective_policy(command="audit", fail_on="none")
    req = AuditRequest(target=target_path, config=audit_cfg, mode="audit")
    report_v2, base_v1 = audit_v2_with_v1(req, policy)
    mode = "llm" if run_llm else ("kernel" if run_probes else "static")
    return consume(
        report_v2,
        target_path,
        paper_path=paper_path,
        base_v1=base_v1,
        requested_mode=mode,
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
    req_lbl = "OK" if report.request_ok else "FATAL"
    comp_lbl = report.completeness.upper()
    if report.scope == "STATIC_ONLY":
        comp_lbl += " (STATIC_ONLY)"
    if report.legacy_unverified:
        comp_lbl += " [LEGACY_UNVERIFIED]"
    risk_lbl = report.max_severity.upper() if report.max_severity else "NONE"
    status_line = (
        f"Request: {req_lbl} | Completeness: {comp_lbl} | "
        f"Risk: {risk_lbl} | Alignment: {report.alignment} | Exit: {report.exit_code}"
    )
    console.print(
        Panel(
            f"[bold]lean-faith v{report.version} Coverage Matrix[/bold] | Target: [cyan]{report.target}[/cyan]\n"
            f"{status_line}\n{summary_str}",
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
    comp_lbl = report.completeness.upper()
    if report.scope == "STATIC_ONLY":
        comp_lbl += " (STATIC_ONLY)"
    if report.legacy_unverified:
        comp_lbl += " (legacy_unverified)"
    lines = [
        f"## `lean-faith` Paper/Blueprint Coverage Matrix (`{report.target}`)",
        "",
        f"- **Request status**: `{'OK' if report.request_ok else 'FATAL'}` | "
        f"**Completeness**: `{comp_lbl}` | "
        f"**Risk**: `{(report.max_severity or 'none').upper()}` | "
        f"**Alignment**: `{report.alignment}` | "
        f"**Exit**: `{report.exit_code}`",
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
