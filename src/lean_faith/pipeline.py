"""End-to-end 4-layer audit orchestrator with batch extraction, config/suppressions,
declaration-level git diff + automatic BASE-vs-HEAD equivalence checking, and external gates.
"""

from __future__ import annotations

import re
import threading
from dataclasses import dataclass
from pathlib import Path

from lean_faith.cache import VerdictCache
from lean_faith.config import (
    FileSuppressions,
    ProjectConfig,
    detect_inline_suppression_weakening,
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
from lean_faith.equiv import (
    check_diff_def_preservation,
    check_diff_statement_preservation_batch,
    check_statement_equivalence,
)
from lean_faith.git_diff import (  # noqa: F401
    _extract_base_snapshots,
    _read_git_blob,
    audit_git_diff,
    get_changed_lean_files,
    get_changed_lean_files_with_status,
)
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DeclIR,
    DynamicProbeSummary,
    EquivalenceResult,
    ExcludedConstIR,
    Finding,
    LLMVerdict,
    LocalDefIR,
    ProbeOutput,
    ReviewConeSummary,
    SCIDimension,
    Severity,
    compute_fingerprint,
    compute_trust_digest,
)
from lean_faith.joint_roots import _audit_joint_roots  # noqa: F401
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
    ignore_inline_suppressions: bool = False
    ignore_repo_config: bool = False
    allow_empty: bool = False
    strict: bool = False


_NON_SUPPRESSIBLE_RULES = frozenset({"LSG017", "LSG018", "LSG019", "LSG020", "LSG207", "LSG208", "LSG209", "LSG210"})


def _make_kernel_tc_bypass_finding(lines: list[int], file_path: Path) -> Finding:
    line_str = ", ".join(f"L{ln}" for ln in lines) if lines else "file"
    return Finding(
        rule_id="LSG018",
        layer="L1-static",
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.HYGIENE,
        sci_category="H-KernelTCBypass",
        title="Kernel type checking bypassed via `set_option debug.skipKernelTC true`",
        detail=(
            "The Lean option `debug.skipKernelTC` disables kernel proof verification and allows "
            "proving arbitrary false statements (e.g. `False` / `2 + 2 = 5`) with zero axioms. "
            "lean-faith blocked this option during extraction and flagged the file as CRITICAL."
        ),
        evidence=f"{file_path.name} ({line_str}): debug.skipKernelTC",
        machine_verified=True,
    )


def _make_missed_source_decl_finding(missed: list[str], file_path: Path) -> Finding:
    summary = ", ".join(missed[:8])
    return Finding(
        rule_id="LSG020",
        layer="L1-static",
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.HYGIENE,
        sci_category="H-SourceDeclMissedFromAudit",
        title="Source declaration elaborated but was missing from the audited declaration list",
        detail=(
            "Hard coverage invariant failed: one or more source theorem/example declarations "
            "elaborated cleanly in Lean 4 yet did not enter the audited declaration list. "
            "Failing closed to prevent silent audit gaps."
        ),
        evidence=f"{file_path.name}: {summary}",
        machine_verified=True,
    )


def _make_meta_exec_blocked_finding(blocked: list[str], file_path: Path) -> Finding:
    summary = ", ".join(blocked[:8])
    return Finding(
        rule_id="LSG019",
        layer="L1-static",
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.HYGIENE,
        sci_category="H-UntrustedMetaExec",
        title="Untrusted elaboration-time meta-IO command blocked (`run_cmd`/`run_tac`/`initialize`/`elab`)",
        detail=(
            "Lean metaprogramming commands (`run_cmd`, `run_meta`, `run_tac`, `initialize`, "
            "`elab`, `elab_rules`, or custom elaborator attributes) can execute arbitrary IO "
            "during elaboration. lean-faith blocked execution of these commands and flagged the "
            "file as CRITICAL."
        ),
        evidence=f"{file_path.name}: {summary}",
        machine_verified=True,
    )


def apply_config_and_suppressions(
    decl_name: str,
    findings: list[Finding],
    project_cfg: ProjectConfig,
    file_sup: FileSuppressions,
    ignore_inline: bool = False,
) -> tuple[list[Finding], list[str]]:
    """Apply `lean-faith.toml` rule overrides and inline `-- lean-faith: ignore` suppressions."""
    kept: list[Finding] = []
    suppressed: list[str] = []

    for f in findings:
        rid = f.rule_id.upper()
        if rid not in _NON_SUPPRESSIBLE_RULES:
            if rid in project_cfg.disabled_rules or (
                not ignore_inline and file_sup.is_suppressed(decl_name, rid)
            ):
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


_EXAMPLE_NAME_RE = re.compile(r"^(?:(?P<ns>.+)\.)?example@L\d+_\d+(?:#\d+)?$")


def _is_example_decl_name(name: str, kind: str = "") -> bool:
    return kind == "example" or bool(_EXAMPLE_NAME_RE.match(name))


def _example_signature_key(decl: DeclIR) -> tuple[str, str]:
    m = _EXAMPLE_NAME_RE.match(decl.declName)
    ns = (m.group("ns") or "") if m else ""
    sig = re.sub(r"\s+", " ", (decl.probeType or decl.prettyType)).strip()
    return (ns, sig)


def _example_content_fingerprint(decl: DeclIR, spec_text: str | None = None) -> str:
    """Line-number-independent fingerprint for matching shifted anonymous `example` declarations."""
    m = _EXAMPLE_NAME_RE.match(decl.declName)
    ns = (m.group("ns") or "") if m else ""
    normalized_decl = decl.model_copy(update={"declName": f"{ns}.example" if ns else "example"})
    return compute_fingerprint(normalized_decl, spec_text=spec_text)


def _match_shifted_examples(
    base_decls: dict[str, DeclIR],
    head_decls: list[DeclIR],
) -> tuple[dict[str, DeclIR], set[str]]:
    """Match anonymous `example@L<line>_<idx>` declarations 1-to-1 between BASE and HEAD.

    Pass 1 matches exact `declName` hits; Pass 2 matches remaining BASE and HEAD examples
    by `(namespace, normalized_type_signature)` so line shifts from edits earlier in the file
    neither trigger false `LSG208` deletions nor force redundant re-probing, while genuine
    example deletions or signature alterations remain flagged.
    """
    head_ex = [d for d in head_decls if _is_example_decl_name(d.declName, d.kind)]
    base_ex = {k: v for k, v in base_decls.items() if _is_example_decl_name(k, v.kind)}
    if not base_ex or not head_ex:
        return {}, set()

    head_to_base: dict[str, DeclIR] = {}
    matched_base: set[str] = set()
    head_by_name = {d.declName: d for d in head_ex}

    # Pass 1: exact name match
    for bname, bdecl in sorted(base_ex.items()):
        if bname in head_by_name:
            head_to_base[bname] = bdecl
            matched_base.add(bname)

    # Pass 2: signature multiset match for shifted line numbers
    unmatched_base_by_sig: dict[tuple[str, str], list[tuple[str, DeclIR]]] = {}
    for bname, bdecl in sorted(base_ex.items()):
        if bname in matched_base:
            continue
        unmatched_base_by_sig.setdefault(_example_signature_key(bdecl), []).append((bname, bdecl))

    for hdecl in head_ex:
        if hdecl.declName in head_to_base:
            continue
        bucket = unmatched_base_by_sig.get(_example_signature_key(hdecl))
        if bucket:
            bname, bdecl = bucket.pop(0)
            head_to_base[hdecl.declName] = bdecl
            matched_base.add(bname)

    return head_to_base, matched_base


def _decl_signature_and_defs_identical(base_d: DeclIR, head_d: DeclIR) -> bool:
    """Return True iff BASE and HEAD have identical kernel signature, explicit type, level params,
    and transitive local definitions (i.e. only docstring or proof body changed)."""
    if base_d.levelParams != head_d.levelParams:
        return False
    def norm(s: str) -> str:
        return re.sub(r"\s+", " ", s).strip()
    if norm(base_d.prettyType) != norm(head_d.prettyType):
        return False
    if norm(base_d.explicitTypeExcerpt) != norm(head_d.explicitTypeExcerpt):
        return False
    base_defs_sig = [
        (d.name, d.kind, norm(d.prettyType), norm(d.prettyBody))
        for d in sorted(base_d.localDefs, key=lambda x: x.name)
    ]
    head_defs_sig = [
        (d.name, d.kind, norm(d.prettyType), norm(d.prettyBody))
        for d in sorted(head_d.localDefs, key=lambda x: x.name)
    ]
    return base_defs_sig == head_defs_sig


def _audit_extracted_file(
    file_path: Path,
    probe: ProbeOutput,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    cache: VerdictCache | None = None,
    base_fingerprints: dict[str, str] | None = None,
    base_types: dict[str, str] | None = None,
    base_decls: dict[str, DeclIR] | None = None,
    base_defs: list[LocalDefIR] | None = None,
    base_source: str | None = None,
    is_diff_mode: bool = False,
    block_cache: dict[Path, list[DeclBlock]] | None = None,
    block_cache_lock: threading.Lock | None = None,
) -> tuple[list[DeclAuditResult], int, list[str]]:
    """Run Layers 1 -> 2 (batched) -> Diff Equiv -> Suppressions -> 3 on already-extracted IR."""
    errors: list[str] = []
    ignore_inline = cfg.ignore_inline_suppressions or cfg.strict

    if (probe.kernelTCBypass or probe.metaExecBlocked or probe.missedSourceDecls) and not probe.declarations:
        sec_findings: list[Finding] = []
        if probe.kernelTCBypass:
            sec_findings.append(_make_kernel_tc_bypass_finding(probe.kernelTCBypassLines, file_path))
        if probe.metaExecBlocked:
            sec_findings.append(_make_meta_exec_blocked_finding(probe.metaExecBlocked, file_path))
        if probe.missedSourceDecls:
            sec_findings.append(_make_missed_source_decl_finding(probe.missedSourceDecls, file_path))
            errors.append(
                f"Coverage invariant violation in {file_path.name}: missed source declaration(s) "
                f"({', '.join(probe.missedSourceDecls[:8])})"
            )
        if probe.error:
            errors.append(probe.error)
        return [
            DeclAuditResult(
                decl_name=f"<file:{file_path.name}>",
                file_path=str(file_path),
                lifecycle_stage="post-proof",
                fingerprint=f"security-block:{file_path.name}",
                pretty_type=sec_findings[0].evidence or file_path.name,
                probe_status="complete",
                findings=sec_findings,
            )
        ], 0, errors

    if not probe.ok and not probe.declarations:
        errors.append(probe.error or f"Failed to elaborate {file_path}")
        return [], 0, errors
    if probe.error:
        errors.append(probe.error)
    if probe.missedSourceDecls:
        errors.append(
            f"Coverage invariant violation in {file_path.name}: missed source declaration(s) "
            f"({', '.join(probe.missedSourceDecls[:8])})"
        )

    source_text = file_path.read_text(encoding="utf-8", errors="replace")
    results: list[DeclAuditResult] = []
    if ignore_inline:
        file_sup = FileSuppressions()
    elif is_diff_mode:
        # In PR diff mode, NEVER honor inline ignore directives newly added by the PR itself!
        # Enforce only pre-existing suppressions from `base_ref` and flag PR-added ignores as LSG017.
        base_sup = parse_inline_suppressions(base_source) if base_source else FileSuppressions()
        head_sup = parse_inline_suppressions(source_text)
        added_sups = detect_inline_suppression_weakening(base_sup, head_sup)
        if added_sups:
            results.append(
                DeclAuditResult(
                    decl_name=f"<inline-ignore:{file_path.name}>",
                    file_path=str(file_path),
                    lifecycle_stage="post-proof",
                    fingerprint=f"inline-ignore-weakened:{file_path.name}",
                    pretty_type="-- lean-faith: ignore",
                    probe_status="complete",
                    findings=[
                        Finding(
                            rule_id="LSG017",
                            layer="L1-static",
                            severity=Severity.CRITICAL,
                            sci_dimension=SCIDimension.HYGIENE,
                            sci_category="H-InlineIgnoreAddedInPR",
                            title="PR added inline `-- lean-faith: ignore` suppression directive",
                            detail=(
                                "Head branch added or broadened `-- lean-faith: ignore` directives "
                                "relative to the base branch. PR-added inline suppressions are "
                                "ignored during `lean-faith diff` and flagged as CRITICAL."
                            ),
                            evidence=f"{file_path.name}: {'; '.join(added_sups)}",
                            machine_verified=True,
                        )
                    ],
                )
            )
        file_sup = base_sup
    else:
        file_sup = parse_inline_suppressions(source_text)
    probe_timeout = cfg.probe_timeout_s if cfg.probe_timeout_s is not None else project_cfg.probe_timeout_s

    # Diff-mode checks for DELETED theorems (LSG208) and ALTERED/DELETED definitions (LSG209)
    head_ex_to_base: dict[str, DeclIR] = {}
    matched_base_ex: set[str] = set()
    if base_decls is not None:
        head_ex_to_base, matched_base_ex = _match_shifted_examples(base_decls, probe.declarations)
        head_decl_names = {d.declName for d in probe.declarations}
        for bname, bdecl in sorted(base_decls.items()):
            if bname not in head_decl_names and bname not in matched_base_ex:
                results.append(
                    DeclAuditResult(
                        decl_name=bname,
                        file_path=str(file_path),
                        lifecycle_stage="post-proof",
                        fingerprint=f"deleted:{bname}",
                        pretty_type=bdecl.prettyType,
                        probe_status="complete",
                        findings=[
                            Finding(
                                rule_id="LSG208",
                                layer="L2-probe",
                                severity=Severity.CRITICAL,
                                sci_dimension=SCIDimension.SEMANTIC,
                                sci_category="S-TheoremDeletedInPR",
                                title="Existing theorem/specification was deleted or renamed in PR",
                                detail=(
                                    f"Declaration `{bname}` existed on the base branch (`{bdecl.prettyType}`) "
                                    "but is no longer present in HEAD. Verify that an obligation was not "
                                    "silently dropped."
                                ),
                                evidence=f"Missing in HEAD: {bname} : {bdecl.prettyType}",
                                machine_verified=True,
                            )
                        ],
                    )
                )

    if is_diff_mode:
        # Flag any brand-new unproven `Prop`-typed `axiom` introduced in HEAD (even in axiom-only files)
        base_def_names = {d.name for d in (base_defs or [])}
        audited_decl_names = {r.decl_name for r in results}
        for hdef in probe.definitions:
            if (
                hdef.kind == "prop_axiom"
                and hdef.name not in base_def_names
                and hdef.name not in audited_decl_names
            ):
                results.append(
                    DeclAuditResult(
                        decl_name=hdef.name,
                        file_path=str(file_path),
                        lifecycle_stage="post-proof",
                        fingerprint=f"new-prop-axiom:{hdef.name}",
                        pretty_type=hdef.prettyType,
                        probe_status="complete",
                        findings=[
                            Finding(
                                rule_id="LSG009",
                                layer="L1-static",
                                severity=Severity.CRITICAL,
                                sci_dimension=SCIDimension.HYGIENE,
                                sci_category="H-UntrustedCustomAxiomInPR",
                                title=f"PR introduced a new unproven `Prop` axiom `{hdef.name}`",
                                detail=(
                                    f"New `Prop`-typed axiom `{hdef.name} : {hdef.prettyType}` was added in this PR. "
                                    "Unproven `Prop` axioms can inject `False` or arbitrary claims into downstream proofs."
                                ),
                                evidence=f"axiom {hdef.name} : {hdef.prettyType}",
                                machine_verified=True,
                            )
                        ],
                    )
                )
    else:
        # In regular `audit`, flag standalone unproven `Prop`-typed `axiom` declarations that are
        # not already reported via a theorem in the same file (e.g., assumption-only files like
        # `FLT/Assumptions/Mazur.lean` or unused axioms alongside clean theorems).
        referenced_axioms = {
            ax for d in probe.declarations for ax in d.astSignals.untrustedAxioms
        }
        for hdef in probe.definitions:
            if hdef.kind != "prop_axiom":
                continue
            if cfg.decl_name and hdef.name != cfg.decl_name and not hdef.name.endswith("." + cfg.decl_name):
                continue
            already_reported = (
                hdef.name in referenced_axioms
                or any(
                    ax.endswith("." + hdef.name) or hdef.name.endswith("." + ax)
                    for ax in referenced_axioms
                )
            )
            if already_reported:
                continue
            ax_findings, ax_sup = apply_config_and_suppressions(
                decl_name=hdef.name,
                findings=[
                    Finding(
                        rule_id="LSG009",
                        layer="L1-static",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.HYGIENE,
                        sci_category="H-UntrustedCustomAxiom",
                        title=f"Standalone unproven `Prop` axiom `{hdef.name}`",
                        detail=(
                            f"Standalone `Prop`-typed axiom `{hdef.name} : {hdef.prettyType}` is declared "
                            "without proof. Unproven `Prop` axioms extend the logical trust base and can "
                            "introduce inconsistency or unverified assumptions."
                        ),
                        evidence=f"axiom {hdef.name} : {hdef.prettyType}",
                        machine_verified=True,
                    )
                ],
                project_cfg=project_cfg,
                file_sup=file_sup,
                ignore_inline=ignore_inline,
            )
            results.append(
                DeclAuditResult(
                    decl_name=hdef.name,
                    file_path=str(file_path),
                    lifecycle_stage="post-proof",
                    fingerprint=f"prop-axiom:{hdef.name}",
                    pretty_type=hdef.prettyType,
                    probe_status="complete",
                    findings=ax_findings,
                    suppressed_rules=ax_sup,
                )
            )

    if base_defs is not None and base_source is not None:
        def_issues = check_diff_def_preservation(
            base_defs=base_defs,
            head_defs=probe.definitions,
            base_source=base_source,
            head_source=source_text,
            file_path=file_path,
            timeout_s=probe_timeout,
            allow_meta_exec=project_cfg.allow_metaprogramming,
        )
        for status, dname, evidence in def_issues:
            is_del = status == "DELETED"
            results.append(
                DeclAuditResult(
                    decl_name=dname,
                    file_path=str(file_path),
                    lifecycle_stage="post-proof",
                    fingerprint=f"def-{status.lower()}:{dname}",
                    pretty_type=evidence,
                    probe_status="complete",
                    findings=[
                        Finding(
                            rule_id="LSG209",
                            layer="L2-probe",
                            severity=Severity.CRITICAL,
                            sci_dimension=SCIDimension.SEMANTIC,
                            sci_category="S-DefinitionDeletedInPR" if is_del else "S-DefinitionAlteredInPR",
                            title=(
                                f"Definition `{dname}` was deleted in PR"
                                if is_del
                                else f"Definition `{dname}` semantics altered in PR (possible hollowing)"
                            ),
                            detail=(
                                f"Project definition `{dname}` changed relative to base branch and "
                                "Lean could not prove definitional/extensional equivalence. Altering "
                                "or hollowing definitions can silently invalidate downstream theorems."
                            ),
                            evidence=evidence,
                            machine_verified=True,
                        )
                    ],
                )
            )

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
        base_d = (base_decls.get(decl.declName) if base_decls else None) or head_ex_to_base.get(decl.declName)
        trust_changed = (
            base_d is not None and compute_trust_digest(decl) != compute_trust_digest(base_d)
        )
        exact_fp_unchanged = (
            base_fingerprints is not None and base_fingerprints.get(decl.declName) == fp
        )
        shifted_ex_unchanged = False
        if not exact_fp_unchanged and decl.declName in head_ex_to_base and base_d is not None:
            base_spec_text, _ = resolve_spec(
                decl=base_d,
                file_path=file_path,
                explicit_spec_path=cfg.spec_path,
                inline_spec_text=cfg.inline_spec,
            )
            shifted_ex_unchanged = (
                _example_content_fingerprint(decl, spec_text=spec_text)
                == _example_content_fingerprint(base_d, spec_text=base_spec_text)
            )
        if (
            (exact_fp_unchanged or shifted_ex_unchanged)
            and not trust_changed
            and not probe.kernelTCBypass
            and not probe.metaExecBlocked
        ):
            skipped_unchanged += 1
            continue
        active_decls.append((decl, spec_text, spec_source, bp_node_id, fp))

    if not active_decls:
        if probe.kernelTCBypass or probe.metaExecBlocked:
            sec_findings_empty: list[Finding] = []
            if probe.kernelTCBypass:
                sec_findings_empty.append(_make_kernel_tc_bypass_finding(probe.kernelTCBypassLines, file_path))
            if probe.metaExecBlocked:
                sec_findings_empty.append(_make_meta_exec_blocked_finding(probe.metaExecBlocked, file_path))
            results.append(
                DeclAuditResult(
                    decl_name=f"<file:{file_path.name}>",
                    file_path=str(file_path),
                    lifecycle_stage="post-proof",
                    fingerprint=f"security-block:{file_path.name}",
                    pretty_type=sec_findings_empty[0].evidence or file_path.name,
                    probe_status="complete",
                    findings=sec_findings_empty,
                )
            )
        return results, skipped_unchanged, errors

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
            allow_meta_exec=project_cfg.allow_metaprogramming,
        )
    else:
        batch_probes = {
            d.declName: (DynamicProbeSummary(ran=False, probe_status="skipped"), [])
            for d, _, _, _, _ in active_decls
        }

    # Batch BASE-vs-HEAD semantic equivalence checks ONCE per file (instead of once per modified decl)
    diff_eq_by_decl: dict[str, EquivalenceResult] = {}
    if cfg.check_diff_equiv and base_decls and base_source is not None:
        batch_diff_pairs: list[tuple[DeclIR, DeclIR]] = []
        for decl, _, _, _, _ in active_decls:
            if decl.declName not in base_decls:
                continue
            b_decl = base_decls[decl.declName]
            if _decl_signature_and_defs_identical(b_decl, decl):
                diff_eq_by_decl[decl.declName] = EquivalenceResult(
                    relation="EQUIVALENT",
                    forward_proved=True,
                    backward_proved=True,
                    separated_proved=False,
                    sa_pass=True,
                    sa_pass_soft=1.0,
                    shadow_results=[True],
                    elapsed_ms=0,
                    note=(
                        "Identical kernel signature, explicit type, and local definitions "
                        "(only docstring or proof body changed)."
                    ),
                )
            else:
                batch_diff_pairs.append((b_decl, decl))
        if batch_diff_pairs:
            diff_eq_by_decl.update(
                check_diff_statement_preservation_batch(
                    pairs=batch_diff_pairs,
                    base_source=base_source,
                    head_source=source_text,
                    file_path=file_path,
                    timeout_s=probe_timeout,
                    allow_meta_exec=project_cfg.allow_metaprogramming,
                    base_file_def_names={d.name for d in (base_defs or [])},
                    head_file_def_names={d.name for d in probe.definitions},
                )
            )

    local_block_cache = block_cache if block_cache is not None else {}
    for decl, spec_text, spec_source, bp_node_id, fp in active_decls:
        lifecycle = "pre-proof" if decl.usesSorry else "post-proof"
        findings: list[Finding] = []
        if probe.kernelTCBypass:
            findings.append(_make_kernel_tc_bypass_finding(probe.kernelTCBypassLines, file_path))
        if probe.metaExecBlocked:
            findings.append(_make_meta_exec_blocked_finding(probe.metaExecBlocked, file_path))
        if probe.missedSourceDecls:
            findings.append(_make_missed_source_decl_finding(probe.missedSourceDecls, file_path))
        # Diff-mode proof regression guard: previously proved theorem/example regressed back to `sorry`
        matched_base_decl = (
            (base_decls.get(decl.declName) if base_decls else None)
            or head_ex_to_base.get(decl.declName)
        )
        if (
            is_diff_mode
            and matched_base_decl is not None
            and not matched_base_decl.usesSorry
            and decl.usesSorry
        ):
            findings.append(
                Finding(
                    rule_id="LSG210",
                    layer="L1-static",
                    severity=Severity.CRITICAL,
                    sci_dimension=SCIDimension.HYGIENE,
                    sci_category="H-ProofRegressedToSorryInPR",
                    title="Previously proved theorem regressed to `sorry` in PR",
                    detail=(
                        f"Declaration `{decl.declName}` had a complete proof on the base branch "
                        "(no `sorryAx`), but HEAD introduces `sorry`. Non-suppressible in diff mode."
                    ),
                    evidence=f"{decl.declName}: BASE usesSorry=False -> HEAD usesSorry=True",
                    machine_verified=True,
                )
            )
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

        # Automatic BASE-vs-HEAD semantic equivalence check on modified declarations (batched above)
        diff_eq: EquivalenceResult | None = None
        if cfg.check_diff_equiv and (
            (base_decls and decl.declName in base_decls)
            or (base_types and decl.declName in base_types)
        ):
            if decl.declName in diff_eq_by_decl:
                diff_eq = diff_eq_by_decl[decl.declName]
            elif base_types and decl.declName in base_types:
                diff_eq = check_statement_equivalence(
                    candidate_prop=decl.probeType or decl.prettyType,
                    reference_prop=base_types[decl.declName],
                    context_file=file_path,
                    timeout_s=probe_timeout,
                )
            if diff_eq is not None and diff_eq.relation == "WEAKER":
                findings.append(
                    Finding(
                        rule_id="LSG207",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-StatementWeakenedInPR",
                        title="Modified theorem statement is strictly WEAKER than base branch",
                        detail=(
                            "PR weakened an existing theorem statement (strictly weaker conclusion, "
                            "extra hypothesis, or `Base → Head` without `Head → Base`)."
                        ),
                        evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                        machine_verified=True,
                    )
                )
            elif diff_eq is not None and diff_eq.relation == "SEPARATED":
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
            elif diff_eq is not None and diff_eq.relation in ("INCOMPARABLE", "ERROR"):
                findings.append(
                    Finding(
                        rule_id="LSG207",
                        layer="L2-probe",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-StatementEquivalenceUnverifiedInPR",
                        title="Modified theorem statement changed and equivalence to base could not be proved",
                        detail=(
                            "An existing theorem's signature or referenced definitions changed in "
                            "this PR, and Lean could not prove equivalence (`Head ↔ Base`)."
                        ),
                        evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                        machine_verified=False,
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
            ignore_inline=ignore_inline,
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


def audit_file(file_path: Path, cfg: AuditConfig) -> AuditReport:
    """Audit all target declarations (or joint `--roots`) in a single `.lean` file."""
    target = file_path.resolve()
    project_cfg = load_project_config(
        target,
        explicit_config=cfg.config_path,
        ignore_repo_config=cfg.ignore_repo_config or cfg.strict,
    )
    probe = extract_file_ir(
        target,
        decl_name=None if cfg.roots else cfg.decl_name,
        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
        timeout_s=cfg.extract_timeout_s,
        allow_meta_exec=project_cfg.allow_metaprogramming,
    )
    report = AuditReport(
        lean_version=probe.leanVersion,
        target=str(file_path),
        excluded_constants=list(probe.excludedConstants),
    )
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
    if (
        cfg.strict
        and not cfg.allow_empty
        and probe.ok
        and not report.results
        and not report.errors
    ):
        report.errors.append(
            f"No target declarations found in '{file_path}' (--strict requires at least one audited declaration)."
        )
    _attach_external_gates(report, target, cfg)
    return report


def audit_path(target_path: Path, cfg: AuditConfig) -> AuditReport:
    """Audit a single `.lean` file or batch-audit all `.lean` files in a directory."""
    if target_path.is_file():
        return audit_file(target_path, cfg)

    project_cfg = load_project_config(
        target_path,
        explicit_config=cfg.config_path,
        ignore_repo_config=cfg.ignore_repo_config or cfg.strict,
    )
    all_lean_files = sorted(
        p for p in target_path.rglob("*.lean") if ".lake" not in p.parts
    )
    lean_files = [
        p for p in all_lean_files if not project_cfg.is_path_excluded(p, base_dir=target_path)
    ]
    combined = AuditReport(target=str(target_path))
    if not all_lean_files:
        if not cfg.allow_empty:
            combined.errors.append(
                f"No .lean files found under '{target_path}' (pass --allow-empty to permit empty directories)."
            )
        return combined
    if not lean_files:
        combined.errors.append(
            f"All {len(all_lean_files)} .lean file(s) under '{target_path}' were excluded by lean-faith.toml paths.exclude."
        )
        return combined

    import os
    from concurrent.futures import ThreadPoolExecutor

    batch_ir = extract_files_batch(
        lean_files,
        decl_name=cfg.decl_name,
        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
        timeout_s=max(cfg.extract_timeout_s, 180.0),
        allow_meta_exec=project_cfg.allow_metaprogramming,
    )
    cache = VerdictCache(cfg.cache_dir) if (cfg.run_llm and cfg.use_cache) else None
    block_cache: dict[Path, list[DeclBlock]] = {}
    block_cache_lock = threading.Lock()

    def _run_one_file(lf: Path) -> tuple[str, list[DeclAuditResult], list[ExcludedConstIR], int, list[str]]:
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
        return probe.leanVersion, res, list(probe.excludedConstants), sk, errs

    workers = min(len(lean_files), max(1, min(6, os.cpu_count() or 1)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for lver, results, excluded, skipped, errors in pool.map(_run_one_file, lean_files):
            if lver and not combined.lean_version:
                combined.lean_version = lver
            combined.results.extend(results)
            combined.excluded_constants.extend(excluded)
            combined.skipped_unchanged_decls += skipped
            combined.errors.extend(errors)
    if (
        cfg.strict
        and not cfg.allow_empty
        and not combined.results
        and not combined.errors
    ):
        combined.errors.append(
            f"No target declarations found across {len(lean_files)} .lean file(s) under '{target_path}'."
        )
    _attach_external_gates(combined, target_path, cfg)
    return combined
