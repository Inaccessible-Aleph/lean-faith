"""End-to-end 4-layer audit orchestrator with batch extraction, config/suppressions,
declaration-level git diff + automatic BASE-vs-HEAD equivalence checking, and external gates.
"""

from __future__ import annotations

import platform
import re
import threading
import uuid
from collections.abc import Collection, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Literal

from lean_faith import __version__
from lean_faith.audit_policy import decide_report, resolve_effective_policy
from lean_faith.audit_result import (
    ALLOWED_FOUNDATIONAL_AXIOMS,
    AlignmentStatus,
    AuditFacts,
    AuditReportV2,
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckSpec,
    CheckStatus,
    Claim,
    ClaimDirection,
    ClaimKind,
    ContractValidationError,
    Diagnostic,
    DiagnosticImpact,
    EmptyReason,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    FindingV2,
    ModelDetail,
    ModelStage,
    ModelVerdict,
    ObservationDetail,
    Policy,
    ProofDetail,
    ProofReceipt,
    Provenance,
    ProvenanceScope,
    RetentionPolicy,
    Suppression,
    TargetKind,
    TargetRef,
    TargetResolution,
    TargetResolutionStatus,
    TargetResult,
    Usage,
    VerificationStatus,
    build_contract_error_report,
    canonical_digest,
    compute_target_stable_key,
    make_declaration_ref,
    make_diff_pair_ref,
    make_file_ref,
    make_joint_ref,
    validate_and_freeze,
)
from lean_faith.cache import ModelCache, TargetBindingContext, VerdictCache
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
from lean_faith.dynamic_probes import probe_summary_to_check_batch, run_dynamic_probes_batch
from lean_faith.ecosystem import (
    GateExecResult,
    GateScope,
    parse_axiom_audit_json,
    parse_comparator_output,
    parse_gate,
    parse_safeverify_json,
    run_axiom_audit_gate,
    run_axiom_audit_gate_result,
    run_comparator_gate,
    run_comparator_gate_result,
    run_safeverify_gate,
    run_safeverify_gate_result,
)
from lean_faith.equiv import (
    check_diff_def_preservation,
    check_diff_statement_preservation_batch,
    check_statement_equivalence,
)
from lean_faith.git_diff import (  # noqa: F401
    DiffExecutionMeta,
    DiffFileEntry,
    GitDiffStatus,
    ResolvedDiff,
    SideSnapshot,
    _build_snapshot_overrides,
    _extract_base_snapshots,
    _read_git_blob,
    audit_git_diff,
    audit_git_diff_bundle,
    get_changed_lean_files,
    get_changed_lean_files_with_status,
    inspect_git_diff_status,
    resolve_diff,
)
from lean_faith.ir import (
    FOUNDATIONAL_AXIOMS,
    NON_SUPPRESSIBLE_RULES,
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
from lean_faith.joint_roots import JointRootRawRecord, _audit_joint_roots  # noqa: F401
from lean_faith.lean_runner import extract_file_ir, extract_files_batch, find_lake_root
from lean_faith.llm_auditor import (
    _qualified_negation_from_batch,
    run_llm_audit,
    run_llm_audit_with_evidence,
)
from lean_faith.spec_resolver import resolve_spec, resolve_spec_with_blueprint
from lean_faith.static_rules import (
    OBSERVED_STATIC_RULES,
    evaluate_static_rules,
    static_findings_to_check_batch,
)
from lean_faith.target_resolution import (
    INCOMPLETE_BATCH_SCOPE,
    JointTargetResolution,
    TargetIndex,
    TargetIndexEntry,
    build_target_index_from_probes,
    build_target_index_from_refs,
    inspect_batch_ir_coverage,
    match_decl_name_strict,
    resolve_joint_targets,
    resolve_targets,
    split_qualified_request,
)
from lean_faith.witness_lifter import VerifyEnv, _persist_proof_artifact

_ORIG_RUN_LLM_AUDIT = run_llm_audit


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
    retention: RetentionPolicy | None = None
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


_NON_SUPPRESSIBLE_RULES = NON_SUPPRESSIBLE_RULES


def _effective_cache_retention(cfg: AuditConfig) -> RetentionPolicy:
    """Resolve effective retention policy: fail closed to digest_only unless explicitly replay_allowed."""
    if cfg.retention == RetentionPolicy.REPLAY_ALLOWED:
        return RetentionPolicy.REPLAY_ALLOWED
    return RetentionPolicy.DIGEST_ONLY



def _has_qualified_diff_receipt(diff_eq: EquivalenceResult | None, direction: str) -> bool:
    """Return True iff ``diff_eq`` carries a real, kernel-qualified receipt for ``direction``."""
    if diff_eq is None or diff_eq.evidence_conflict or not diff_eq.environment_digest:
        return False
    raw = diff_eq.direction_proof_receipts.get(direction)
    if not isinstance(raw, dict):
        return False
    policy_digest = canonical_digest(sorted(FOUNDATIONAL_AXIOMS), namespace="proof_policy")
    try:
        receipt = ProofReceipt(
            formal_target_id="diff_check",
            goal_digest=str(raw["goal_digest"]),
            term_type_digest=str(raw["term_type_digest"]),
            environment_digest=str(raw["environment_digest"]),
            policy_digest=policy_digest,
            universes=[str(u) for u in (raw.get("universes") or [])],
            axioms=[str(a) for a in (raw.get("axioms") or [])],
            defeq=bool(raw.get("defeq")),
            closed=bool(raw.get("closed")),
            acyclic=bool(raw.get("acyclic")),
            axioms_complete=bool(raw.get("axioms_complete")),
            replay_ok=bool(raw.get("replay_ok")),
        )
    except Exception:
        return False
    if receipt.environment_digest != diff_eq.environment_digest:
        return False
    return len(receipt.check_qualified(ALLOWED_FOUNDATIONAL_AXIOMS)) == 0

def _make_model_cache(cfg: AuditConfig) -> ModelCache | None:
    if not (cfg.run_llm and cfg.use_cache):
        return None
    retention = _effective_cache_retention(cfg)
    if retention == RetentionPolicy.DIGEST_ONLY:
        return None
    return ModelCache(cfg.cache_dir, retention=retention)


def _resolve_model_cache(
    cache: ModelCache | VerdictCache | None,
    cfg: AuditConfig,
) -> ModelCache | None:
    """Normalize legacy VerdictCache or ModelCache handles to v2 ModelCache respecting config."""
    if not cfg.use_cache or cache is None:
        return None
    retention = _effective_cache_retention(cfg)
    if retention == RetentionPolicy.DIGEST_ONLY:
        return None
    if isinstance(cache, ModelCache):
        return cache if cache.retention == RetentionPolicy.REPLAY_ALLOWED else None
    return ModelCache(cache.cache_dir, retention=retention)


def _build_single_decl_binding(
    *,
    file_path: Path,
    decl: DeclIR,
    fp: str,
    target_ref: TargetRef | None,
) -> TargetBindingContext:
    if target_ref is not None:
        return TargetBindingContext.from_targets(target_ref.snapshot, [target_ref])
    snap, _ = _file_snapshot_digest(file_path, fallback=fp)
    skey = compute_target_stable_key(
        kind=TargetKind.DECLARATION,
        project=file_path.parent.name or "lean-faith",
        path=file_path.name,
        full_name=decl.declName,
    )
    td = canonical_digest({"decl": decl.declName, "type": decl.prettyType}, namespace="decl_type")
    return TargetBindingContext(
        snapshot=snap,
        members_by_stable_key={skey: (f"decl:{decl.declName}", snap)},
        member_type_digests={skey: td},
    )


def _run_l3_with_cache_and_evidence(
    *,
    decl: DeclIR,
    file_path: Path,
    spec_text: str | None,
    prior_findings: list[Finding],
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    cache: ModelCache | VerdictCache | None,
    binding: TargetBindingContext | None,
    cache_complete: bool,
    member_targets: Sequence[TargetRef] | None = None,
    member_decls_by_name: dict[str, DeclIR] | None = None,
    member_identity_map: dict[str, str] | None = None,
    single_target_ref: TargetRef | None = None,
    numeric_target_ref: TargetRef | None = None,
    source_bytes: bytes | None = None,
    verify_source_evidence_id: str | None = None,
    verify_check_id: str | None = None,
    context_digest: str | None = None,
) -> tuple[LLMVerdict, list[Finding], list[CheckBatch]]:
    """Shared L3 generation/replay boundary returning Protocol 2.0 verify/numeric batches."""
    retention = _effective_cache_retention(cfg)
    model_cache = _resolve_model_cache(cache, cfg) if cache_complete else None
    if run_llm_audit is not _ORIG_RUN_LLM_AUDIT:
        v, f = run_llm_audit(
            decl=decl,
            file_path=file_path,
            spec_text=spec_text,
            prior_findings=prior_findings,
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
            cache=model_cache,
            retention=retention,
            binding=binding,
            cache_complete=cache_complete,
        )
        return v, f, []
    return run_llm_audit_with_evidence(
        decl=decl,
        file_path=file_path,
        spec_text=spec_text,
        prior_findings=prior_findings,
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
        cache=model_cache,
        retention=retention,
        binding=binding,
        cache_complete=cache_complete,
        member_targets=member_targets,
        member_decls_by_name=member_decls_by_name,
        member_identity_map=member_identity_map,
        single_target_ref=single_target_ref,
        numeric_target_ref=numeric_target_ref,
        source_bytes=source_bytes,
        verify_source_evidence_id=verify_source_evidence_id,
        verify_check_id=verify_check_id,
        context_digest=context_digest,
        proof_policy_digest=canonical_digest(sorted(FOUNDATIONAL_AXIOMS), namespace="proof_policy"),
        artifact_dir=(
            (Path(cfg.cache_dir).resolve() / "proof_artifacts")
            if retention == RetentionPolicy.REPLAY_ALLOWED and cfg.cache_dir is not None
            else None
        ),
        artifact_root=(
            Path(cfg.cache_dir).resolve()
            if retention == RetentionPolicy.REPLAY_ALLOWED and cfg.cache_dir is not None
            else None
        ),
    )


def _run_l3_with_cache(
    *,
    decl: DeclIR,
    file_path: Path,
    spec_text: str | None,
    prior_findings: list[Finding],
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    cache: ModelCache | VerdictCache | None,
    binding: TargetBindingContext | None,
    cache_complete: bool,
) -> tuple[LLMVerdict, list[Finding]]:
    """Shared L3 generation/replay boundary for single-root and joint-root audits."""
    verdict, findings, _batches = _run_l3_with_cache_and_evidence(
        decl=decl,
        file_path=file_path,
        spec_text=spec_text,
        prior_findings=prior_findings,
        cfg=cfg,
        project_cfg=project_cfg,
        cache=cache,
        binding=binding,
        cache_complete=cache_complete,
    )
    return verdict, findings

_ORIG_RUN_L3_WITH_CACHE = _run_l3_with_cache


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
    resolved_targets: Sequence[TargetRef] | None = None,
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
    _, summary = extract_review_cone_from_blocks(blocks, decl_name, resolved_targets=resolved_targets)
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
        (d.name, d.kind, norm(d.prettyType), norm(d.prettyBody), d.equations)
        for d in sorted(base_d.localDefs, key=lambda x: x.name)
    ]
    head_defs_sig = [
        (d.name, d.kind, norm(d.prettyType), norm(d.prettyBody), d.equations)
        for d in sorted(head_d.localDefs, key=lambda x: x.name)
    ]
    return base_defs_sig == head_defs_sig


def _audit_extracted_file(
    file_path: Path,
    probe: ProbeOutput,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    cache: ModelCache | VerdictCache | None = None,
    base_fingerprints: dict[str, str] | None = None,
    base_types: dict[str, str] | None = None,
    base_decls: dict[str, DeclIR] | None = None,
    base_defs: list[LocalDefIR] | None = None,
    base_source: str | None = None,
    is_diff_mode: bool = False,
    block_cache: dict[Path, list[DeclBlock]] | None = None,
    block_cache_lock: threading.Lock | None = None,
    v2_collector: list[RawDeclRecord] | None = None,
    preallocated_targets: dict[str, TargetRef] | None = None,
    v2_def_collector: dict[Path, list[tuple[str, str, str]]] | None = None,
    scope_decls: Sequence[str] | None = None,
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
            if cfg.decl_name:
                _, _prop_ax_req = split_qualified_request(cfg.decl_name)
                _prop_ax_hit, _, _ = match_decl_name_strict(
                    _prop_ax_req,
                    [hd.name for hd in probe.definitions if hd.kind == "prop_axiom"],
                )
                if _prop_ax_hit != hdef.name:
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
            raw_ax_finding = Finding(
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
            if v2_collector is not None:
                v2_collector.append(
                    RawDeclRecord(
                        decl_name=hdef.name,
                        file_path=file_path,
                        lifecycle_stage="post-proof",
                        fingerprint=f"prop-axiom:{hdef.name}",
                        pretty_type=hdef.prettyType,
                        probe_summary=DynamicProbeSummary(ran=False, probe_status="complete"),
                        raw_findings=[raw_ax_finding],
                        project_cfg=project_cfg,
                        file_sup=file_sup,
                    )
                )
            ax_findings, ax_sup = apply_config_and_suppressions(
                decl_name=hdef.name,
                findings=[raw_ax_finding],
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
        if v2_def_collector is not None:
            v2_def_collector[file_path.resolve()] = list(def_issues)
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
    eff_scope_decls = (
        list(scope_decls)
        if scope_decls is not None
        else [d.declName for d in probe.declarations]
    )
    for decl in probe.declarations:
        spec_text, spec_source, bp_node_id = resolve_spec_with_blueprint(
            decl=decl,
            file_path=file_path,
            explicit_spec_path=cfg.spec_path,
            inline_spec_text=cfg.inline_spec,
            scope_decls=eff_scope_decls,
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
                scope_decls=[d.declName for d in base_decls.values()] if base_decls else eff_scope_decls,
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
        probe_entry = batch_probes.get(decl.declName)
        if probe_entry is None:
            missing_reason = (
                f"Dynamic probe runner returned no result for declaration {decl.declName!r}"
            )
            probe_summary = DynamicProbeSummary(
                ran=False,
                batched=True,
                probe_status="incomplete",
                incomplete_probes=["missing_result"],
                incomplete_reasons=[missing_reason],
            )
            probe_findings = []
            errors.append(missing_reason)
        else:
            probe_summary, probe_findings = probe_entry
        findings.extend(probe_findings)
        _pre_tref = preallocated_targets.get(decl.declName) if preallocated_targets else None
        review_cone = _compute_project_review_cone(
            file_path=file_path,
            decl_name=decl.declName,
            block_cache=local_block_cache,
            cache_lock=block_cache_lock,
            resolved_targets=[_pre_tref] if _pre_tref is not None else None,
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
            _diff_snap_ok = bool(_pre_tref.snapshot_complete) if _pre_tref is not None else _file_snapshot_digest(file_path, fallback=fp)[1]
            if diff_eq is not None and diff_eq.evidence_conflict:
                findings.append(
                    Finding(
                        rule_id="LSG207",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-DiffEvidenceConflict",
                        title="Conflicting diff equivalence evidence detected",
                        detail=(
                            "Lean produced both bidirectional equivalence and not(Head <-> Base) "
                            "in the same environment; certification refused."
                        ),
                        evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                        machine_verified=False,
                    )
                )
            elif diff_eq is not None and diff_eq.relation == "WEAKER":
                _cert_weaker = bool(
                    diff_eq.backward_qualified
                    and diff_eq.separation_qualified
                    and _has_qualified_diff_receipt(diff_eq, "BASE_TO_HEAD")
                    and _has_qualified_diff_receipt(diff_eq, "SEPARATION")
                    and _diff_snap_ok
                )
                findings.append(
                    Finding(
                        rule_id="LSG207",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-StatementWeakenedInPR",
                        title=(
                            "Modified theorem statement is strictly WEAKER than base branch"
                            if _cert_weaker
                            else "Modified theorem statement appears weaker; machine separation receipt incomplete"
                        ),
                        detail=(
                            "PR weakened an existing theorem statement (strictly weaker conclusion, "
                            "extra hypothesis, or Base -> Head with independent kernel-verified separation proof)."
                            if _cert_weaker
                            else "Diff equivalence reported WEAKER, but complete kernel ProofReceipts or snapshot verification were missing."
                        ),
                        evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                        machine_verified=_cert_weaker,
                    )
                )
            elif diff_eq is not None and diff_eq.relation == "STRONGER":
                _cert_stronger = bool(
                    diff_eq.forward_qualified
                    and diff_eq.separation_qualified
                    and _has_qualified_diff_receipt(diff_eq, "HEAD_TO_BASE")
                    and _has_qualified_diff_receipt(diff_eq, "SEPARATION")
                    and _diff_snap_ok
                )
                findings.append(
                    Finding(
                        rule_id="LSG207",
                        layer="L2-probe",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-StatementStrengthenedInPR",
                        title=(
                            "Modified theorem statement is strictly STRONGER than base branch"
                            if _cert_stronger
                            else "Modified theorem statement appears stronger; machine separation receipt incomplete"
                        ),
                        detail=(
                            "PR strengthened an existing theorem statement (Head -> Base with independent kernel-verified separation proof)."
                            if _cert_stronger
                            else "Diff equivalence reported STRONGER, but complete kernel ProofReceipts or snapshot verification were missing."
                        ),
                        evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                        machine_verified=_cert_stronger,
                    )
                )
            elif diff_eq is not None and diff_eq.relation == "SEPARATED":
                _cert_sep = bool(
                    diff_eq.separation_qualified
                    and _has_qualified_diff_receipt(diff_eq, "SEPARATION")
                    and _diff_snap_ok
                )
                findings.append(
                    Finding(
                        rule_id="LSG207",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-StatementDivergedInPR",
                        title=(
                            "Modified theorem statement is provably NON-EQUIVALENT to base branch"
                            if _cert_sep
                            else "Modified theorem statement diverged; machine separation receipt incomplete"
                        ),
                        detail=(
                            "Lean 4 kernel proved not(Head <-> Base). This PR alters the "
                            "mathematical meaning of an existing theorem."
                            if _cert_sep
                            else "Diff equivalence reported SEPARATED, but complete kernel ProofReceipt or snapshot verification was missing."
                        ),
                        evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                        machine_verified=_cert_sep,
                    )
                )
            elif diff_eq is not None and diff_eq.relation in ("INCOMPARABLE", "ERROR"):
                if diff_eq.receipt_incomplete_reason:
                    findings.append(
                        Finding(
                            rule_id="LSG207",
                            layer="L2-probe",
                            severity=Severity.CRITICAL if diff_eq.structural_risk else Severity.HIGH,
                            sci_dimension=SCIDimension.SEMANTIC,
                            sci_category="S-StatementEquivalenceUnverifiedInPR",
                            title="Modified theorem statement verification incomplete (missing kernel receipt)",
                            detail=(
                                f"Diff equivalence check is missing required kernel proof receipt(s) "
                                f"({diff_eq.receipt_incomplete_reason}); machine verification revoked."
                            ),
                            evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                            machine_verified=False,
                        )
                    )
                elif diff_eq.structural_risk:
                    findings.append(
                        Finding(
                            rule_id="LSG207",
                            layer="L2-probe",
                            severity=Severity.CRITICAL,
                            sci_dimension=SCIDimension.SEMANTIC,
                            sci_category="S-StatementStructuralRiskInPR",
                            title="Modified theorem statement has structural change risk; separation not proved",
                            detail=(
                                "Structural risk detected (e.g. provable-theorem replacement or weakened conclusion/strengthened premise); "
                                "no independent kernel separation proof was established."
                            ),
                            evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                            machine_verified=False,
                        )
                    )
                else:
                    findings.append(
                        Finding(
                            rule_id="LSG207",
                            layer="L2-probe",
                            severity=Severity.HIGH,
                            sci_dimension=SCIDimension.SEMANTIC,
                            sci_category="S-StatementEquivalenceUnverifiedInPR",
                            title="Modified theorem statement changed and equivalence to base could not be proved",
                            detail="An existing theorem's signature or referenced definitions changed in this PR, and Lean could not prove equivalence.",
                            evidence=f"BEq+ diff check ({diff_eq.elapsed_ms} ms): {diff_eq.note}",
                            machine_verified=False,
                        )
                    )

        # Layer 3: Two-call blind back-translation + FormalRx-CC witness judge (v2 stage cache)
        llm_verdict = LLMVerdict(ran=False)
        llm_extra_batches: list[CheckBatch] = []
        if cfg.run_llm:
            _tref = (
                preallocated_targets.get(decl.declName)
                if preallocated_targets is not None
                else None
            )
            _binding = _build_single_decl_binding(
                file_path=file_path,
                decl=decl,
                fp=fp,
                target_ref=_tref,
            )
            if _tref is not None:
                _snap_complete = bool(_tref.snapshot_complete)
            else:
                _, _snap_complete = _file_snapshot_digest(file_path, fallback=fp)
            _cache_complete = bool(
                probe.ok
                and not probe.missedSourceDecls
                and _snap_complete
                and probe_summary.probe_status != "incomplete"
            )
            _single_src_bytes = file_path.read_bytes() if file_path.is_file() else None
            _single_ev_id = f"ev_chk_llm_{_tref.target_id}_verdict" if _tref is not None else None
            llm_verdict, llm_findings, llm_extra_batches = _run_l3_with_cache_and_evidence(
                decl=decl,
                file_path=file_path,
                spec_text=spec_text,
                prior_findings=findings,
                cfg=cfg,
                project_cfg=project_cfg,
                cache=cache,
                binding=_binding,
                cache_complete=_cache_complete,
                single_target_ref=_tref,
                source_bytes=_single_src_bytes,
                verify_source_evidence_id=_single_ev_id,
            )
            if llm_verdict.error_reason:
                _append_unique_error(errors, f"[llm:{llm_verdict.error_reason}] {llm_verdict.summary}")
            findings.extend(llm_findings)

        if v2_collector is not None:
            v2_collector.append(
                RawDeclRecord(
                    decl_name=decl.declName,
                    file_path=file_path,
                    lifecycle_stage=lifecycle,
                    fingerprint=fp,
                    pretty_type=decl.prettyType,
                    spec_source=spec_source,
                    spec_text=spec_text,
                    blueprint_node_id=bp_node_id,
                    probe_summary=probe_summary,
                    diff_equivalence=diff_eq,
                    llm_verdict=llm_verdict,
                    llm_cached=bool(cfg.run_llm and llm_verdict.cached),
                    extra_batches=list(llm_extra_batches),
                    raw_findings=list(findings),
                    project_cfg=project_cfg,
                    file_sup=file_sup,
                    suppressed_rules=[],
                    target_ref=(
                        preallocated_targets.get(decl.declName)
                        if preallocated_targets is not None
                        else None
                    ),
                )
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
        _ext_refs = [
            make_declaration_ref(
                project=lake_root.name or "lean-faith",
                path=_safe_rel_path(Path(r.file_path), lake_root) if r.file_path else "unknown",
                snapshot=canonical_digest({"fp": r.fingerprint or r.decl_name}, namespace="ext_snap"),
                full_name=r.decl_name,
            )
            for r in report.results
            if not r.joint_roots
        ]
        _ext_idx = build_target_index_from_refs(_ext_refs, project=lake_root.name or "lean-faith")
        _ref_to_res = {ref.target_id: by_decl[ref.full_name] for ref in _ext_refs if ref.full_name in by_decl}
        for decl_name, finding in pairs:
            _ress, _matched = resolve_targets([decl_name], _ext_idx)
            _r0 = _ress[0]
            hit = (
                _ref_to_res.get(_matched[0].target_id)
                if _r0.status == TargetResolutionStatus.RESOLVED and _matched
                else None
            )
            if hit is not None:
                hit.findings.append(finding)
            else:
                reason = _r0.reason or _r0.status.value
                suffix = f" [{reason}]" if reason else ""
                report.errors.append(
                    f"[{finding.rule_id}] {decl_name}: {finding.title} ({finding.evidence}){suffix}"
                )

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


def _build_prop_axiom_index(
    base_root: Path,
    probes_by_file: dict[Path, ProbeOutput],
) -> TargetIndex:
    """Build a TargetIndex for standalone ``prop_axiom`` definitions matching ``_preplan_files`` IDs."""
    proj = base_root.name or "lean-faith"
    entries: list[TargetIndexEntry] = []
    snapshots: dict[str, str] = {}
    seen_tid_counts: dict[str, int] = {}
    for fp in sorted(probes_by_file.keys(), key=lambda x: x.as_posix()):
        pr = probes_by_file[fp]
        if pr is None:
            continue
        resolved_fp = fp.resolve()
        for hd in pr.definitions:
            if hd.kind != "prop_axiom" or not hd.name:
                continue
            ref = _allocate_unique_decl_target(
                base_root=base_root,
                file_path=resolved_fp,
                decl_name=hd.name,
                pretty_type=hd.prettyType,
                fallback_fp=f"prop-axiom:{hd.name}",
                seen_tid_counts=seen_tid_counts,
            )
            if ref.path:
                snapshots.setdefault(ref.path, ref.snapshot)
            entries.append(
                TargetIndexEntry(
                    target=ref,
                    file_path=resolved_fp,
                    full_name=hd.name,
                    short_name=hd.name.rsplit(".", 1)[-1],
                    excluded=False,
                    decl=hd,
                )
            )
    return TargetIndex(project=proj, entries=entries, snapshots=snapshots)


def _resolve_single_decl_target(
    file_path: Path,
    probe: ProbeOutput,
    requested_name: str,
    *,
    base_root: Path,
) -> tuple[ProbeOutput, TargetResolution, list[str]]:
    """Resolve a single requested ``--decl`` strictly against the full file probe."""
    idx = build_target_index_from_probes(
        base_root,
        {file_path: probe},
        project=base_root.name or "lean-faith",
        snapshot_fn=_file_snapshot_digest,
    )
    resolutions, matched_refs = resolve_targets([requested_name], idx, request_id_prefix="req_decl_")
    res = resolutions[0]
    if res.status == TargetResolutionStatus.RESOLVED and matched_refs and matched_refs[0].full_name:
        target_name = matched_refs[0].full_name
        filtered = [d for d in probe.declarations if d.declName == target_name]
        if filtered:
            return probe.model_copy(update={"declarations": filtered}), res, []
    if res.status == TargetResolutionStatus.MISSING:
        ax_idx = _build_prop_axiom_index(base_root, {file_path: probe})
        if ax_idx.entries:
            ax_resolutions, ax_matched_refs = resolve_targets(
                [requested_name], ax_idx, request_id_prefix="req_decl_"
            )
            ax_res = ax_resolutions[0]
            if ax_res.status == TargetResolutionStatus.RESOLVED and ax_matched_refs:
                return probe.model_copy(update={"declarations": []}), ax_res, []
            if ax_res.status == TargetResolutionStatus.AMBIGUOUS:
                res = ax_res
    reason = res.reason or f"Requested declaration {requested_name!r} resolution status: {res.status.value}"
    err_msg = f"Requested declaration {requested_name!r} ({res.status.value}): {reason}"
    return probe.model_copy(update={"declarations": []}), res, [err_msg]


def _collect_resolution_candidate_refs(resolutions: Sequence[TargetResolution], member_refs: Sequence[TargetRef]) -> list[TargetRef]:
    by_id = {m.target_id: m for m in member_refs}
    seen: set[str] = set()
    out: list[TargetRef] = []
    for r in resolutions:
        for tid in (*r.matched_ids, *r.candidate_ids):
            if tid in by_id and tid not in seen:
                seen.add(tid)
                out.append(by_id[tid])
    return out


def _resolve_directory_roots(
    dir_root: Path,
    batch_ir: dict[Path, ProbeOutput],
    roots: list[str],
    *,
    all_lean_files: list[Path],
    project_cfg: ProjectConfig,
    expected_lean_files: list[Path] | None = None,
):
    """Build a global directory TargetIndex and resolve joint ``--roots``."""
    excluded_files: dict[Path, str] = {}
    for lf in all_lean_files:
        if project_cfg.is_path_excluded(lf, base_dir=dir_root):
            excluded_files[lf.resolve()] = "excluded by lean-faith.toml paths.exclude"
    expected = (
        expected_lean_files
        if expected_lean_files is not None
        else [lf for lf in all_lean_files if not project_cfg.is_path_excluded(lf, base_dir=dir_root)]
    )
    coverage = inspect_batch_ir_coverage(expected, batch_ir)
    global_index = build_target_index_from_probes(
        dir_root,
        coverage.valid_probes,
        project=dir_root.name or "lean-faith",
        excluded_files=excluded_files,
        snapshot_fn=_file_snapshot_digest,
    )
    joint_res = resolve_joint_targets(roots, global_index, project=dir_root.name or "lean-faith")
    if not coverage.is_complete:
        inc_reason = (
            f"{INCOMPLETE_BATCH_SCOPE}: cannot resolve joint root(s) reliably because "
            f"{len(coverage.incomplete_files)} file(s) lack valid IR ({coverage.describe(dir_root)})"
        )
        updated_res: list[TargetResolution] = []
        for r in joint_res.resolutions:
            if r.status == TargetResolutionStatus.RESOLVED:
                updated_res.append(
                    TargetResolution(
                        request_id=r.request_id,
                        requested_name=r.requested_name,
                        status=TargetResolutionStatus.ERROR,
                        matched_ids=[],
                        candidate_ids=list(r.matched_ids),
                        reason=inc_reason,
                    )
                )
            elif r.status == TargetResolutionStatus.MISSING:
                updated_res.append(
                    TargetResolution(
                        request_id=r.request_id,
                        requested_name=r.requested_name,
                        status=TargetResolutionStatus.ERROR,
                        matched_ids=[],
                        candidate_ids=list(r.candidate_ids),
                        reason=inc_reason,
                    )
                )
            else:
                updated_res.append(r)
        cand_targets = _collect_resolution_candidate_refs(
            updated_res, [e.target for e in global_index.entries]
        )
        return JointTargetResolution(
            resolutions=updated_res,
            request_ids=list(joint_res.request_ids),
            members=[],
            member_entries=[],
            candidate_targets=cand_targets,
            joint_target=None,
            missing_names=[r.requested_name for r in updated_res if r.status == TargetResolutionStatus.MISSING],
            ambiguous_names=[r.requested_name for r in updated_res if r.status == TargetResolutionStatus.AMBIGUOUS],
            excluded_names=[r.requested_name for r in updated_res if r.status == TargetResolutionStatus.EXCLUDED],
            error_names=[r.requested_name for r in updated_res if r.status == TargetResolutionStatus.ERROR],
            cross_file=False,
            error_code=INCOMPLETE_BATCH_SCOPE,
            error_message=inc_reason,
            resolved_file_path=None,
        )
    return joint_res


def _build_global_scope_decls(probes_by_file: dict[Path, ProbeOutput]) -> list[str]:
    """Collect deterministic unfiltered declaration names across all extracted probes."""
    names: list[str] = []
    for fp in sorted(probes_by_file.keys(), key=lambda x: x.as_posix()):
        pr = probes_by_file[fp]
        if pr is None:
            continue
        for d in pr.declarations:
            if d.declName:
                names.append(d.declName)
    return names


def _joint_resolution_diag_code(status: TargetResolutionStatus) -> str:
    return {
        TargetResolutionStatus.MISSING: "missing_joint_root",
        TargetResolutionStatus.AMBIGUOUS: "ambiguous_joint_root",
        TargetResolutionStatus.EXCLUDED: "excluded_joint_root",
        TargetResolutionStatus.ERROR: "joint_root_error",
    }.get(status, "missing_joint_root")


def _decl_resolution_diag_code(status: TargetResolutionStatus) -> str:
    return {
        TargetResolutionStatus.MISSING: "missing_declaration",
        TargetResolutionStatus.AMBIGUOUS: "ambiguous_declaration",
        TargetResolutionStatus.EXCLUDED: "excluded_declaration",
        TargetResolutionStatus.ERROR: "declaration_resolution_error",
    }.get(status, "missing_declaration")


def _resolve_directory_single_decl(
    dir_root: Path,
    batch_ir: dict[Path, ProbeOutput],
    requested_name: str,
    *,
    all_lean_files: list[Path],
    project_cfg: ProjectConfig,
    expected_lean_files: list[Path] | None = None,
) -> tuple[list[Path], dict[Path, ProbeOutput], TargetResolution, list[str], list[TargetRef]]:
    """Resolve a single requested ``--decl`` strictly against the global directory index."""
    excluded_files: dict[Path, str] = {}
    for lf in all_lean_files:
        if project_cfg.is_path_excluded(lf, base_dir=dir_root):
            excluded_files[lf.resolve()] = "excluded by lean-faith.toml paths.exclude"
    expected = (
        expected_lean_files
        if expected_lean_files is not None
        else [lf for lf in all_lean_files if not project_cfg.is_path_excluded(lf, base_dir=dir_root)]
    )
    coverage = inspect_batch_ir_coverage(expected, batch_ir)
    global_index = build_target_index_from_probes(
        dir_root,
        coverage.valid_probes,
        project=dir_root.name or "lean-faith",
        excluded_files=excluded_files,
        snapshot_fn=_file_snapshot_digest,
    )
    resolutions, matched_refs = resolve_targets([requested_name], global_index, request_id_prefix="req_decl_")
    res = resolutions[0]
    if not coverage.is_complete:
        inc_reason = (
            f"{INCOMPLETE_BATCH_SCOPE}: cannot resolve declaration {requested_name!r} reliably because "
            f"{len(coverage.incomplete_files)} file(s) lack valid IR ({coverage.describe(dir_root)})"
        )
        if res.status == TargetResolutionStatus.RESOLVED:
            res = TargetResolution(
                request_id=res.request_id,
                requested_name=res.requested_name,
                status=TargetResolutionStatus.ERROR,
                matched_ids=[],
                candidate_ids=list(res.matched_ids),
                reason=inc_reason,
            )
        elif res.status == TargetResolutionStatus.MISSING:
            res = TargetResolution(
                request_id=res.request_id,
                requested_name=res.requested_name,
                status=TargetResolutionStatus.ERROR,
                matched_ids=[],
                candidate_ids=list(res.candidate_ids),
                reason=inc_reason,
            )
        cand_refs = _collect_resolution_candidate_refs([res], [e.target for e in global_index.entries])
        reason = res.reason or inc_reason
        err_msg = f"Requested declaration {requested_name!r} ({res.status.value}): {reason}"
        return [], {}, res, [err_msg], cand_refs
    if res.status == TargetResolutionStatus.RESOLVED and matched_refs:
        entry = global_index.entry_for_id(matched_refs[0].target_id)
        target_name = matched_refs[0].full_name
        if entry is not None and entry.file_path is not None and target_name:
            probe = coverage.valid_probes.get(entry.file_path)
            if probe is not None:
                filtered = [d for d in probe.declarations if d.declName == target_name]
                if filtered:
                    return (
                        [entry.file_path],
                        {entry.file_path: probe.model_copy(update={"declarations": filtered})},
                        res,
                        [],
                        [],
                    )
    cand_pool = [e.target for e in global_index.entries]
    if res.status == TargetResolutionStatus.MISSING:
        ax_idx = _build_prop_axiom_index(dir_root, coverage.valid_probes)
        if ax_idx.entries:
            ax_resolutions, ax_matched_refs = resolve_targets(
                [requested_name], ax_idx, request_id_prefix="req_decl_"
            )
            ax_res = ax_resolutions[0]
            if ax_res.status == TargetResolutionStatus.RESOLVED and ax_matched_refs:
                entry = ax_idx.entry_for_id(ax_matched_refs[0].target_id)
                if entry is not None and entry.file_path is not None:
                    afp = entry.file_path
                    return (
                        [afp],
                        {afp: coverage.valid_probes[afp].model_copy(update={"declarations": []})},
                        ax_res,
                        [],
                        [],
                    )
            if ax_res.status == TargetResolutionStatus.AMBIGUOUS:
                res = ax_res
                cand_pool.extend(e.target for e in ax_idx.entries)
    cand_refs = _collect_resolution_candidate_refs([res], cand_pool)
    reason = res.reason or f"Requested declaration {requested_name!r} resolution status: {res.status.value}"
    err_msg = f"Requested declaration {requested_name!r} ({res.status.value}): {reason}"
    return [], {}, res, [err_msg], cand_refs


def _format_joint_resolution_errors(joint_res) -> list[str]:
    errs: list[str] = []
    if joint_res.error_message:
        errs.append(joint_res.error_message)
    for res in joint_res.resolutions:
        if res.status == TargetResolutionStatus.RESOLVED:
            continue
        reason = res.reason or f"Root declaration {res.requested_name!r} resolution status: {res.status.value}"
        msg = f"Root declaration {res.requested_name!r} ({res.status.value}): {reason}"
        if msg not in errs:
            errs.append(msg)
    return errs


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
        decl_name=None,
        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
        timeout_s=cfg.extract_timeout_s,
        allow_meta_exec=project_cfg.allow_metaprogramming,
    )
    report = AuditReport(
        lean_version=probe.leanVersion,
        target=str(file_path),
        excluded_constants=list(probe.excludedConstants),
    )
    cache = _make_model_cache(cfg)
    if cfg.roots:
        results, errors = _audit_joint_roots(target, probe, cfg.roots, cfg, project_cfg, cache=cache)
        report.results.extend(results)
        report.errors.extend(errors)
    else:
        eff_probe = probe
        pre_errs: list[str] = []
        if cfg.decl_name and (probe.ok or probe.declarations or probe.excludedConstants):
            eff_probe, _, pre_errs = _resolve_single_decl_target(
                target, probe, cfg.decl_name, base_root=target.parent
            )
            report.errors.extend(pre_errs)
        if not pre_errs:
            results, skipped, errors = _audit_extracted_file(
                target,
                eff_probe,
                cfg,
                project_cfg,
                cache=cache,
                scope_decls=[d.declName for d in probe.declarations],
            )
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
        decl_name=None,
        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
        timeout_s=max(cfg.extract_timeout_s, 180.0),
        allow_meta_exec=project_cfg.allow_metaprogramming,
    )
    dir_root = target_path.resolve()
    dir_scope_decls = _build_global_scope_decls(batch_ir)
    cache = _make_model_cache(cfg)
    block_cache: dict[Path, list[DeclBlock]] = {}
    block_cache_lock = threading.Lock()

    if cfg.roots:
        for probe in batch_ir.values():
            if probe is None:
                continue
            if probe.leanVersion and not combined.lean_version:
                combined.lean_version = probe.leanVersion
            combined.excluded_constants.extend(probe.excludedConstants)
        joint_res = _resolve_directory_roots(
            dir_root,
            batch_ir,
            cfg.roots,
            all_lean_files=all_lean_files,
            project_cfg=project_cfg,
            expected_lean_files=lean_files,
        )
        if joint_res.cross_file or joint_res.resolved_file_path is None:
            combined.errors.extend(_format_joint_resolution_errors(joint_res))
            if not combined.errors:
                combined.errors.append(
                    f"None of the requested --roots ({', '.join(cfg.roots)}) were found under '{target_path}'."
                )
            _attach_external_gates(combined, target_path, cfg)
            return combined
        root_file = joint_res.resolved_file_path
        root_probe = next((p for fp, p in batch_ir.items() if p is not None and fp.resolve() == root_file), None)
        if root_probe is None:
            combined.errors.append(f"Batch IR extraction returned no result for {root_file}")
            return combined
        results, errors = _audit_joint_roots(
            root_file,
            root_probe,
            cfg.roots,
            cfg,
            project_cfg,
            cache=cache,
            block_cache=block_cache,
            block_cache_lock=block_cache_lock,
            pre_joint_resolution=joint_res,
            scope_decls=dir_scope_decls,
        )
        combined.results.extend(results)
        combined.errors.extend(errors)
        _attach_external_gates(combined, target_path, cfg)
        return combined

    eff_lean_files = lean_files
    eff_batch_ir = batch_ir
    if cfg.decl_name:
        for _pr in batch_ir.values():
            if _pr is None:
                continue
            if _pr.leanVersion and not combined.lean_version:
                combined.lean_version = _pr.leanVersion
            combined.excluded_constants.extend(_pr.excludedConstants)
        matched_files, filtered_probes, _, decl_pre_errs, _ = _resolve_directory_single_decl(
            dir_root,
            batch_ir,
            cfg.decl_name,
            all_lean_files=all_lean_files,
            project_cfg=project_cfg,
            expected_lean_files=lean_files,
        )
        if decl_pre_errs:
            combined.errors.extend(decl_pre_errs)
            _attach_external_gates(combined, target_path, cfg)
            return combined
        eff_lean_files = matched_files
        eff_batch_ir = filtered_probes
        combined.excluded_constants.clear()

    def _run_one_file(lf: Path) -> tuple[str, list[DeclAuditResult], list[ExcludedConstIR], int, list[str]]:
        resolved_lf = lf.resolve()
        probe = eff_batch_ir.get(resolved_lf)
        if probe is None:
            return "", [], [], 0, [f"Batch IR extraction returned no result for {resolved_lf}"]
        res, sk, errs = _audit_extracted_file(
            lf.resolve(),
            probe,
            cfg,
            project_cfg,
            cache=cache,
            block_cache=block_cache,
            block_cache_lock=block_cache_lock,
            scope_decls=dir_scope_decls,
        )
        return probe.leanVersion, res, list(probe.excludedConstants), sk, errs

    workers = min(len(eff_lean_files), max(1, min(6, os.cpu_count() or 1)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for lver, results, excluded, skipped, errors in pool.map(_run_one_file, eff_lean_files):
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


# ---------------------------------------------------------------------------
# Protocol 2.0 execution plan, raw record collection, and single-decision exit
# ---------------------------------------------------------------------------


@dataclass
class AuditRequest:
    """Unified request object for :func:`audit_v2` and :func:`audit_v2_with_v1`."""

    target: Path
    config: AuditConfig = field(default_factory=AuditConfig)
    mode: Literal["audit", "diff"] = "audit"
    git_base: str | None = None
    repo_dir: Path | None = None


@dataclass
class RawDeclRecord:
    """Pre-suppression declaration record preserving original findings and probe reasons."""

    decl_name: str
    file_path: Path
    lifecycle_stage: Literal["pre-proof", "post-proof"]
    fingerprint: str
    pretty_type: str
    spec_source: str | None = None
    spec_text: str | None = None
    blueprint_node_id: str | None = None
    probe_summary: DynamicProbeSummary = field(default_factory=DynamicProbeSummary)
    diff_equivalence: EquivalenceResult | None = None
    llm_verdict: LLMVerdict = field(default_factory=LLMVerdict)
    llm_cached: bool = False
    extra_batches: list[CheckBatch] = field(default_factory=list)
    raw_findings: list[Finding] = field(default_factory=list)
    project_cfg: ProjectConfig = field(default_factory=ProjectConfig)
    file_sup: FileSuppressions = field(default_factory=FileSuppressions)
    suppressed_rules: list[str] = field(default_factory=list)
    target_ref: TargetRef | None = None


@dataclass
class ExecutionPlan:
    """Pre-execution target and CheckSpec plan shared across execution and freezing."""

    specs: list[CheckSpec]
    specs_by_id: dict[str, CheckSpec]
    targets: list[TargetRef]
    target_by_id: dict[str, TargetRef]
    targets_by_file: dict[Path, dict[str, TargetRef]] = field(default_factory=dict)
    targets_by_result_key: dict[tuple[str, str, str], TargetRef] = field(default_factory=dict)
    file_extract_targets: dict[Path, TargetRef] = field(default_factory=dict)
    file_diff_defs_targets: dict[Path, TargetRef] = field(default_factory=dict)
    external_scope_ids: list[str] = field(default_factory=list)
    include_external_gates: bool = False


def _safe_rel_path(path: Path, base_root: Path) -> str:
    """Return a valid project-relative POSIX path without drive letters or ``..``."""
    try:
        rel = path.resolve().relative_to(base_root.resolve()).as_posix()
        if rel and rel != "." and not rel.startswith("/") and ".." not in rel.split("/"):
            return rel
    except Exception:
        pass
    name = path.name.replace("\\", "/").strip()
    return name if name and name not in (".", "..") else "target.lean"


def _file_snapshot_digest(path: Path, fallback: str = "") -> tuple[str, bool]:
    """Hash actual source bytes when readable; otherwise fall back to metadata digest."""
    try:
        if path.is_file():
            import hashlib

            return "sha256:" + hashlib.sha256(path.read_bytes()).hexdigest(), True
    except OSError:
        pass
    return canonical_digest({"path": path.name, "fallback": fallback}, namespace="snapshot_fallback"), False


def _config_digest_for(cfg: AuditConfig, project_cfg: ProjectConfig | None = None) -> str:
    payload = {
        "decl_name": cfg.decl_name,
        "roots": list(cfg.roots) if cfg.roots else None,
        "run_probes": cfg.run_probes,
        "enable_plausible": cfg.enable_plausible,
        "run_llm": cfg.run_llm,
        "model": cfg.model,
        "judge_model": cfg.judge_model,
        "escalate_model": cfg.escalate_model,
        "provider": cfg.provider,
        "judge_provider": cfg.judge_provider,
        "dealias": cfg.dealias,
        "verify_witness": cfg.verify_witness,
        "suggest_fix": cfg.suggest_fix,
        "numeric_check": cfg.numeric_check,
        "samples": cfg.samples,
        "with_axiom_audit": cfg.with_axiom_audit,
        "has_safeverify": cfg.safeverify_spec is not None,
        "has_comparator": cfg.comparator_config is not None,
        "comparator_paranoid": cfg.comparator_paranoid,
        "check_diff_equiv": cfg.check_diff_equiv,
        "ignore_inline_suppressions": cfg.ignore_inline_suppressions,
        "ignore_repo_config": cfg.ignore_repo_config,
        "allow_empty": cfg.allow_empty,
        "strict": cfg.strict,
        "disabled_rules": sorted(project_cfg.disabled_rules) if project_cfg else [],
        "allow_metaprogramming": project_cfg.allow_metaprogramming if project_cfg else False,
    }
    return canonical_digest(payload, namespace="audit_config")


def _build_provenance(
    cfg: AuditConfig,
    *,
    lean_version: str | None = None,
    project_cfg: ProjectConfig | None = None,
    is_diff: bool = False,
    git_base: str | None = None,
    merge_base: str | None = None,
    head: str | None = None,
) -> Provenance:
    has_ext = bool(cfg.with_axiom_audit or cfg.safeverify_spec is not None or cfg.comparator_config is not None)
    is_static_only = (
        not cfg.run_probes
        and not cfg.run_llm
        and not has_ext
        and not (is_diff and cfg.check_diff_equiv)
    )
    return Provenance(
        tool_version=__version__,
        python_version=platform.python_version(),
        lean_version=(lean_version or None),
        lake_version=None,
        git_base=git_base,
        merge_base=merge_base,
        head=head,
        config_digest=_config_digest_for(cfg, project_cfg),
        rules_digest=canonical_digest(sorted(NON_SUPPRESSIBLE_RULES), namespace="rules"),
        proof_policy_digest=canonical_digest(sorted(FOUNDATIONAL_AXIOMS), namespace="proof_policy"),
        scope=ProvenanceScope.STATIC_ONLY if is_static_only else ProvenanceScope.CONFIGURED,
        retention=_effective_cache_retention(cfg),
    )


def _resolve_decl_suppression_target_ids(
    rel_path: str,
    decl_key: str,
    fsup: FileSuppressions,
    file_targets: Sequence[TargetRef],
) -> list[str]:
    """Bind a file-local inline declaration suppression to its exact target_id(s).

    Never leaks across files and never guesses ambiguous short names within the same file.
    """
    if file_targets:
        exact = [t.target_id for t in file_targets if t.full_name == decl_key]
        if len(exact) == 1:
            return exact
        if len(exact) > 1:
            return []
        if "." not in decl_key:
            has_qualified = any(k.endswith("." + decl_key) for k in fsup.decl_all) or any(
                k.endswith("." + decl_key) for k in fsup.decl_rules
            )
            if not has_qualified:
                suffix = [
                    t.target_id
                    for t in file_targets
                    if t.full_name is not None and t.full_name.endswith("." + decl_key)
                ]
                if len(suffix) == 1:
                    return suffix
                if len(suffix) > 1:
                    return []
    return [f"{rel_path}::{decl_key}"]


def _collect_suppressions(
    project_cfg: ProjectConfig,
    file_sups: Sequence[tuple[str, FileSuppressions]],
    extra: Sequence[Suppression] = (),
    *,
    targets: Sequence[TargetRef] = (),
) -> list[Suppression]:
    out: list[Suppression] = list(extra)
    seen: set[tuple[str, str, str]] = {(s.target_id, s.rule_id.upper(), s.source) for s in out}
    for rule_id in sorted(project_cfg.disabled_rules):
        key = ("*", rule_id.upper(), "repo")
        if key not in seen:
            seen.add(key)
            out.append(Suppression(target_id="*", rule_id=rule_id.upper(), source="repo", reason="disabled in lean-faith.toml"))
    targets_by_path: dict[str, list[TargetRef]] = {}
    for t in targets:
        if t.kind == TargetKind.DECLARATION and t.path is not None and t.full_name is not None:
            targets_by_path.setdefault(t.path, []).append(t)
    for rel_path, fsup in file_sups:
        file_targets = targets_by_path.get(rel_path, [])
        if fsup.file_all:
            key = (rel_path, "*", "inline")
            if key not in seen:
                seen.add(key)
                out.append(Suppression(target_id=rel_path, rule_id="*", source="inline", reason="file-level inline ignore-all directive"))
        for rule_id in sorted(fsup.file_rules):
            key = (rel_path, rule_id.upper(), "inline")
            if key not in seen:
                seen.add(key)
                out.append(Suppression(target_id=rel_path, rule_id=rule_id.upper(), source="inline", reason="file-level inline ignore directive"))
        for decl_name in sorted(fsup.decl_all):
            for sup_tid in _resolve_decl_suppression_target_ids(rel_path, decl_name, fsup, file_targets):
                key = (sup_tid, "*", "inline")
                if key not in seen:
                    seen.add(key)
                    out.append(Suppression(target_id=sup_tid, rule_id="*", source="inline", reason="declaration-level inline ignore-all directive"))
        for decl_name, rules in sorted(fsup.decl_rules.items()):
            sup_tids = _resolve_decl_suppression_target_ids(rel_path, decl_name, fsup, file_targets)
            for rule_id in sorted(rules):
                for sup_tid in sup_tids:
                    key = (sup_tid, rule_id.upper(), "inline")
                    if key not in seen:
                        seen.add(key)
                        out.append(Suppression(target_id=sup_tid, rule_id=rule_id.upper(), source="inline", reason="declaration-level inline ignore directive"))
    return out


def _llm_alignment_status(verdict: LLMVerdict, llm_requested: bool) -> AlignmentStatus:
    if not llm_requested or verdict.verdict == "SKIPPED":
        return AlignmentStatus.NOT_REQUESTED
    mapping = {
        "ALIGNED": AlignmentStatus.ALIGNED,
        "SUSPICIOUS": AlignmentStatus.SUSPICIOUS,
        "MISFORMALIZED": AlignmentStatus.MISFORMALIZED,
        "UNDECIDABLE": AlignmentStatus.ABSTAINED,
        "UNSPECIFIED": AlignmentStatus.UNKNOWN,
    }
    return mapping.get(verdict.verdict, AlignmentStatus.UNKNOWN)


def _llm_verdict_enum(verdict_str: str) -> ModelVerdict | None:
    try:
        return ModelVerdict(verdict_str)
    except ValueError:
        return None


def _normalize_v2_finding(
    *,
    finding: Finding,
    fid: str,
    eid: str,
    check_id: str,
    target_id: str,
    layer: CheckLayer,
    context_digest: str,
    diags_out: list[Diagnostic],
    rule_version: str = "1.0",
) -> tuple[Evidence, FindingV2]:
    rid = finding.rule_id.upper()
    rule_id_out = finding.rule_id
    title = finding.title
    detail_text = finding.detail + (f" [evidence: {finding.evidence}]" if finding.evidence else "")
    if rid == "LSG301":
        rule_id_out = "LSG302"
        title = f"[unverified legacy LSG301] {finding.title}"
        claim_kind, ev_kind, verif = ClaimKind.RISK, EvidenceKind.RULE, VerificationStatus.UNVERIFIED
        diags_out.append(
            Diagnostic(
                code="unverified_lsg301_downgraded",
                message=f"LSG301 on {target_id!r} lacked a live ProofReceipt; retained as unverified LSG302 risk",
                impact=DiagnosticImpact.INCOMPLETE,
                target_id=target_id,
                check_id=check_id,
            )
        )
    elif rid == "LSG207":
        claim_kind, ev_kind, verif = ClaimKind.RISK, EvidenceKind.OBSERVATION, VerificationStatus.UNVERIFIED
    elif rid in OBSERVED_STATIC_RULES and finding.machine_verified:
        claim_kind, ev_kind, verif = ClaimKind.OBSERVED_FACT, EvidenceKind.RULE, VerificationStatus.OBSERVED
    elif rid in ("LSG302", "LSG303", "LSG304"):
        claim_kind = ClaimKind.ALIGNMENT if rid == "LSG304" else ClaimKind.RISK
        ev_kind, verif = EvidenceKind.MODEL, VerificationStatus.UNVERIFIED
    else:
        claim_kind = ClaimKind.RISK
        ev_kind = EvidenceKind.OBSERVATION if layer == CheckLayer.L2_PROBE else EvidenceKind.RULE
        verif = VerificationStatus.UNVERIFIED

    stmt = (finding.evidence or finding.title).strip() or rule_id_out
    input_digest = canonical_digest(
        {"rule_id": rule_id_out, "target_id": target_id, "evidence": finding.evidence or "", "title": title},
        namespace="v2_finding_obs",
    )
    if ev_kind == EvidenceKind.MODEL:
        ev_detail = ModelDetail(
            stage=ModelStage.JUDGE,
            verdict=ModelVerdict.UNDECIDABLE if rid == "LSG304" else ModelVerdict.MISFORMALIZED,
            request_digest=input_digest,
            candidate_ids=[],
        )
    else:
        ev_detail = ObservationDetail(predicate=rid, version=rule_version, location=None, input_digest=input_digest)

    ev = Evidence(
        id=eid,
        check_id=check_id,
        target_ids=[target_id],
        kind=ev_kind,
        claim=Claim(kind=claim_kind, statement=stmt, subject_ids=[target_id]),
        context_digest=context_digest,
        verification=verif,
        detail=ev_detail,
    )
    fnd_v2 = FindingV2(
        finding_id=fid,
        check_id=check_id,
        target_ids=[target_id],
        rule_id=rule_id_out,
        sci_dimension=finding.sci_dimension,
        sci_category=finding.sci_category,
        layer=layer,
        claim_kind=claim_kind,
        evidence_ids=[eid],
        severity=finding.severity,
        title=title,
        detail=detail_text,
        location=None,
    )
    return ev, fnd_v2


def _resolve_joint_candidate_member_id(
    candidate_member: str | None,
    member_targets: Sequence[TargetRef],
    joint_member_ids: Collection[str],
) -> str | None:
    """Resolve ``verdict.candidate_member`` to a unique member ``target_id`` of the joint root."""
    if not isinstance(candidate_member, str) or not candidate_member.strip():
        return None
    cm = candidate_member.strip()
    allowed = {mid for mid in joint_member_ids if isinstance(mid, str) and mid}
    if not allowed:
        return None
    matches = {
        m.target_id
        for m in member_targets
        if m.target_id in allowed and (m.target_id == cm or m.full_name == cm)
    }
    if len(matches) != 1:
        return None
    return next(iter(matches))


def _has_certified_lsg301_for_target(batch: CheckBatch, expected_target_id: str) -> bool:
    """Return True only when ``batch`` carries a strictly bound, qualified LSG301 receipt."""
    ok, _ = _qualified_negation_from_batch(batch, expected_target_id=expected_target_id)
    if not ok:
        return False
    checks_by_id = {c.check_id: c for c in batch.checks}
    ev_by_id = {e.id: e for e in batch.evidence}
    for fnd in batch.findings:
        if fnd.rule_id != "LSG301" or fnd.claim_kind != ClaimKind.NEGATION:
            continue
        if fnd.target_ids != [expected_target_id]:
            continue
        chk = checks_by_id.get(fnd.check_id)
        if (
            chk is None
            or chk.status != CheckStatus.COMPLETED
            or chk.target_ids != [expected_target_id]
            or chk.execution_source not in (ExecutionSource.LIVE, ExecutionSource.FALLBACK)
            or chk.attempts < 1
        ):
            continue
        chk_ev_ids = set(chk.evidence_ids)
        for eid in fnd.evidence_ids:
            if eid not in chk_ev_ids:
                continue
            ev = ev_by_id.get(eid)
            if (
                ev is None
                or ev.check_id != chk.check_id
                or ev.kind != EvidenceKind.KERNEL
                or ev.verification != VerificationStatus.VERIFIED
                or ev.claim.kind != ClaimKind.NEGATION
                or ev.claim.subject_ids != [expected_target_id]
                or ev.target_ids != [expected_target_id]
                or ev.proof is None
                or ev.proof.formal_target_id != expected_target_id
                or (
                    ev.claim.goal_digest is not None
                    and ev.proof.goal_digest != ev.claim.goal_digest
                )
            ):
                continue
            if not ev.proof.check_qualified(ALLOWED_FOUNDATIONAL_AXIOMS):
                return True
    return False


def _attach_extra_batches(
    plan: list[CheckSpec],
    batches: list[CheckBatch],
    extra: Sequence[CheckBatch],
    cfg_digest: str,
    *,
    expected_target_ids: Collection[str] | None = None,
    candidate_member_id: str | None = None,
    require_candidate_binding: bool = False,
) -> bool:
    """Append verify/numeric CheckBatches and register missing CheckSpecs in ``plan``.

    Returns True only if an attached batch carries a strictly bound, verified,
    qualified LSG301 receipt for an eligible target.
    """
    existing_ids = {s.check_id for s in plan}
    eligible_targets = frozenset(
        tid for tid in (expected_target_ids or ()) if isinstance(tid, str) and tid
    )
    if require_candidate_binding:
        eligible_targets = (
            frozenset({candidate_member_id})
            if isinstance(candidate_member_id, str) and candidate_member_id in eligible_targets
            else frozenset()
        )
    has_certified_lsg301 = False
    attached_any = False
    for batch in extra:
        if not isinstance(batch, CheckBatch):
            continue
        attached_any = True
        batches.append(batch)
        for chk in batch.checks:
            if chk.check_id not in existing_ids:
                plan.append(
                    CheckSpec(
                        check_id=chk.check_id,
                        check_kind=chk.check_kind,
                        target_ids=list(chk.target_ids),
                        layer=chk.layer,
                        required=chk.required,
                        config_digest=cfg_digest,
                    )
                )
                existing_ids.add(chk.check_id)
        if not has_certified_lsg301 and eligible_targets:
            for tid in eligible_targets:
                if _has_certified_lsg301_for_target(batch, tid):
                    has_certified_lsg301 = True
                    break
    if attached_any:
        plan.sort(key=lambda s: s.check_id)
    return has_certified_lsg301


def _extract_numeric_usage(extra_batches: Sequence[CheckBatch]) -> tuple[int, int, int]:
    """Sum ``(attempts, new_input, new_output)`` across attached ``numeric.falsify`` checks."""
    calls = 0
    in_tok = 0
    out_tok = 0
    for batch in extra_batches:
        for chk in batch.checks:
            if chk.check_kind == "numeric.falsify":
                calls += max(0, int(chk.attempts or 0))
                if chk.usage is not None:
                    in_tok += max(0, int(chk.usage.new_input or 0))
                    out_tok += max(0, int(chk.usage.new_output or 0))
    return calls, in_tok, out_tok


def _llm_result_to_check_batch(
    *,
    check_id: str,
    target_id: str,
    verdict: LLMVerdict,
    findings: Sequence[Finding],
    context_digest: str,
    required: bool,
    cached: bool,
    skip_certified_lsg301: bool = False,
    numeric_usage: tuple[int, int, int] = (0, 0, 0),
) -> CheckBatch:
    ev_list: list[Evidence] = []
    fnd_list: list[FindingV2] = []
    diags: list[Diagnostic] = []
    ev_ids: list[str] = []
    req_digest = verdict.request_digest or canonical_digest({"check_id": check_id, "target_id": target_id, "model": verdict.model or ""}, namespace="llm_request")
    mv = _llm_verdict_enum(verdict.verdict)

    if not verdict.ran:
        status = CheckStatus.INCOMPLETE if required else CheckStatus.DISABLED
        exec_src, attempts = ExecutionSource.NONE, 0
        reason_code = "llm_not_run" if required else "disabled"
        reasons = ["LLM check did not execute" if required else "LLM check disabled by config"]
        if required:
            diags.append(Diagnostic(code="llm_not_run", message=reasons[0], impact=DiagnosticImpact.INCOMPLETE, target_id=target_id, check_id=check_id))
        usage = None
    elif verdict.stage_status == "error" or verdict.error_reason or mv is None:
        num_calls, num_in, num_out = numeric_usage if not cached else (0, 0, 0)
        raw_calls = verdict.model_calls if verdict.model_calls is not None else verdict.samples
        rem_calls = max(0, int(raw_calls or 0) - num_calls)
        rem_in = max(0, int(verdict.prompt_tokens or 0) - num_in)
        rem_out = max(0, int(verdict.completion_tokens or 0) - num_out)
        status = CheckStatus.ERROR
        exec_src = ExecutionSource.CACHE if cached else ExecutionSource.LIVE
        attempts = 0 if cached else (max(1, rem_calls) if num_calls == 0 else rem_calls)
        reason_code = "invalid_model_verdict" if mv is None else (verdict.error_reason or "model_stage_error")
        reasons = [verdict.summary.strip() or f"model returned non-decidable verdict {verdict.verdict!r}"]
        diags.append(Diagnostic(code="invalid_model_verdict" if mv is None else "model_stage_error", message=reasons[0], impact=DiagnosticImpact.INCOMPLETE if required else DiagnosticImpact.NOTICE, target_id=target_id, check_id=check_id))
        usage = Usage(
            new_input=0 if cached else rem_in,
            new_output=0 if cached else rem_out,
            historical_input=verdict.historical_prompt_tokens,
            historical_output=verdict.historical_completion_tokens,
        )
    else:
        num_calls, num_in, num_out = numeric_usage if not cached else (0, 0, 0)
        raw_calls = verdict.model_calls if verdict.model_calls is not None else verdict.samples
        rem_calls = max(0, int(raw_calls or 0) - num_calls)
        rem_in = max(0, int(verdict.prompt_tokens or 0) - num_in)
        rem_out = max(0, int(verdict.completion_tokens or 0) - num_out)
        llm_only_cached = bool(
            cached or (num_calls > 0 and rem_calls == 0 and rem_in == 0 and rem_out == 0)
        )
        status = CheckStatus.COMPLETED
        exec_src = ExecutionSource.CACHE if llm_only_cached else ExecutionSource.LIVE
        attempts = 0 if llm_only_cached else max(1, rem_calls)
        reason_code = verdict.abstain_reason if verdict.abstain_reason else None
        reasons = [verdict.summary.strip()] if verdict.abstain_reason and verdict.summary.strip() else []
        usage = Usage(
            new_input=0 if llm_only_cached else rem_in,
            new_output=0 if llm_only_cached else rem_out,
            historical_input=verdict.historical_prompt_tokens,
            historical_output=verdict.historical_completion_tokens,
        )
        if verdict.abstain_reason == "no_majority":
            diags.append(Diagnostic(code="no_majority", message=verdict.summary.strip() or "No strict majority across judge samples", impact=DiagnosticImpact.NOTICE, target_id=target_id, check_id=check_id))
        ev_id = f"ev_{check_id}_verdict"
        ev_list.append(
            Evidence(
                id=ev_id,
                check_id=check_id,
                target_ids=[target_id],
                kind=EvidenceKind.MODEL,
                claim=Claim(kind=ClaimKind.ALIGNMENT, statement=verdict.summary.strip() or f"model verdict: {mv.value}", subject_ids=[target_id]),
                context_digest=context_digest,
                verification=VerificationStatus.UNVERIFIED,
                detail=ModelDetail(stage=ModelStage.JUDGE, verdict=mv, request_digest=req_digest, candidate_ids=list(verdict.candidate_ids)),
            )
        )
        ev_ids.append(ev_id)

    for idx, f in enumerate(findings):
        if skip_certified_lsg301 and f.rule_id.upper() == "LSG301":
            continue
        ev, fnd_v2 = _normalize_v2_finding(
            finding=f, fid=f"fnd_{check_id}_{idx}", eid=f"ev_{check_id}_{idx}", check_id=check_id,
            target_id=target_id, layer=CheckLayer.L3_LLM, context_digest=context_digest, diags_out=diags,
        )
        ev_list.append(ev)
        ev_ids.append(ev.id)
        fnd_list.append(fnd_v2)

    chk = CheckRun(
        check_id=check_id, check_kind="llm.audit", target_ids=[target_id], layer=CheckLayer.L3_LLM,
        required=required, status=status, execution_source=exec_src, reason_code=reason_code,
        reasons=reasons, elapsed_ms=0, attempts=attempts, usage=usage, evidence_ids=ev_ids,
    )
    return CheckBatch(checks=[chk], evidence=ev_list, findings=fnd_list, errors=diags)


def build_plan(
    config: AuditConfig,
    resolved: Sequence[TargetRef],
    project: ProjectConfig | None = None,
    *,
    is_diff: bool = False,
    target_is_file: bool = True,
    external_scope_ids: Sequence[str] = (),
    include_external_gates: bool = True,
    file_extract_target_ids: Sequence[str] = (),
    file_diff_defs_target_ids: Sequence[str] = (),
) -> list[CheckSpec]:
    """Allocate deterministic :class:`CheckSpec` entries BEFORE executing checks."""
    cfg_digest = _config_digest_for(config, project)
    joint_member_ids: set[str] = {
        mid
        for tgt in resolved
        if tgt.kind == TargetKind.JOINT
        for mid in tgt.member_ids
    }
    extract_set = set(file_extract_target_ids)
    diff_defs_set = set(file_diff_defs_target_ids)
    specs: list[CheckSpec] = []
    for tgt in resolved:
        tid = tgt.target_id
        if tgt.kind == TargetKind.DECLARATION:
            specs.append(CheckSpec(check_id=f"chk_static_{tid}", check_kind="static.rules", target_ids=[tid], layer=CheckLayer.L1_STATIC, required=True, config_digest=cfg_digest))
            specs.append(CheckSpec(check_id=f"chk_probe_{tid}", check_kind="probe.dynamic", target_ids=[tid], layer=CheckLayer.L2_PROBE, required=bool(config.run_probes), config_digest=cfg_digest))
            if config.run_llm and tid not in joint_member_ids:
                specs.append(CheckSpec(check_id=f"chk_llm_{tid}", check_kind="llm.audit", target_ids=[tid], layer=CheckLayer.L3_LLM, required=True, config_digest=cfg_digest))
        elif tgt.kind == TargetKind.JOINT and config.run_llm:
            specs.append(CheckSpec(check_id=f"chk_llm_{tid}", check_kind="llm.audit", target_ids=[tid], layer=CheckLayer.L3_LLM, required=True, config_digest=cfg_digest))
        elif tgt.kind == TargetKind.DIFF_PAIR and is_diff and config.check_diff_equiv:
            specs.append(CheckSpec(check_id=f"chk_diff_{tid}", check_kind="diff.equiv", target_ids=[tid], layer=CheckLayer.L2_PROBE, required=True, config_digest=cfg_digest))
        elif tgt.kind == TargetKind.FILE:
            if tid in extract_set:
                specs.append(CheckSpec(check_id=f"chk_extract_{tid}", check_kind="extract.file", target_ids=[tid], layer=CheckLayer.EXTRACT, required=True, config_digest=cfg_digest))
            if tid in diff_defs_set:
                specs.append(CheckSpec(check_id=f"chk_defs_{tid}", check_kind="diff.defs", target_ids=[tid], layer=CheckLayer.L2_PROBE, required=True, config_digest=cfg_digest))

    if include_external_gates and external_scope_ids:
        scope_list = list(dict.fromkeys(external_scope_ids))
        if config.with_axiom_audit:
            specs.append(CheckSpec(check_id="chk_ext_axiom_audit", check_kind="external.axiom_audit", target_ids=scope_list, layer=CheckLayer.EXTERNAL, required=True, config_digest=cfg_digest))
        if config.safeverify_spec is not None and target_is_file:
            specs.append(CheckSpec(check_id="chk_ext_safeverify", check_kind="external.safeverify", target_ids=scope_list, layer=CheckLayer.EXTERNAL, required=True, config_digest=cfg_digest))
        if config.comparator_config is not None:
            specs.append(CheckSpec(check_id="chk_ext_comparator", check_kind="external.comparator", target_ids=scope_list, layer=CheckLayer.EXTERNAL, required=True, config_digest=cfg_digest))
    return sorted(specs, key=lambda s: s.check_id)


def _append_unique_error(errors: list[str], message: str) -> None:
    if message and message not in errors:
        errors.append(message)


def _run_external_gates_v2(
    *,
    report: AuditReport,
    target_path: Path,
    cfg: AuditConfig,
    scope_target_ids: list[str],
    all_targets: Sequence[TargetRef],
) -> list[CheckBatch]:
    """Execute configured external gates once, feeding both v2 CheckBatches and v1 report."""
    lake_root = find_lake_root(target_path) or (target_path.parent if target_path.is_file() else target_path)
    by_decl = {r.decl_name: r for r in report.results}
    _ext_idx = build_target_index_from_refs(
        [t for t in all_targets if t.kind == TargetKind.DECLARATION],
    )
    _ref_to_res = {
        t.target_id: by_decl[t.full_name]
        for t in all_targets
        if t.kind == TargetKind.DECLARATION and t.full_name in by_decl
    }
    batches: list[CheckBatch] = []

    def _merge_v1_from_batch(exec_res: GateExecResult, batch: CheckBatch) -> None:
        report.external_gate_notes.append(exec_res.note)
        # Propagate structured INCOMPLETE/FATAL diagnostics to v1 report.errors first.
        propagated_diag = False
        for diag in batch.errors:
            if diag.impact in (DiagnosticImpact.INCOMPLETE, DiagnosticImpact.FATAL):
                _append_unique_error(report.errors, f"[{diag.code}] {diag.message}")
                propagated_diag = True
        chk = batch.checks[0] if batch.checks else None
        if (
            chk is not None
            and chk.required
            and chk.status != CheckStatus.COMPLETED
            and not propagated_diag
        ):
            reason_txt = "; ".join(chk.reasons) or chk.reason_code or chk.status.value
            _append_unique_error(
                report.errors,
                f"[{chk.check_id}] external check {chk.status.value} ({chk.reason_code or 'error'}): {reason_txt}",
            )

        pairs: list[tuple[str, Finding]] = []
        if not (exec_res.tool_missing or exec_res.timed_out or exec_res.run_error):
            if exec_res.tool == "axiom-audit" and exec_res.payload:
                pairs = parse_axiom_audit_json(exec_res.payload)
            elif exec_res.tool == "safeverify" and exec_res.payload:
                pairs = parse_safeverify_json(exec_res.payload)
            elif exec_res.tool == "comparator" and exec_res.exit_code is not None:
                pairs = parse_comparator_output(exec_res.payload or "", exec_res.stderr, exec_res.exit_code)
        for decl_name, finding in pairs:
            _ress, _matched = resolve_targets([decl_name], _ext_idx)
            _r0 = _ress[0]
            hit = (
                _ref_to_res.get(_matched[0].target_id)
                if _r0.status == TargetResolutionStatus.RESOLVED and _matched
                else None
            )
            if hit is not None:
                hit.findings.append(finding)
            else:
                reason = _r0.reason or _r0.status.value
                suffix = f" [{reason}]" if reason else ""
                _append_unique_error(
                    report.errors,
                    f"[{finding.rule_id}] {decl_name}: {finding.title} ({finding.evidence}){suffix}",
                )

    gate_jobs: list[tuple[str, str, GateExecResult]] = []
    if cfg.with_axiom_audit:
        gate_jobs.append(("chk_ext_axiom_audit", "external.axiom_audit", run_axiom_audit_gate_result(lake_root)))
    if cfg.safeverify_spec is not None and target_path.is_file():
        gate_jobs.append(("chk_ext_safeverify", "external.safeverify", run_safeverify_gate_result(cfg.safeverify_spec, target_path, lake_root)))
    if cfg.comparator_config is not None:
        gate_jobs.append(("chk_ext_comparator", "external.comparator", run_comparator_gate_result(cfg.comparator_config, lake_root, paranoid=cfg.comparator_paranoid)))

    for check_id, check_kind, exec_res in gate_jobs:
        scope = GateScope(
            check_id=check_id, check_kind=check_kind, tool=exec_res.tool,
            target_ids=list(scope_target_ids), required=True, targets=all_targets,
            tool_version=exec_res.tool_version, tool_missing=exec_res.tool_missing,
            timed_out=exec_res.timed_out, run_error=exec_res.run_error,
            elapsed_ms=exec_res.elapsed_ms, stderr=exec_res.stderr,
        )
        batch = parse_gate(exec_res.exit_code, exec_res.payload, scope)
        _merge_v1_from_batch(exec_res, batch)
        batches.append(batch)
    return batches


def _split_findings_by_layer(findings: Sequence[Finding]) -> tuple[list[Finding], list[Finding], list[Finding]]:
    static_f, probe_f, llm_f = [], [], []
    for f in findings:
        if f.layer == "L1-static":
            static_f.append(f)
        elif f.layer == "L2-probe":
            probe_f.append(f)
        else:
            llm_f.append(f)
    return static_f, probe_f, llm_f


def _allocate_unique_decl_target(
    *,
    base_root: Path,
    file_path: Path,
    decl_name: str,
    pretty_type: str,
    fallback_fp: str,
    seen_tid_counts: dict[str, int],
    snapshot_overrides: dict[Path, tuple[str, bool]] | None = None,
) -> TargetRef:
    rel = _safe_rel_path(file_path, base_root)
    resolved_fp = file_path.resolve()
    if snapshot_overrides is not None and resolved_fp in snapshot_overrides:
        snap, snap_ok = snapshot_overrides[resolved_fp]
    else:
        snap, snap_ok = _file_snapshot_digest(file_path, fallback=fallback_fp)
    td = canonical_digest({"decl": decl_name, "type": pretty_type}, namespace="decl_type")
    base_tgt = make_declaration_ref(
        project=base_root.name or "lean-faith",
        path=rel,
        snapshot=snap,
        full_name=decl_name,
        type_digest=td,
        snapshot_complete=snap_ok,
    )
    cnt = seen_tid_counts.get(base_tgt.target_id, 0)
    seen_tid_counts[base_tgt.target_id] = cnt + 1
    if cnt == 0:
        return base_tgt
    return make_declaration_ref(
        project=base_root.name or "lean-faith",
        path=rel,
        snapshot=snap,
        full_name=decl_name,
        type_digest=td,
        snapshot_complete=snap_ok,
        target_id=f"{base_tgt.target_id}_{cnt}",
    )


def _preplan_files(
    *,
    base_root: Path,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    file_entries: Sequence[tuple[Path, ProbeOutput | None]],
    is_diff: bool = False,
    target_is_file: bool = False,
    include_external_gates: bool = False,
    external_target_path: Path | None = None,
    base_fps_by_file: dict[Path, dict[str, str]] | None = None,
    base_decls_by_file: dict[Path, dict[str, DeclIR]] | None = None,
    base_defs_by_file: dict[Path, list[LocalDefIR]] | None = None,
    base_sources_by_file: dict[Path, str] | None = None,
    extra_results: Sequence[DeclAuditResult] = (),
    head_sources_by_file: dict[Path, str] | None = None,
    snapshot_overrides: dict[Path, tuple[str, bool]] | None = None,
    scope_decls: Sequence[str] | None = None,
) -> ExecutionPlan:
    """Resolve target IDs and build the execution plan STRICTLY BEFORE running checks."""
    ignore_inline = cfg.ignore_inline_suppressions or cfg.strict
    targets: list[TargetRef] = []
    targets_by_id: dict[str, TargetRef] = {}
    targets_by_file: dict[Path, dict[str, TargetRef]] = {}
    targets_by_result_key: dict[tuple[str, str, str], TargetRef] = {}
    file_extract_targets: dict[Path, TargetRef] = {}
    file_diff_defs_targets: dict[Path, TargetRef] = {}
    seen_tid_counts: dict[str, int] = {}

    def _register(t: TargetRef) -> TargetRef:
        if t.target_id in targets_by_id:
            return targets_by_id[t.target_id]
        targets_by_id[t.target_id] = t
        targets.append(t)
        return t

    def _reg_decl(file_path: Path, decl_name: str, pretty_type: str, fp: str) -> TargetRef:
        resolved = file_path.resolve()
        tgt = _register(
            _allocate_unique_decl_target(
                base_root=base_root,
                file_path=resolved,
                decl_name=decl_name,
                pretty_type=pretty_type,
                fallback_fp=fp,
                seen_tid_counts=seen_tid_counts,
                snapshot_overrides=snapshot_overrides,
            )
        )
        targets_by_file.setdefault(resolved, {})[decl_name] = tgt
        targets_by_result_key[(str(resolved), decl_name, fp)] = tgt
        return tgt

    for res in extra_results:
        rpath = Path(res.file_path).resolve()
        rkey = (str(rpath), res.decl_name, res.fingerprint)
        if rkey not in targets_by_result_key:
            _reg_decl(rpath, res.decl_name, res.pretty_type, res.fingerprint)

    for file_path, probe in file_entries:
        resolved = file_path.resolve()
        if probe is None:
            rel = _safe_rel_path(resolved, base_root)
            if snapshot_overrides is not None and resolved in snapshot_overrides:
                snap, snap_ok = snapshot_overrides[resolved]
            else:
                snap, snap_ok = _file_snapshot_digest(resolved, fallback=rel)
            ft = _register(
                make_file_ref(
                    project=base_root.name or "lean-faith",
                    path=rel,
                    snapshot=snap,
                    snapshot_complete=snap_ok,
                )
            )
            file_extract_targets[resolved] = ft
            continue

        if (probe.kernelTCBypass or probe.metaExecBlocked or probe.missedSourceDecls) and not probe.declarations:
            _reg_decl(resolved, f"<file:{resolved.name}>", resolved.name, f"security-block:{resolved.name}")
            continue
        if not probe.ok and not probe.declarations:
            continue

        if head_sources_by_file is not None and resolved in head_sources_by_file:
            source_text = head_sources_by_file[resolved]
        else:
            source_text = resolved.read_text(encoding="utf-8", errors="replace") if resolved.is_file() else ""
        base_fps = base_fps_by_file.get(resolved) if base_fps_by_file else None
        base_decls = base_decls_by_file.get(resolved) if base_decls_by_file else None
        base_defs = base_defs_by_file.get(resolved) if base_defs_by_file else None
        base_source = base_sources_by_file.get(resolved) if base_sources_by_file else None

        if not ignore_inline and is_diff:
            base_sup = parse_inline_suppressions(base_source) if base_source else FileSuppressions()
            head_sup = parse_inline_suppressions(source_text)
            if detect_inline_suppression_weakening(base_sup, head_sup):
                _reg_decl(resolved, f"<inline-ignore:{resolved.name}>", "-- lean-faith: ignore", f"inline-ignore-weakened:{resolved.name}")

        head_ex_to_base: dict[str, DeclIR] = {}
        matched_base_ex: set[str] = set()
        pre_result_names: set[str] = set()
        if base_decls is not None:
            head_ex_to_base, matched_base_ex = _match_shifted_examples(base_decls, probe.declarations)
            head_decl_names = {d.declName for d in probe.declarations}
            for bname, bdecl in sorted(base_decls.items()):
                if bname not in head_decl_names and bname not in matched_base_ex:
                    _reg_decl(resolved, bname, bdecl.prettyType, f"deleted:{bname}")
                    pre_result_names.add(bname)

        if is_diff:
            base_def_names = {d.name for d in (base_defs or [])}
            for hdef in probe.definitions:
                if (
                    hdef.kind == "prop_axiom"
                    and hdef.name not in base_def_names
                    and hdef.name not in pre_result_names
                ):
                    _reg_decl(resolved, hdef.name, hdef.prettyType, f"new-prop-axiom:{hdef.name}")
        else:
            referenced_axioms = {
                ax for d in probe.declarations for ax in d.astSignals.untrustedAxioms
            }
            for hdef in probe.definitions:
                if hdef.kind != "prop_axiom":
                    continue
                if cfg.decl_name:
                    _, _prop_ax_req = split_qualified_request(cfg.decl_name)
                    _prop_ax_hit, _, _ = match_decl_name_strict(
                        _prop_ax_req,
                        [hd.name for hd in probe.definitions if hd.kind == "prop_axiom"],
                    )
                    if _prop_ax_hit != hdef.name:
                        continue
                already_reported = (
                    hdef.name in referenced_axioms
                    or any(
                        ax.endswith("." + hdef.name) or hdef.name.endswith("." + ax)
                        for ax in referenced_axioms
                    )
                )
                if not already_reported:
                    _reg_decl(resolved, hdef.name, hdef.prettyType, f"prop-axiom:{hdef.name}")

        if base_defs is not None and base_source is not None:
            rel = _safe_rel_path(resolved, base_root)
            if snapshot_overrides is not None and resolved in snapshot_overrides:
                snap, snap_ok = snapshot_overrides[resolved]
            else:
                snap, snap_ok = _file_snapshot_digest(resolved, fallback=rel)
            ft = _register(
                make_file_ref(
                    project=base_root.name or "lean-faith",
                    path=rel,
                    snapshot=snap,
                    snapshot_complete=snap_ok,
                )
            )
            file_diff_defs_targets[resolved] = ft

        active_count = 0
        _diff_scope_decls = (
            list(scope_decls)
            if scope_decls is not None
            else [d.declName for d in probe.declarations]
        )
        for decl in probe.declarations:
            spec_text, _, _ = resolve_spec_with_blueprint(
                decl=decl,
                file_path=resolved,
                explicit_spec_path=cfg.spec_path,
                inline_spec_text=cfg.inline_spec,
                scope_decls=_diff_scope_decls,
            )
            fp = compute_fingerprint(decl, spec_text=spec_text)
            base_d = (base_decls.get(decl.declName) if base_decls else None) or head_ex_to_base.get(decl.declName)
            trust_changed = (
                base_d is not None and compute_trust_digest(decl) != compute_trust_digest(base_d)
            )
            exact_fp_unchanged = (
                base_fps is not None and base_fps.get(decl.declName) == fp
            )
            shifted_ex_unchanged = False
            if not exact_fp_unchanged and decl.declName in head_ex_to_base and base_d is not None:
                base_spec_text, _ = resolve_spec(
                    decl=base_d,
                    file_path=resolved,
                    explicit_spec_path=cfg.spec_path,
                    inline_spec_text=cfg.inline_spec,
                    scope_decls=[d.declName for d in base_decls.values()] if base_decls else _diff_scope_decls,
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
                continue
            active_count += 1
            _reg_decl(resolved, decl.declName, decl.prettyType, fp)

        if active_count == 0 and (probe.kernelTCBypass or probe.metaExecBlocked):
            _reg_decl(resolved, f"<file:{resolved.name}>", resolved.name, f"security-block:{resolved.name}")

    external_scope_ids: list[str] = [t.target_id for t in targets]
    if include_external_gates and not external_scope_ids:
        fallback_path = external_target_path or base_root
        rel = _safe_rel_path(fallback_path, base_root)
        snap, snap_ok = _file_snapshot_digest(fallback_path, fallback=rel)
        ft = _register(
            make_file_ref(
                project=base_root.name or "lean-faith",
                path=rel,
                snapshot=snap,
                snapshot_complete=snap_ok,
            )
        )
        external_scope_ids = [ft.target_id]

    specs = build_plan(
        cfg,
        targets,
        project_cfg,
        is_diff=is_diff,
        target_is_file=target_is_file,
        external_scope_ids=external_scope_ids,
        include_external_gates=include_external_gates,
        file_extract_target_ids=[t.target_id for t in file_extract_targets.values()],
        file_diff_defs_target_ids=[t.target_id for t in file_diff_defs_targets.values()],
    )
    return ExecutionPlan(
        specs=specs,
        specs_by_id={s.check_id: s for s in specs},
        targets=targets,
        target_by_id=targets_by_id,
        targets_by_file=targets_by_file,
        targets_by_result_key=targets_by_result_key,
        file_extract_targets=file_extract_targets,
        file_diff_defs_targets=file_diff_defs_targets,
        external_scope_ids=external_scope_ids,
        include_external_gates=include_external_gates,
    )


def _preplan_diff_run(
    *,
    repo: Path,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    changed: Sequence[Path],
    head_ir: dict[Path, ProbeOutput],
    base_fps_by_file: dict[Path, dict[str, str]],
    base_decls_by_file: dict[Path, dict[str, DeclIR]],
    base_defs_by_file: dict[Path, list[LocalDefIR]],
    base_sources_by_file: dict[Path, str],
    extra_results: Sequence[DeclAuditResult] = (),
    include_external_gates: bool = False,
    head_sources_by_file: dict[Path, str] | None = None,
    snapshot_overrides: dict[Path, tuple[str, bool]] | None = None,
) -> ExecutionPlan:
    file_entries = [(lf.resolve(), head_ir.get(lf.resolve())) for lf in changed]
    return _preplan_files(
        base_root=repo,
        cfg=cfg,
        project_cfg=project_cfg,
        file_entries=file_entries,
        is_diff=True,
        target_is_file=False,
        include_external_gates=include_external_gates,
        external_target_path=repo,
        base_fps_by_file=base_fps_by_file,
        base_decls_by_file=base_decls_by_file,
        base_defs_by_file=base_defs_by_file,
        base_sources_by_file=base_sources_by_file,
        extra_results=extra_results,
        head_sources_by_file=head_sources_by_file,
        snapshot_overrides=snapshot_overrides,
    )


def _build_incomplete_diff_pairs(
    diff_meta: DiffExecutionMeta,
    repo: Path,
) -> list[tuple[TargetRef, TargetRef, TargetRef, list[str]]]:
    """Construct DIFF_PAIR TargetRefs marked incomplete when base/head dependencies cannot be restored."""
    pairs: list[tuple[TargetRef, TargetRef, TargetRef, list[str]]] = []
    project = repo.name or "lean-faith"
    for logical_p, reasons in sorted(diff_meta.snapshot_incomplete_files.items()):
        bsnap = diff_meta.base_snapshots.get(logical_p)
        hsnap = diff_meta.head_snapshots.get(logical_p)
        if bsnap is None or hsnap is None:
            continue
        base_ref = make_file_ref(
            project=project,
            path=bsnap.rel_path,
            snapshot=bsnap.snapshot_digest,
            snapshot_complete=bsnap.snapshot_complete,
        )
        head_ref = make_file_ref(
            project=project,
            path=hsnap.rel_path,
            snapshot=hsnap.snapshot_digest,
            snapshot_complete=hsnap.snapshot_complete,
        )
        if base_ref.target_id == head_ref.target_id:
            continue
        pair_ref = make_diff_pair_ref(
            project=project,
            base=base_ref,
            head=head_ref,
            path=hsnap.rel_path,
        )
        pairs.append((base_ref, head_ref, pair_ref, list(reasons)))
    return pairs


def _build_facts_from_raw_records(
    *,
    run_id: str,
    base_root: Path,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    raw_records: Sequence[RawDeclRecord],
    extra_results: Sequence[DeclAuditResult] = (),
    errors: Sequence[str] = (),
    extra_diagnostics: Sequence[Diagnostic] = (),
    resolutions: Sequence[TargetResolution] = (),
    lean_version: str = "",
    excluded_constants: Sequence[ExcludedConstIR] = (),
    skipped_unchanged_decls: int = 0,
    external_gate_notes: Sequence[str] = (),
    is_diff: bool = False,
    git_base: str | None = None,
    merge_base: str | None = None,
    head: str | None = None,
    empty_reason: EmptyReason | None = None,
    target_is_file: bool = True,
    attach_external_report: AuditReport | None = None,
    external_target_path: Path | None = None,
    pre_plan: ExecutionPlan | None = None,
    diff_defs_by_file: dict[Path, list[tuple[str, str, str]]] | None = None,
    snapshot_overrides: dict[Path, tuple[str, bool]] | None = None,
    diff_incomplete_pairs: Sequence[tuple[TargetRef, TargetRef, TargetRef, list[str]]] = (),
    diff_snapshots_by_file: dict[Path, tuple[str, bool, str, bool]] | None = None,
    revoked_v1_lsg207: list[tuple[Path, str, str, str, list[str], str | None]] | None = None,
) -> AuditFacts:
    targets: list[TargetRef] = []
    targets_by_id: dict[str, TargetRef] = {}
    batches: list[CheckBatch] = []
    target_results: list[TargetResult] = []
    diags: list[Diagnostic] = list(extra_diagnostics)
    res_list: list[TargetResolution] = list(resolutions)

    def _add_target(t: TargetRef) -> TargetRef:
        if t.target_id in targets_by_id:
            return targets_by_id[t.target_id]
        targets_by_id[t.target_id] = t
        targets.append(t)
        return t

    if pre_plan is not None:
        for t in pre_plan.targets:
            _add_target(t)

    skip_def_fps = bool(pre_plan is not None and pre_plan.file_diff_defs_targets)
    raw_fps = {(str(r.file_path.resolve()), r.decl_name, r.fingerprint) for r in raw_records}
    unified: list[RawDeclRecord] = list(raw_records)
    for res in extra_results:
        rresolved = Path(res.file_path).resolve()
        if skip_def_fps and rresolved in pre_plan.file_diff_defs_targets and (  # type: ignore[union-attr]
            res.fingerprint.startswith("def-deleted:") or res.fingerprint.startswith("def-altered:")
        ):
            continue
        fp_key = (str(rresolved), res.decl_name, res.fingerprint)
        if fp_key in raw_fps:
            continue
        pre_tgt = pre_plan.targets_by_result_key.get(fp_key) if pre_plan is not None else None
        unified.append(
            RawDeclRecord(
                decl_name=res.decl_name, file_path=rresolved,
                lifecycle_stage=res.lifecycle_stage, fingerprint=res.fingerprint,
                pretty_type=res.pretty_type, spec_source=res.spec_source,
                spec_text=res.spec_text, blueprint_node_id=res.blueprint_node_id,
                probe_summary=res.dynamic_probes, diff_equivalence=res.diff_equivalence,
                llm_verdict=res.llm_verdict, llm_cached=bool(res.llm_verdict.cached),
                raw_findings=list(res.findings), project_cfg=project_cfg,
                target_ref=pre_tgt,
            )
        )

    rec_targets: list[tuple[RawDeclRecord, TargetRef]] = []
    seen_tid_counts: dict[str, int] = {}
    for rec in unified:
        if rec.target_ref is not None:
            rec_targets.append((rec, _add_target(rec.target_ref)))
            continue
        if pre_plan is not None:
            rkey = (str(rec.file_path.resolve()), rec.decl_name, rec.fingerprint)
            mapped = pre_plan.targets_by_result_key.get(rkey)
            if mapped is not None:
                rec_targets.append((rec, _add_target(mapped)))
                continue
        tgt = _allocate_unique_decl_target(
            base_root=base_root,
            file_path=rec.file_path,
            decl_name=rec.decl_name,
            pretty_type=rec.pretty_type,
            fallback_fp=rec.fingerprint,
            seen_tid_counts=seen_tid_counts,
            snapshot_overrides=snapshot_overrides,
        )
        rec_targets.append((rec, _add_target(tgt)))

    if pre_plan is not None:
        has_ext = bool(attach_external_report is not None and pre_plan.include_external_gates)
        external_scope_ids = list(pre_plan.external_scope_ids)
        plan = list(pre_plan.specs)
    else:
        has_ext = bool(
            attach_external_report is not None
            and (cfg.with_axiom_audit or (cfg.safeverify_spec is not None and target_is_file) or cfg.comparator_config is not None)
        )
        external_scope_ids = [t.target_id for t in targets]
        if has_ext and not external_scope_ids:
            fallback_path = external_target_path or base_root
            rel = _safe_rel_path(fallback_path, base_root)
            snap, snap_ok = _file_snapshot_digest(fallback_path, fallback=rel)
            ft = _add_target(make_file_ref(project=base_root.name or "lean-faith", path=rel, snapshot=snap, snapshot_complete=snap_ok))
            external_scope_ids = [ft.target_id]
        plan = build_plan(
            cfg, targets, project_cfg, is_diff=is_diff, target_is_file=target_is_file,
            external_scope_ids=external_scope_ids, include_external_gates=has_ext,
        )

    for rec, tgt in rec_targets:
        tid = tgt.target_id
        ctx = canonical_digest({"target_id": tid, "snapshot": tgt.snapshot, "fingerprint": rec.fingerprint}, namespace="check_ctx")
        static_f, probe_f, llm_f = _split_findings_by_layer(rec.raw_findings)

        # Static findings via static_rules v2 adapter (distinguishing OBSERVED_FACT vs RISK).
        _special_static_rules = {"LSG301", "LSG207", "LSG302", "LSG303", "LSG304"}
        pure_static = [f for f in static_f if f.rule_id.upper() not in _special_static_rules]
        special_static = [f for f in static_f if f.rule_id.upper() in _special_static_rules]
        static_batch = static_findings_to_check_batch(
            check_id=f"chk_static_{tid}",
            target_id=tid,
            findings=pure_static,
            context_digest=ctx,
            required=True,
        )
        if special_static:
            st_ev = list(static_batch.evidence)
            st_fnd = list(static_batch.findings)
            st_eids = list(static_batch.checks[0].evidence_ids)
            for idx, f in enumerate(special_static):
                ev, f2 = _normalize_v2_finding(
                    finding=f,
                    fid=f"fnd_chk_static_{tid}_sp_{idx}",
                    eid=f"ev_chk_static_{tid}_sp_{idx}",
                    check_id=f"chk_static_{tid}",
                    target_id=tid,
                    layer=CheckLayer.L1_STATIC,
                    context_digest=ctx,
                    diags_out=diags,
                )
                st_ev.append(ev)
                st_fnd.append(f2)
                st_eids.append(ev.id)
            static_batch = CheckBatch(
                checks=[static_batch.checks[0].model_copy(update={"evidence_ids": st_eids})],
                evidence=st_ev,
                findings=st_fnd,
            )
        batches.append(static_batch)

        _diff_pair_snap = (
            diff_snapshots_by_file.get(rec.file_path.resolve())
            if (is_diff and diff_snapshots_by_file is not None)
            else None
        )
        _has_v2_diff_pair = bool(
            is_diff
            and rec.diff_equivalence is not None
            and _diff_pair_snap is not None
            and _diff_pair_snap[0] != _diff_pair_snap[2]
        )
        _lsg207_for_diff = (
            [f for f in probe_f if f.rule_id.upper() == "LSG207"]
            if _has_v2_diff_pair
            else []
        )
        _probe_f_non_diff = (
            [f for f in probe_f if f.rule_id.upper() != "LSG207"]
            if _has_v2_diff_pair
            else probe_f
        )

        # Dynamic probe batch (preserves incomplete_reasons verbatim, never fabricates ProofReceipt).
        batches.append(
            probe_summary_to_check_batch(
                check_id=f"chk_probe_{tid}", target_id=tid, summary=rec.probe_summary,
                findings=_probe_f_non_diff, context_digest=ctx, required=bool(cfg.run_probes),
            )
        )

        if _has_v2_diff_pair and rec.diff_equivalence is not None and _diff_pair_snap is not None:
            _b_snap, _b_ok, _h_snap, _h_ok = _diff_pair_snap
            _project = base_root.name or "lean-faith"
            _rel = _safe_rel_path(rec.file_path, base_root)
            _base_dref = _add_target(
                make_declaration_ref(
                    project=_project,
                    path=_rel,
                    snapshot=_b_snap,
                    full_name=rec.decl_name,
                    snapshot_complete=_b_ok,
                )
            )
            _head_dref = _add_target(
                make_declaration_ref(
                    project=_project,
                    path=_rel,
                    snapshot=_h_snap,
                    full_name=rec.decl_name,
                    snapshot_complete=_h_ok,
                )
            )
            if _base_dref.target_id != _head_dref.target_id:
                _pair_ref = _add_target(
                    make_diff_pair_ref(
                        project=_project,
                        base=_base_dref,
                        head=_head_dref,
                        path=_rel,
                        full_name=rec.decl_name,
                    )
                )
                _diff_cid = f"chk_diff_{_pair_ref.target_id}"
                _cfg_d = _config_digest_for(cfg, project_cfg)
                if _diff_cid not in {s.check_id for s in plan}:
                    plan.append(
                        CheckSpec(
                            check_id=_diff_cid,
                            check_kind="diff.equiv",
                            target_ids=[_pair_ref.target_id],
                            layer=CheckLayer.L2_PROBE,
                            required=True,
                            config_digest=_cfg_d,
                        )
                    )
                _eq = rec.diff_equivalence
                _diff_ctx = canonical_digest(
                    {"pair_id": _pair_ref.target_id, "env": _eq.environment_digest or "", "relation": _eq.relation},
                    namespace="diff_check_ctx",
                )
                _policy_d = canonical_digest(sorted(FOUNDATIONAL_AXIOMS), namespace="proof_policy")
                _eff_ret = _effective_cache_retention(cfg)
                _art_root = (
                    Path(cfg.cache_dir).resolve()
                    if (_eff_ret == RetentionPolicy.REPLAY_ALLOWED and cfg.cache_dir is not None)
                    else (base_root / ".lean-faith-cache" if _eff_ret == RetentionPolicy.REPLAY_ALLOWED else None)
                )
                _art_dir = (_art_root / "proof_artifacts") if _art_root is not None else None
                _diff_evs: list[Evidence] = []
                _diff_eids: list[str] = []
                _diff_fnds: list[FindingV2] = []
                _h2b_ev_verified_id: str | None = None
                _b2h_ev_verified_id: str | None = None
                _sep_ev_verified_id: str | None = None
                _artifact_persist_failed = False
                _failed_art_dirs: list[str] = []
                _receipt_incomplete = bool(_eq.receipt_incomplete_reason)
                _is_err = _eq.relation == "ERROR"
                _is_timed_out = _is_err and "timed out" in (_eq.note or "").lower()
                _diff_status = (
                    CheckStatus.INCOMPLETE
                    if (_is_timed_out or _receipt_incomplete)
                    else (CheckStatus.ERROR if _is_err else CheckStatus.COMPLETED)
                )
                _diff_reason_code = (
                    "timeout"
                    if _is_timed_out
                    else (
                        "evidence_conflict"
                        if _eq.evidence_conflict
                        else (
                            "diff_equiv_error"
                            if _is_err
                            else (
                                "receipt_missing"
                                if _receipt_incomplete
                                else ("snapshot_incomplete" if not _pair_ref.snapshot_complete else None)
                            )
                        )
                    )
                )
                for _dir_key, _clm_kind, _clm_dir in (
                    ("HEAD_TO_BASE", ClaimKind.IMPLICATION, ClaimDirection.HEAD_TO_BASE),
                    ("BASE_TO_HEAD", ClaimKind.IMPLICATION, ClaimDirection.BASE_TO_HEAD),
                    ("SEPARATION", ClaimKind.SEPARATION, ClaimDirection.NONE),
                ):
                    _raw_rec = _eq.direction_proof_receipts.get(_dir_key)
                    if not isinstance(_raw_rec, dict) or not _eq.environment_digest:
                        continue
                    try:
                        _rcpt = ProofReceipt(
                            formal_target_id=_pair_ref.target_id,
                            goal_digest=str(_raw_rec["goal_digest"]),
                            term_type_digest=str(_raw_rec["term_type_digest"]),
                            environment_digest=str(_raw_rec["environment_digest"]),
                            policy_digest=_policy_d,
                            universes=[str(u) for u in (_raw_rec.get("universes") or [])],
                            axioms=[str(a) for a in (_raw_rec.get("axioms") or [])],
                            defeq=bool(_raw_rec.get("defeq")),
                            closed=bool(_raw_rec.get("closed")),
                            acyclic=bool(_raw_rec.get("acyclic")),
                            axioms_complete=bool(_raw_rec.get("axioms_complete")),
                            replay_ok=bool(_raw_rec.get("replay_ok")),
                        )
                    except Exception:
                        continue
                    _qual_ok = (
                        len(_rcpt.check_qualified(ALLOWED_FOUNDATIONAL_AXIOMS)) == 0
                        and _rcpt.environment_digest == _eq.environment_digest
                        and not _eq.evidence_conflict
                        and not _is_err
                        and _pair_ref.snapshot_complete
                    )
                    _art_ref: str | None = None
                    _art_digest: str | None = None
                    _ev_failure_code: str | None = None
                    if _qual_ok and _eff_ret == RetentionPolicy.REPLAY_ALLOWED:
                        _snip = _eq.proof_artifacts.get(_dir_key)
                        if _snip and _art_dir is not None and _art_root is not None:
                            _v_env = VerifyEnv(
                                file_path=rec.file_path,
                                check_id=_diff_cid,
                                retention=_eff_ret,
                                artifact_dir=_art_dir,
                                artifact_root=_art_root,
                            )
                            try:
                                _art_ref, _art_digest = _persist_proof_artifact(
                                    _v_env,
                                    goal_digest=_rcpt.goal_digest,
                                    snippet=_snip,
                                )
                            except OSError:
                                _art_ref, _art_digest = None, None
                        if _art_ref is None or _art_digest is None:
                            _qual_ok = False
                            _artifact_persist_failed = True
                            _failed_art_dirs.append(_dir_key)
                            _ev_failure_code = "artifact_persist_failed"
                    _ev_verif = VerificationStatus.VERIFIED if _qual_ok else VerificationStatus.UNVERIFIED
                    _ev_id = f"ev_{_diff_cid}_{_dir_key.lower()}"
                    _stmt = f"Lean 4 relation {_dir_key} for {rec.decl_name} ({_eq.relation})"
                    _rel_ev = Evidence(
                        id=_ev_id,
                        check_id=_diff_cid,
                        target_ids=[_pair_ref.target_id],
                        kind=EvidenceKind.RELATION,
                        claim=Claim(
                            kind=_clm_kind,
                            statement=_stmt,
                            goal_digest=_rcpt.goal_digest,
                            direction=_clm_dir,
                            subject_ids=[_pair_ref.target_id],
                        ),
                        context_digest=_diff_ctx,
                        verification=_ev_verif,
                        artifact_ref=_art_ref,
                        artifact_digest=_art_digest,
                        proof=_rcpt,
                        detail=ProofDetail(
                            obligation=f"diff.equiv:{_dir_key}",
                            failure_code=None if _qual_ok else (_ev_failure_code or _diff_reason_code or "receipt_or_artifact_incomplete"),
                        ),
                    )
                    _diff_evs.append(_rel_ev)
                    _diff_eids.append(_ev_id)
                    if _ev_verif == VerificationStatus.VERIFIED:
                        if _dir_key == "HEAD_TO_BASE":
                            _h2b_ev_verified_id = _ev_id
                        elif _dir_key == "BASE_TO_HEAD":
                            _b2h_ev_verified_id = _ev_id
                        elif _dir_key == "SEPARATION":
                            _sep_ev_verified_id = _ev_id

                _extra_reasons: list[str] = []
                if _receipt_incomplete:
                    _diff_status = CheckStatus.INCOMPLETE
                    if _diff_reason_code in (None, "snapshot_incomplete"):
                        _diff_reason_code = "receipt_missing"
                    _msg_rcpt = f"Diff equivalence missing required kernel proof receipt(s) for {rec.decl_name} ({_eq.receipt_incomplete_reason})."
                    _extra_reasons.append(_msg_rcpt)
                    diags.append(
                        Diagnostic(
                            code="receipt_missing",
                            message=_msg_rcpt,
                            impact=DiagnosticImpact.INCOMPLETE,
                            target_id=_pair_ref.target_id,
                            check_id=_diff_cid,
                        )
                    )
                if _artifact_persist_failed:
                    _diff_status = CheckStatus.INCOMPLETE
                    if _diff_reason_code is None:
                        _diff_reason_code = "artifact_persist_failed"
                    _msg_art = f"Diff equivalence failed to persist replayable proof artifact(s) for {rec.decl_name} ({', '.join(_failed_art_dirs)})."
                    _extra_reasons.append(_msg_art)
                    diags.append(
                        Diagnostic(
                            code="artifact_persist_failed",
                            message=_msg_art,
                            impact=DiagnosticImpact.INCOMPLETE,
                            target_id=_pair_ref.target_id,
                            check_id=_diff_cid,
                        )
                    )
                if _diff_status != CheckStatus.COMPLETED:
                    # Protocol 2.0 invariant: an incomplete/error check cannot carry VERIFIED evidence.
                    _downgraded_evs: list[Evidence] = []
                    for _ev in _diff_evs:
                        if _ev.verification == VerificationStatus.VERIFIED:
                            _new_detail = (
                                _ev.detail.model_copy(
                                    update={"failure_code": _ev.detail.failure_code or _diff_reason_code or "check_incomplete"}
                                )
                                if isinstance(_ev.detail, ProofDetail)
                                else _ev.detail
                            )
                            _downgraded_evs.append(
                                _ev.model_copy(
                                    update={
                                        "verification": VerificationStatus.UNVERIFIED,
                                        "detail": _new_detail,
                                    }
                                )
                            )
                        else:
                            _downgraded_evs.append(_ev)
                    _diff_evs = _downgraded_evs
                    _h2b_ev_verified_id = None
                    _b2h_ev_verified_id = None
                    _sep_ev_verified_id = None

                if _eq.structural_risk:
                    _obs_eid = f"ev_{_diff_cid}_observed_change"
                    _obs_ev = Evidence(
                        id=_obs_eid,
                        check_id=_diff_cid,
                        target_ids=[_pair_ref.target_id],
                        kind=EvidenceKind.OBSERVATION,
                        claim=Claim(
                            kind=ClaimKind.OBSERVED_FACT,
                            statement=f"Observed structural signature change for {rec.decl_name} ({_eq.relation})",
                            subject_ids=[_pair_ref.target_id],
                        ),
                        context_digest=_diff_ctx,
                        verification=VerificationStatus.OBSERVED,
                        detail=ObservationDetail(
                            predicate="diff.structural_change",
                            version="1.0",
                            input_digest=canonical_digest(
                                {
                                    "pair_id": _pair_ref.target_id,
                                    "decl_name": rec.decl_name,
                                    "relation": _eq.relation,
                                    "structural_risk": True,
                                    "note": _eq.note,
                                },
                                namespace="diff_structural_obs",
                            ),
                        ),
                    )
                    _diff_evs.append(_obs_ev)
                    _diff_eids.append(_obs_eid)

                for _li, _lf in enumerate(_lsg207_for_diff):
                    _required_strict_eids: list[str] | None = None
                    if _eq.relation == "WEAKER" and _b2h_ev_verified_id and _sep_ev_verified_id:
                        _required_strict_eids = [_b2h_ev_verified_id, _sep_ev_verified_id]
                    elif _eq.relation == "STRONGER" and _h2b_ev_verified_id and _sep_ev_verified_id:
                        _required_strict_eids = [_h2b_ev_verified_id, _sep_ev_verified_id]
                    elif _eq.relation == "SEPARATED" and _sep_ev_verified_id:
                        _required_strict_eids = [_sep_ev_verified_id]

                    _use_sep = (
                        _required_strict_eids is not None
                        and _lf.machine_verified
                        and not _eq.evidence_conflict
                        and not _receipt_incomplete
                        and not _artifact_persist_failed
                    )
                    _fnd_title = _lf.title
                    _fnd_detail = _lf.detail + (f" [evidence: {_lf.evidence}]" if _lf.evidence else "")
                    if _use_sep and _required_strict_eids is not None:
                        _fnd_eids = _required_strict_eids
                        _fnd_ckind = ClaimKind.SEPARATION
                    else:
                        if _artifact_persist_failed:
                            _fnd_title = (
                                f"Modified theorem statement appears {_eq.relation.lower()}; proof artifact persistence failed"
                                if _eq.relation in ("WEAKER", "STRONGER", "SEPARATED")
                                else "Modified theorem statement verification incomplete (proof artifact persistence failed)"
                            )
                            _fnd_detail = (
                                f"Diff equivalence check could not persist required replayable proof artifact(s) "
                                f"for {', '.join(_failed_art_dirs)}; machine verification revoked."
                                + (f" [evidence: {_lf.evidence}]" if _lf.evidence else "")
                            )
                        elif _receipt_incomplete:
                            _fnd_title = "Modified theorem statement verification incomplete (missing kernel receipt)"
                            _fnd_detail = (
                                f"Diff equivalence check is missing required kernel proof receipt(s) "
                                f"({_eq.receipt_incomplete_reason}); machine verification revoked."
                                + (f" [evidence: {_lf.evidence}]" if _lf.evidence else "")
                            )
                        elif _eq.relation in ("WEAKER", "STRONGER", "SEPARATED") and _required_strict_eids is None:
                            _fnd_title = (
                                f"Modified theorem statement appears {_eq.relation.lower()}; "
                                f"required direction/separation evidence incomplete"
                            )
                            _fnd_detail = (
                                f"Diff equivalence reported {_eq.relation}, but required verified direction "
                                f"and separation evidence were not both present; downgraded to unverified risk."
                                + (f" [evidence: {_lf.evidence}]" if _lf.evidence else "")
                            )
                        if revoked_v1_lsg207 is not None and (
                            _lf.machine_verified or _artifact_persist_failed or _receipt_incomplete
                        ):
                            _rev_dirs = list(_failed_art_dirs) if _artifact_persist_failed else []
                            _rev_reason_tag = (
                                f"artifact_persist_failed:{','.join(_failed_art_dirs)}"
                                if _artifact_persist_failed
                                else (
                                    _eq.receipt_incomplete_reason
                                    if _receipt_incomplete
                                    else "evidence_incomplete"
                                )
                            )
                            revoked_v1_lsg207.append(
                                (rec.file_path.resolve(), rec.decl_name, _fnd_title, _fnd_detail, _rev_dirs, _rev_reason_tag)
                            )
                        _fnd_eid = f"ev_{_diff_cid}_risk_{_li}"
                        _fnd_eids = [_fnd_eid]
                        _fnd_ckind = ClaimKind.RISK
                        _risk_ev = Evidence(
                            id=_fnd_eid,
                            check_id=_diff_cid,
                            target_ids=[_pair_ref.target_id],
                            kind=EvidenceKind.OBSERVATION,
                            claim=Claim(
                                kind=ClaimKind.RISK,
                                statement=(_lf.evidence or _fnd_title).strip() or "LSG207",
                                subject_ids=[_pair_ref.target_id],
                            ),
                            context_digest=_diff_ctx,
                            verification=VerificationStatus.UNVERIFIED,
                            detail=ObservationDetail(
                                predicate="LSG207",
                                version="1.0",
                                input_digest=canonical_digest(
                                    {
                                        "rule_id": "LSG207",
                                        "pair_id": _pair_ref.target_id,
                                        "relation": _eq.relation,
                                        "structural_risk": _eq.structural_risk,
                                        "receipt_incomplete": _receipt_incomplete,
                                        "artifact_persist_failed": _artifact_persist_failed,
                                        "note": _eq.note,
                                    },
                                    namespace="diff_risk_obs",
                                ),
                            ),
                        )
                        _diff_evs.append(_risk_ev)
                        _diff_eids.append(_fnd_eid)
                    _diff_fnds.append(
                        FindingV2(
                            finding_id=f"fnd_{_diff_cid}_{_li}",
                            check_id=_diff_cid,
                            target_ids=[_pair_ref.target_id],
                            rule_id=_lf.rule_id,
                            sci_dimension=_lf.sci_dimension,
                            sci_category=_lf.sci_category,
                            layer=CheckLayer.L2_PROBE,
                            claim_kind=_fnd_ckind,
                            evidence_ids=_fnd_eids,
                            severity=_lf.severity,
                            title=_fnd_title,
                            detail=_fnd_detail,
                        )
                    )

                if not _lsg207_for_diff and revoked_v1_lsg207 is not None and (_artifact_persist_failed or _receipt_incomplete):
                    _rev_dirs_e = list(_failed_art_dirs) if _artifact_persist_failed else []
                    _rev_tag_e = (
                        f"artifact_persist_failed:{','.join(_failed_art_dirs)}"
                        if _artifact_persist_failed
                        else _eq.receipt_incomplete_reason
                    )
                    _rev_title_e = (
                        "Modified theorem statement verification incomplete (proof artifact persistence failed)"
                        if _artifact_persist_failed
                        else "Modified theorem statement verification incomplete (missing kernel receipt)"
                    )
                    _rev_detail_e = (
                        f"Diff equivalence check could not persist required replayable proof artifact(s) "
                        f"for {', '.join(_failed_art_dirs)}; machine verification revoked."
                        if _artifact_persist_failed
                        else f"Diff equivalence check is missing required kernel proof receipt(s) ({_eq.receipt_incomplete_reason}); machine verification revoked."
                    )
                    revoked_v1_lsg207.append(
                        (rec.file_path.resolve(), rec.decl_name, _rev_title_e, _rev_detail_e, _rev_dirs_e, _rev_tag_e)
                    )

                _chk_reasons: list[str] = list(_extra_reasons)
                if _eq.note and (_is_err or _eq.evidence_conflict or _eq.structural_risk or _receipt_incomplete):
                    _chk_reasons.append(_eq.note)

                batches.append(
                    CheckBatch(
                        checks=[
                            CheckRun(
                                check_id=_diff_cid,
                                check_kind="diff.equiv",
                                target_ids=[_pair_ref.target_id],
                                layer=CheckLayer.L2_PROBE,
                                required=True,
                                status=_diff_status,
                                execution_source=ExecutionSource.LIVE,
                                reason_code=_diff_reason_code,
                                reasons=_chk_reasons,
                                elapsed_ms=max(0, int(_eq.elapsed_ms)),
                                attempts=1,
                                evidence_ids=_diff_eids,
                            )
                        ],
                        evidence=_diff_evs,
                        findings=_diff_fnds,
                    )
                )
                target_results.append(
                    TargetResult(target_id=_pair_ref.target_id, alignment=AlignmentStatus.NOT_REQUESTED)
                )

        if cfg.run_llm:
            _has_cert_301 = _attach_extra_batches(
                plan,
                batches,
                rec.extra_batches,
                _config_digest_for(cfg, project_cfg),
                expected_target_ids={tid},
            )
            batches.append(
                _llm_result_to_check_batch(
                    check_id=f"chk_llm_{tid}", target_id=tid, verdict=rec.llm_verdict,
                    findings=llm_f, context_digest=ctx, required=True, cached=rec.llm_cached,
                    skip_certified_lsg301=_has_cert_301,
                    numeric_usage=_extract_numeric_usage(rec.extra_batches),
                )
            )
        elif llm_f:
            # Preserve any pre-existing L3 findings on imported v1 reports without losing them.
            l_ev, l_fnd, l_eids = [], [], []
            for idx, f in enumerate(llm_f):
                ev, f2 = _normalize_v2_finding(
                    finding=f, fid=f"fnd_chk_static_{tid}_l3_{idx}", eid=f"ev_chk_static_{tid}_l3_{idx}",
                    check_id=f"chk_static_{tid}", target_id=tid, layer=CheckLayer.L1_STATIC,
                    context_digest=ctx, diags_out=diags,
                )
                l_ev.append(ev)
                l_fnd.append(f2)
                l_eids.append(ev.id)
            prev = batches[-2]
            prev.evidence.extend(l_ev)
            prev.findings.extend(l_fnd)
            prev.checks[0] = prev.checks[0].model_copy(update={"evidence_ids": [*prev.checks[0].evidence_ids, *l_eids]})

        if rec.diff_equivalence is not None and rec.diff_equivalence.evidence_conflict:
            diags.append(
                Diagnostic(
                    code="evidence_conflict",
                    message=rec.diff_equivalence.note or f"Conflicting diff equivalence evidence on {tid}",
                    impact=DiagnosticImpact.INCOMPLETE,
                    target_id=tid,
                )
            )

        spec_digest = canonical_digest(rec.spec_text, namespace="spec") if rec.spec_text is not None else None
        target_results.append(
            TargetResult(
                target_id=tid, spec_source=rec.spec_source, spec_digest=spec_digest,
                blueprint_node_id=rec.blueprint_node_id,
                alignment=_llm_alignment_status(rec.llm_verdict, llm_requested=cfg.run_llm),
            )
        )

    if pre_plan is not None:
        for fpath, ft in pre_plan.file_extract_targets.items():
            msg = f"Batch IR extraction returned no result for {fpath}"
            cid = f"chk_extract_{ft.target_id}"
            batches.append(
                CheckBatch(
                    checks=[
                        CheckRun(
                            check_id=cid,
                            check_kind="extract.file",
                            target_ids=[ft.target_id],
                            layer=CheckLayer.EXTRACT,
                            required=True,
                            status=CheckStatus.INCOMPLETE,
                            execution_source=ExecutionSource.NONE,
                            reason_code="missing_result",
                            reasons=[msg],
                            elapsed_ms=0,
                            attempts=0,
                        )
                    ],
                    errors=[
                        Diagnostic(
                            code="missing_extract_result",
                            message=msg,
                            impact=DiagnosticImpact.INCOMPLETE,
                            target_id=ft.target_id,
                            check_id=cid,
                        )
                    ],
                )
            )
            target_results.append(TargetResult(target_id=ft.target_id, alignment=AlignmentStatus.NOT_REQUESTED))

        for fpath, ft in pre_plan.file_diff_defs_targets.items():
            cid = f"chk_defs_{ft.target_id}"
            ctx = canonical_digest({"target_id": ft.target_id, "snapshot": ft.snapshot, "kind": "diff.defs"}, namespace="check_ctx")
            issues_for_file = (diff_defs_by_file or {}).get(fpath.resolve())
            if issues_for_file is None:
                continue
            d_ev: list[Evidence] = []
            d_fnd: list[FindingV2] = []
            d_eids: list[str] = []
            for idx, (status, dname, evidence) in enumerate(issues_for_file):
                is_del = status == "DELETED"
                raw_f = Finding(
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
                        "Lean could not prove definitional/extensional equivalence."
                    ),
                    evidence=evidence,
                    machine_verified=True,
                )
                ev, f2 = _normalize_v2_finding(
                    finding=raw_f,
                    fid=f"fnd_{cid}_{idx}",
                    eid=f"ev_{cid}_{idx}",
                    check_id=cid,
                    target_id=ft.target_id,
                    layer=CheckLayer.L2_PROBE,
                    context_digest=ctx,
                    diags_out=diags,
                )
                d_ev.append(ev)
                d_fnd.append(f2)
                d_eids.append(ev.id)
            batches.append(
                CheckBatch(
                    checks=[
                        CheckRun(
                            check_id=cid,
                            check_kind="diff.defs",
                            target_ids=[ft.target_id],
                            layer=CheckLayer.L2_PROBE,
                            required=True,
                            status=CheckStatus.COMPLETED,
                            execution_source=ExecutionSource.LIVE,
                            elapsed_ms=0,
                            attempts=1,
                            evidence_ids=d_eids,
                        )
                    ],
                    evidence=d_ev,
                    findings=d_fnd,
                )
            )
            target_results.append(TargetResult(target_id=ft.target_id, alignment=AlignmentStatus.NOT_REQUESTED))

    if diff_incomplete_pairs:
        cfg_digest_diff = _config_digest_for(cfg, project_cfg)
        existing_spec_ids = {s.check_id for s in plan}
        for base_ref, head_ref, pair_ref, reasons in diff_incomplete_pairs:
            _add_target(base_ref)
            _add_target(head_ref)
            _add_target(pair_ref)
            chk_id = f"chk_diff_{pair_ref.target_id}"
            if chk_id not in existing_spec_ids:
                plan.append(
                    CheckSpec(
                        check_id=chk_id,
                        check_kind="diff.equiv",
                        target_ids=[pair_ref.target_id],
                        layer=CheckLayer.L2_PROBE,
                        required=True,
                        config_digest=cfg_digest_diff,
                    )
                )
                existing_spec_ids.add(chk_id)
            batches.append(
                CheckBatch(
                    checks=[
                        CheckRun(
                            check_id=chk_id,
                            check_kind="diff.equiv",
                            target_ids=[pair_ref.target_id],
                            layer=CheckLayer.L2_PROBE,
                            required=True,
                            status=CheckStatus.INCOMPLETE,
                            execution_source=ExecutionSource.NONE,
                            reason_code="snapshot_incomplete",
                            reasons=list(reasons),
                        )
                    ]
                )
            )
            target_results.append(
                TargetResult(target_id=pair_ref.target_id, alignment=AlignmentStatus.NOT_REQUESTED)
            )
        plan.sort(key=lambda s: s.check_id)

    has_any = bool(rec_targets)
    for err_msg in errors:
        diags.append(Diagnostic(code="incomplete_error" if has_any else "fatal_error", message=err_msg, impact=DiagnosticImpact.INCOMPLETE if has_any else DiagnosticImpact.FATAL))

    if has_ext and attach_external_report is not None and external_target_path is not None:
        batches.extend(
            _run_external_gates_v2(
                report=attach_external_report, target_path=external_target_path, cfg=cfg,
                scope_target_ids=external_scope_ids, all_targets=targets,
            )
        )

    plan.sort(key=lambda s: s.check_id)
    provenance = _build_provenance(
        cfg, lean_version=lean_version, project_cfg=project_cfg,
        is_diff=is_diff, git_base=git_base, merge_base=merge_base, head=head,
    )
    return validate_and_freeze(
        plan, batches, res_list, run_id=run_id, provenance=provenance,
        targets=targets, results=target_results, errors=diags,
        excluded_constants=excluded_constants, skipped_unchanged_decls=skipped_unchanged_decls,
        external_gate_notes=external_gate_notes, empty_reason=empty_reason,
    )


def build_v2_report_from_v1(
    report: AuditReport,
    policy: Policy,
    *,
    request: AuditRequest | None = None,
    empty_reason: EmptyReason | None = None,
    run_id: str | None = None,
) -> AuditReportV2:
    """Convert any v1 :class:`AuditReport` into a validated :class:`AuditReportV2`."""
    rid = run_id or f"run_{uuid.uuid4().hex[:12]}"
    cfg = (
        request.config
        if request is not None
        else AuditConfig(
            run_probes=any(r.dynamic_probes.ran or r.probe_status != "skipped" for r in report.results),
            run_llm=any(r.llm_verdict.ran for r in report.results),
            allow_empty=policy.allow_empty,
            strict=policy.strict,
        )
    )
    is_diff = bool((request is not None and request.mode == "diff") or report.target.startswith("git-diff:"))
    git_base = (
        request.git_base
        if (request is not None and request.git_base is not None)
        else (report.target.split(":", 1)[1] if report.target.startswith("git-diff:") else None)
    )
    base_root = (
        request.repo_dir.resolve()
        if (request is not None and request.repo_dir is not None)
        else (request.target.resolve().parent if (request is not None and request.target.is_file()) else (request.target.resolve() if request is not None else Path.cwd()))
    )
    inferred_empty = empty_reason
    extra_diags: list[Diagnostic] = []
    if inferred_empty is None and not report.results and not report.errors:
        if policy.allow_empty:
            inferred_empty = EmptyReason.ALLOWED_EMPTY
        elif is_diff:
            inferred_empty = EmptyReason.NO_CHANGES
        else:
            extra_diags.append(Diagnostic(code="empty_target", message=f"No audit results produced for {report.target!r}", impact=DiagnosticImpact.FATAL))

    try:
        facts = _build_facts_from_raw_records(
            run_id=rid, base_root=base_root, cfg=cfg, project_cfg=ProjectConfig(),
            raw_records=[], extra_results=report.results, errors=report.errors,
            extra_diagnostics=extra_diags, lean_version=report.lean_version,
            excluded_constants=report.excluded_constants,
            skipped_unchanged_decls=report.skipped_unchanged_decls,
            external_gate_notes=report.external_gate_notes,
            is_diff=is_diff, git_base=git_base, empty_reason=inferred_empty,
            target_is_file=(request.target.is_file() if request is not None else True),
        )
        return decide_report(facts, policy)
    except ContractValidationError as exc:
        prov = _build_provenance(cfg, lean_version=report.lean_version, is_diff=is_diff, git_base=git_base)
        return build_contract_error_report(run_id=rid, provenance=prov, policy=policy, error=exc)
def _audit_joint_roots_v2(
    *,
    run_id: str,
    target_path: Path,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    jr: JointRootRawRecord,
    v1_report: AuditReport,
    policy: Policy,
) -> AuditReportV2:
    """Build a validated :class:`AuditReportV2` from a joint-root execution record."""
    base_root = target_path.parent if target_path.is_file() else target_path
    rel = _safe_rel_path(target_path, base_root)
    snap, snap_ok = _file_snapshot_digest(target_path, fallback=rel)

    targets: list[TargetRef] = []
    member_targets: list[TargetRef] = []
    member_by_name: dict[str, TargetRef] = {}
    batches: list[CheckBatch] = []
    target_results: list[TargetResult] = []
    resolutions: list[TargetResolution] = []
    diags: list[Diagnostic] = []

    has_ext = bool(
        cfg.with_axiom_audit
        or (cfg.safeverify_spec is not None and target_path.is_file())
        or cfg.comparator_config is not None
    )
    if not jr.matched_decls:
        _seen_cids: set[str] = set()
        _cand_targets: list[TargetRef] = []
        for _ct in jr.candidate_targets:
            if _ct.target_id not in _seen_cids:
                _seen_cids.add(_ct.target_id)
                _cand_targets.append(_ct)
        if jr.resolutions:
            resolutions = list(jr.resolutions)
        else:
            _fb_idx = build_target_index_from_refs(_cand_targets, project=base_root.name or "lean-faith")
            _fb_res, _ = resolve_targets(jr.requested_roots, _fb_idx, request_id_prefix="req_root_")
            resolutions = [
                r.model_copy(update={"reason": jr.probe_error})
                if (r.status == TargetResolutionStatus.MISSING and jr.probe_error and not r.reason)
                else r
                for r in _fb_res
            ]
        if not jr.probe_ok:
            diags.append(Diagnostic(
                code="extract_failed",
                message=jr.probe_error or f"Failed to elaborate {target_path}",
                impact=DiagnosticImpact.FATAL,
            ))
        else:
            _unresolved = [r for r in resolutions if r.status != TargetResolutionStatus.RESOLVED]
            if _unresolved:
                for _ur in _unresolved:
                    diags.append(Diagnostic(
                        code=_joint_resolution_diag_code(_ur.status),
                        message=_ur.reason or f"Root declaration {_ur.requested_name!r} ({_ur.status.value})",
                        impact=DiagnosticImpact.FATAL,
                    ))
            else:
                diags.append(Diagnostic(
                    code="missing_joint_root",
                    message=jr.probe_error or f"None of the requested --roots ({', '.join(jr.requested_roots)}) were found in {target_path}",
                    impact=DiagnosticImpact.FATAL,
                ))
        effective_policy = policy
        eff_file_sup = FileSuppressions() if cfg.ignore_inline_suppressions else jr.file_sup
        collected_sups = _collect_suppressions(project_cfg, [(rel, eff_file_sup)], extra=policy.suppressions, targets=_cand_targets)
        if collected_sups != list(policy.suppressions):
            effective_policy = policy.model_copy(update={"suppressions": collected_sups})
        provenance = _build_provenance(cfg, lean_version=jr.lean_version or v1_report.lean_version, project_cfg=project_cfg)
        try:
            facts = validate_and_freeze(
                [],
                [],
                resolutions,
                run_id=run_id,
                provenance=provenance,
                targets=_cand_targets,
                results=[],
                errors=diags,
                excluded_constants=v1_report.excluded_constants,
                skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
                external_gate_notes=v1_report.external_gate_notes,
            )
            return decide_report(facts, effective_policy)
        except ContractValidationError as exc:
            return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc)

    if jr.plan_specs and jr.joint_target is not None:
        member_targets = list(jr.member_targets)
        for mt in member_targets:
            if mt.full_name is not None:
                member_by_name[mt.full_name] = mt
            targets.append(mt)
        joint_target = jr.joint_target
        targets.append(joint_target)
        resolutions = list(jr.resolutions)
        external_scope_ids = list(jr.external_scope_ids) or [t.target_id for t in member_targets] or [joint_target.target_id]
        plan = list(jr.plan_specs)
    else:
        for decl in jr.matched_decls:
            td = canonical_digest({"decl": decl.declName, "type": decl.prettyType}, namespace="decl_type")
            mt = make_declaration_ref(
                project=base_root.name or "lean-faith",
                path=rel,
                snapshot=snap,
                full_name=decl.declName,
                type_digest=td,
                snapshot_complete=snap_ok,
            )
            member_targets.append(mt)
            member_by_name[decl.declName] = mt
            targets.append(mt)

        if jr.resolutions:
            resolutions = list(jr.resolutions)
            request_ids = [r.request_id for r in resolutions]
        else:
            request_ids = []
            _fb_idx = build_target_index_from_refs(member_targets, project=base_root.name or "lean-faith")
            _fb_res, _ = resolve_targets(jr.requested_roots, _fb_idx, request_id_prefix="req_root_")
            for r in _fb_res:
                request_ids.append(r.request_id)
                if r.status == TargetResolutionStatus.MISSING and jr.probe_error and not r.reason:
                    resolutions.append(r.model_copy(update={"reason": jr.probe_error}))
                else:
                    resolutions.append(r)

        joint_target = make_joint_ref(
            project=base_root.name or "lean-faith",
            request_ids=request_ids,
            members=member_targets,
            path=rel,
            snapshot_complete=bool(
                jr.probe_ok
                and member_targets
                and not any(r.status != TargetResolutionStatus.RESOLVED for r in resolutions)
                and snap_ok
            ),
        )
        targets.append(joint_target)
        external_scope_ids = [t.target_id for t in member_targets] or [joint_target.target_id]
        plan = build_plan(
            cfg,
            targets,
            project_cfg,
            is_diff=False,
            target_is_file=target_path.is_file(),
            external_scope_ids=external_scope_ids,
            include_external_gates=has_ext,
        )

    _seen_target_ids = {t.target_id for t in targets}
    for _ct in jr.candidate_targets:
        if _ct.target_id not in _seen_target_ids:
            _seen_target_ids.add(_ct.target_id)
            targets.append(_ct)

    spec_digest = canonical_digest(jr.spec_text, namespace="spec") if jr.spec_text is not None else None
    for decl in jr.matched_decls:
        mt = member_by_name[decl.declName]
        tid = mt.target_id
        fp = compute_fingerprint(decl, spec_text=jr.spec_text)
        ctx = canonical_digest({"target_id": tid, "snapshot": mt.snapshot, "fingerprint": fp}, namespace="check_ctx")
        raw_st = list(jr.raw_static_by_decl.get(decl.declName, []))
        batches.append(
            static_findings_to_check_batch(
                check_id=f"chk_static_{tid}",
                target_id=tid,
                findings=raw_st,
                context_digest=ctx,
                required=True,
            )
        )
        p_sum, p_fnd = jr.probe_by_decl.get(
            decl.declName,
            (DynamicProbeSummary(ran=False, probe_status="skipped" if not cfg.run_probes else "incomplete"), []),
        )
        batches.append(
            probe_summary_to_check_batch(
                check_id=f"chk_probe_{tid}",
                target_id=tid,
                summary=p_sum,
                findings=p_fnd,
                context_digest=ctx,
                required=bool(cfg.run_probes),
            )
        )
        target_results.append(
            TargetResult(
                target_id=tid,
                spec_source=jr.spec_source,
                spec_digest=spec_digest,
                blueprint_node_id=jr.bp_node_id,
                alignment=AlignmentStatus.NOT_REQUESTED,
            )
        )

    jtid = joint_target.target_id
    jctx = canonical_digest(
        {"target_id": jtid, "snapshot": joint_target.snapshot, "roots": list(jr.requested_roots)},
        namespace="check_ctx",
    )
    if cfg.run_llm:
        _j_cand_member_id = _resolve_joint_candidate_member_id(
            jr.llm_verdict.candidate_member,
            member_targets,
            joint_target.member_ids,
        )
        _j_has_cert_301 = _attach_extra_batches(
            plan,
            batches,
            jr.extra_batches,
            _config_digest_for(cfg, project_cfg),
            expected_target_ids=set(joint_target.member_ids),
            candidate_member_id=_j_cand_member_id,
            require_candidate_binding=True,
        )
        batches.append(
            _llm_result_to_check_batch(
                check_id=f"chk_llm_{jtid}",
                target_id=jtid,
                verdict=jr.llm_verdict,
                findings=jr.raw_llm_findings,
                context_digest=jctx,
                required=True,
                cached=jr.llm_cached,
                skip_certified_lsg301=_j_has_cert_301,
                numeric_usage=_extract_numeric_usage(jr.extra_batches),
            )
        )
    target_results.append(
        TargetResult(
            target_id=jtid,
            spec_source=jr.spec_source,
            spec_digest=spec_digest,
            blueprint_node_id=jr.bp_node_id,
            alignment=_llm_alignment_status(jr.llm_verdict, llm_requested=cfg.run_llm),
        )
    )

    if not jr.probe_ok and not jr.matched_decls:
        diags.append(
            Diagnostic(
                code="extract_failed",
                message=jr.probe_error or f"Failed to elaborate {target_path}",
                impact=DiagnosticImpact.FATAL,
                target_id=jtid,
            )
        )
    else:
        _unresolved = [r for r in resolutions if r.status != TargetResolutionStatus.RESOLVED]
        if _unresolved:
            _impact = DiagnosticImpact.FATAL if not jr.matched_decls else DiagnosticImpact.INCOMPLETE
            for _ur in _unresolved:
                diags.append(
                    Diagnostic(
                        code=_joint_resolution_diag_code(_ur.status),
                        message=_ur.reason or f"Root declaration {_ur.requested_name!r} ({_ur.status.value})",
                        impact=_impact,
                        target_id=jtid,
                    )
                )
        elif jr.missing_roots:
            diags.append(
                Diagnostic(
                    code="missing_joint_root",
                    message=f"Joint audit missing root declaration(s): {', '.join(jr.missing_roots)}",
                    impact=DiagnosticImpact.FATAL if not jr.matched_decls else DiagnosticImpact.INCOMPLETE,
                    target_id=jtid,
                )
            )

    if has_ext:
        batches.extend(
            _run_external_gates_v2(
                report=v1_report,
                target_path=target_path,
                cfg=cfg,
                scope_target_ids=external_scope_ids,
                all_targets=targets,
            )
        )

    effective_policy = policy
    eff_file_sup = FileSuppressions() if cfg.ignore_inline_suppressions else jr.file_sup
    collected_sups = _collect_suppressions(project_cfg, [(rel, eff_file_sup)], extra=policy.suppressions, targets=targets)
    if collected_sups != list(policy.suppressions):
        effective_policy = policy.model_copy(update={"suppressions": collected_sups})

    provenance = _build_provenance(cfg, lean_version=jr.lean_version or v1_report.lean_version, project_cfg=project_cfg)
    try:
        facts = validate_and_freeze(
            plan,
            batches,
            resolutions,
            run_id=run_id,
            provenance=provenance,
            targets=targets,
            results=target_results,
            errors=diags,
            excluded_constants=v1_report.excluded_constants,
            skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
            external_gate_notes=v1_report.external_gate_notes,
        )
        return decide_report(facts, effective_policy)
    except ContractValidationError as exc:
        return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc)


def audit_v2_with_v1(
    request: AuditRequest,
    policy: Policy | None = None,
) -> tuple[AuditReportV2, AuditReport]:
    """Execute the real audit pipeline once and return both Protocol 2.0 and legacy v1 reports."""
    cfg = request.config
    effective_policy = policy or resolve_effective_policy(
        command=request.mode,
        strict=cfg.strict,
        allow_empty=cfg.allow_empty,
    )
    run_id = f"run_{uuid.uuid4().hex[:12]}"

    if request.mode == "diff":
        repo = (request.repo_dir or request.target).resolve()
        base_ref = request.git_base or "origin/main"
        v2_file_records: list[RawDeclRecord] = []
        v2_def_issues: dict[Path, list[tuple[str, str, str]]] = {}
        v1_report, diff_meta = audit_git_diff_bundle(
            base_ref,
            repo,
            cfg,
            v2_file_collector=v2_file_records,
            attach_external_gates=False,
            v2_def_collector=v2_def_issues,
        )
        extra_diags: list[Diagnostic] = []
        empty_reason: EmptyReason | None = None
        if diff_meta.fatal_error:
            extra_diags.append(
                Diagnostic(
                    code=diff_meta.error_code or "git_diff_fatal",
                    message=diff_meta.fatal_error,
                    impact=DiagnosticImpact.FATAL,
                )
            )
        elif diff_meta.empty_reason == "no_changes" and not v1_report.results and not v1_report.errors and not diff_meta.read_errors:
            empty_reason = EmptyReason.NO_CHANGES
        elif not v1_report.results and not v1_report.errors and not diff_meta.read_errors and effective_policy.allow_empty:
            empty_reason = EmptyReason.ALLOWED_EMPTY

        sup_pairs = [(_safe_rel_path(r.file_path, repo), r.file_sup) for r in v2_file_records]
        merged_sups = _collect_suppressions(
            diff_meta.project_cfg,
            sup_pairs,
            extra=effective_policy.suppressions,
            targets=(diff_meta.execution_plan.targets if diff_meta.execution_plan is not None else ()),
        )
        if merged_sups != list(effective_policy.suppressions):
            effective_policy = effective_policy.model_copy(update={"suppressions": merged_sups})

        # Separate non-fatal errors when diff_meta already recorded a fatal_error to avoid duplicating.
        err_list = [] if diff_meta.fatal_error else list(v1_report.errors)
        provenance = _build_provenance(
            cfg,
            lean_version=v1_report.lean_version,
            project_cfg=diff_meta.project_cfg,
            is_diff=True,
            git_base=diff_meta.git_base,
            merge_base=diff_meta.merge_base,
            head=diff_meta.head,
        )
        revoked_v1_lsg207: list[tuple[Path, str, str, str, list[str], str | None]] = []
        try:
            facts = _build_facts_from_raw_records(
                run_id=run_id,
                base_root=repo,
                cfg=cfg,
                project_cfg=diff_meta.project_cfg,
                raw_records=v2_file_records,
                extra_results=v1_report.results,
                errors=err_list,
                extra_diagnostics=extra_diags,
                lean_version=v1_report.lean_version,
                excluded_constants=v1_report.excluded_constants,
                skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
                external_gate_notes=v1_report.external_gate_notes,
                is_diff=True,
                git_base=diff_meta.git_base,
                merge_base=diff_meta.merge_base,
                head=diff_meta.head,
                empty_reason=empty_reason,
                target_is_file=False,
                attach_external_report=None if diff_meta.fatal_error else v1_report,
                external_target_path=repo,
                pre_plan=None if diff_meta.fatal_error else diff_meta.execution_plan,
                diff_defs_by_file=v2_def_issues,
                snapshot_overrides=_build_snapshot_overrides(diff_meta, repo) if diff_meta.base_commit else None,
                diff_incomplete_pairs=_build_incomplete_diff_pairs(diff_meta, repo) if (not diff_meta.fatal_error and cfg.check_diff_equiv) else (),
                diff_snapshots_by_file=(
                    {
                        lp.resolve(): (
                            diff_meta.base_snapshots[lp].snapshot_digest,
                            diff_meta.base_snapshots[lp].snapshot_complete,
                            diff_meta.head_snapshots[lp].snapshot_digest,
                            diff_meta.head_snapshots[lp].snapshot_complete,
                        )
                        for lp in diff_meta.base_snapshots
                        if lp in diff_meta.head_snapshots
                    }
                    if not diff_meta.fatal_error
                    else None
                ),
                revoked_v1_lsg207=revoked_v1_lsg207,
            )
            if revoked_v1_lsg207:
                _rev_by_key = {
                    (p.resolve(), dn): (rt, rd, rdirs, rtag)
                    for p, dn, rt, rd, rdirs, rtag in revoked_v1_lsg207
                }
                for _r in v1_report.results:
                    _key = (Path(_r.file_path).resolve(), _r.decl_name)
                    if _key not in _rev_by_key:
                        continue
                    _rt, _rd, _rdirs, _rtag = _rev_by_key[_key]
                    _updated_f = []
                    _changed = False
                    for _f in _r.findings:
                        if _f.rule_id == "LSG207":
                            _updated_f.append(
                                _f.model_copy(
                                    update={
                                        "machine_verified": False,
                                        "title": _rt,
                                        "detail": _rd,
                                    }
                                )
                            )
                            _changed = True
                        else:
                            _updated_f.append(_f)
                    if _changed:
                        _r.findings = _updated_f
                    if _r.diff_equivalence is not None:
                        _eq1 = _r.diff_equivalence
                        _orig_rel = _eq1.relation
                        _eq_upd: dict[str, object] = {}
                        if "HEAD_TO_BASE" in _rdirs:
                            _eq_upd["forward_qualified"] = False
                            _eq_upd["forward_proved"] = False
                        if "BASE_TO_HEAD" in _rdirs:
                            _eq_upd["backward_qualified"] = False
                            _eq_upd["backward_proved"] = False
                        if "SEPARATION" in _rdirs:
                            _eq_upd["separation_qualified"] = False
                            _eq_upd["separated_proved"] = False
                        if _orig_rel in ("WEAKER", "STRONGER", "SEPARATED", "EQUIVALENT"):
                            _eq_upd["relation"] = "INCOMPARABLE"
                            if _orig_rel in ("WEAKER", "SEPARATED"):
                                _eq_upd["structural_risk"] = True
                        if _rtag and not _eq1.receipt_incomplete_reason:
                            _eq_upd["receipt_incomplete_reason"] = _rtag
                        if _eq_upd:
                            _r.diff_equivalence = _eq1.model_copy(update=_eq_upd)
                            _changed = True
                    if _changed:
                        _err_msg = f"[diff:incomplete] {_r.decl_name}: {_rt}"
                        if _err_msg not in v1_report.errors:
                            v1_report.errors.append(_err_msg)
            return decide_report(facts, effective_policy), v1_report
        except ContractValidationError as exc:
            return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc), v1_report

    target_path = request.target
    if target_path.is_file():
        resolved = target_path.resolve()
        project_cfg = load_project_config(
            resolved,
            explicit_config=cfg.config_path,
            ignore_repo_config=cfg.ignore_repo_config or cfg.strict,
        )
        probe = extract_file_ir(
            resolved,
            decl_name=None,
            extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
            timeout_s=cfg.extract_timeout_s,
            allow_meta_exec=project_cfg.allow_metaprogramming,
        )
        v1_report = AuditReport(
            lean_version=probe.leanVersion,
            target=str(target_path),
            excluded_constants=list(probe.excludedConstants),
        )
        cache = _make_model_cache(cfg)

        if cfg.roots:
            jr_collector: list[JointRootRawRecord] = []
            results, errors = _audit_joint_roots(
                resolved,
                probe,
                cfg.roots,
                cfg,
                project_cfg,
                cache=cache,
                v2_collector=jr_collector,
            )
            v1_report.results.extend(results)
            v1_report.errors.extend(errors)
            jr = jr_collector[0] if jr_collector else JointRootRawRecord(
                file_path=resolved,
                requested_roots=list(cfg.roots),
                missing_roots=list(cfg.roots),
                probe_ok=probe.ok,
                probe_error=probe.error,
                lean_version=probe.leanVersion,
                project_cfg=project_cfg,
            )
            v2_report = _audit_joint_roots_v2(
                run_id=run_id,
                target_path=resolved,
                cfg=cfg,
                project_cfg=project_cfg,
                jr=jr,
                v1_report=v1_report,
                policy=effective_policy,
            )
            return v2_report, v1_report

        base_root = resolved.parent
        resolutions: list[TargetResolution] = []
        extra_diags = []
        eff_probe = probe
        decl_pre_errs: list[str] = []
        if cfg.decl_name and (probe.ok or probe.declarations or probe.excludedConstants):
            eff_probe, _decl_res, decl_pre_errs = _resolve_single_decl_target(
                resolved, probe, cfg.decl_name, base_root=base_root
            )
            resolutions.append(_decl_res)
            if decl_pre_errs:
                v1_report.errors.extend(decl_pre_errs)
                _dcode = {
                    TargetResolutionStatus.MISSING: "missing_declaration",
                    TargetResolutionStatus.AMBIGUOUS: "ambiguous_declaration",
                    TargetResolutionStatus.EXCLUDED: "excluded_declaration",
                    TargetResolutionStatus.ERROR: "declaration_resolution_error",
                }.get(_decl_res.status, "missing_declaration")
                extra_diags.append(
                    Diagnostic(code=_dcode, message=decl_pre_errs[0], impact=DiagnosticImpact.FATAL)
                )
                _cand_idx = build_target_index_from_probes(
                    base_root,
                    {resolved: probe},
                    project=base_root.name or "lean-faith",
                    snapshot_fn=_file_snapshot_digest,
                )
                _cand_pool = [e.target for e in _cand_idx.entries]
                if _decl_res.candidate_ids:
                    _ax_idx = _build_prop_axiom_index(base_root, {resolved: probe})
                    _cand_pool.extend(e.target for e in _ax_idx.entries)
                _cand_refs = _collect_resolution_candidate_refs(
                    resolutions, _cand_pool
                )
                _provenance_err = _build_provenance(cfg, lean_version=probe.leanVersion, project_cfg=project_cfg)
                try:
                    _err_facts = validate_and_freeze(
                        [],
                        [],
                        resolutions,
                        run_id=run_id,
                        provenance=_provenance_err,
                        targets=_cand_refs,
                        results=[],
                        errors=extra_diags,
                        excluded_constants=v1_report.excluded_constants,
                        skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
                        external_gate_notes=v1_report.external_gate_notes,
                    )
                    return decide_report(_err_facts, effective_policy), v1_report
                except ContractValidationError as exc:
                    return build_contract_error_report(run_id=run_id, provenance=_provenance_err, policy=effective_policy, error=exc), v1_report

        has_ext_file = bool(
            cfg.with_axiom_audit
            or cfg.safeverify_spec is not None
            or cfg.comparator_config is not None
        )
        single_plan = _preplan_files(
            base_root=base_root,
            cfg=cfg,
            project_cfg=project_cfg,
            file_entries=[(resolved, eff_probe)],
            is_diff=False,
            target_is_file=True,
            include_external_gates=has_ext_file,
            external_target_path=resolved,
            scope_decls=[d.declName for d in probe.declarations],
        )
        raw_records: list[RawDeclRecord] = []
        if not decl_pre_errs:
            results, skipped, errors = _audit_extracted_file(
                resolved,
                eff_probe,
                cfg,
                project_cfg,
                cache=cache,
                v2_collector=raw_records,
                preallocated_targets=single_plan.targets_by_file.get(resolved),
                scope_decls=[d.declName for d in probe.declarations],
            )
            v1_report.results.extend(results)
            v1_report.skipped_unchanged_decls += skipped
            v1_report.errors.extend(errors)
        if (
            cfg.strict
            and not cfg.allow_empty
            and probe.ok
            and not v1_report.results
            and not v1_report.errors
        ):
            v1_report.errors.append(
                f"No target declarations found in '{target_path}' (--strict requires at least one audited declaration)."
            )

        empty_reason = None
        if decl_pre_errs:
            pass
        elif not v1_report.results and not v1_report.errors and effective_policy.allow_empty:
            empty_reason = EmptyReason.ALLOWED_EMPTY
        elif not v1_report.results and not v1_report.errors:
            extra_diags.append(
                Diagnostic(
                    code="empty_target",
                    message=f"No target declarations found in '{target_path}'.",
                    impact=DiagnosticImpact.FATAL,
                )
            )

        sup_pairs = [(_safe_rel_path(r.file_path, base_root), r.file_sup) for r in raw_records]
        merged_sups = _collect_suppressions(
            project_cfg,
            sup_pairs,
            extra=effective_policy.suppressions,
            targets=single_plan.targets,
        )
        if merged_sups != list(effective_policy.suppressions):
            effective_policy = effective_policy.model_copy(update={"suppressions": merged_sups})

        provenance = _build_provenance(cfg, lean_version=probe.leanVersion, project_cfg=project_cfg)
        try:
            facts = _build_facts_from_raw_records(
                run_id=run_id,
                base_root=base_root,
                cfg=cfg,
                project_cfg=project_cfg,
                raw_records=raw_records,
                extra_results=v1_report.results,
                errors=v1_report.errors,
                extra_diagnostics=extra_diags,
                resolutions=resolutions,
                lean_version=probe.leanVersion,
                excluded_constants=v1_report.excluded_constants,
                skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
                external_gate_notes=v1_report.external_gate_notes,
                is_diff=False,
                empty_reason=empty_reason,
                target_is_file=True,
                attach_external_report=v1_report,
                external_target_path=resolved,
                pre_plan=single_plan,
            )
            return decide_report(facts, effective_policy), v1_report
        except ContractValidationError as exc:
            return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc), v1_report

    # Directory mode
    dir_root = target_path.resolve()
    project_cfg = load_project_config(
        target_path,
        explicit_config=cfg.config_path,
        ignore_repo_config=cfg.ignore_repo_config or cfg.strict,
    )
    all_lean_files = sorted(p for p in target_path.rglob("*.lean") if ".lake" not in p.parts)
    lean_files = [p for p in all_lean_files if not project_cfg.is_path_excluded(p, base_dir=target_path)]
    v1_report = AuditReport(target=str(target_path))
    provenance = _build_provenance(cfg, project_cfg=project_cfg)

    if not all_lean_files:
        empty_reason = EmptyReason.ALLOWED_EMPTY if effective_policy.allow_empty else None
        extra_diags = []
        if not effective_policy.allow_empty:
            msg = f"No .lean files found under '{target_path}' (pass --allow-empty to permit empty directories)."
            v1_report.errors.append(msg)
            extra_diags.append(Diagnostic(code="empty_directory", message=msg, impact=DiagnosticImpact.FATAL))
        try:
            facts = _build_facts_from_raw_records(
                run_id=run_id,
                base_root=dir_root,
                cfg=cfg,
                project_cfg=project_cfg,
                raw_records=[],
                extra_diagnostics=extra_diags,
                empty_reason=empty_reason,
                target_is_file=False,
            )
            return decide_report(facts, effective_policy), v1_report
        except ContractValidationError as exc:
            return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc), v1_report

    if not lean_files:
        msg = (
            f"All {len(all_lean_files)} .lean file(s) under '{target_path}' were excluded by "
            "lean-faith.toml paths.exclude."
        )
        v1_report.errors.append(msg)
        try:
            facts = _build_facts_from_raw_records(
                run_id=run_id,
                base_root=dir_root,
                cfg=cfg,
                project_cfg=project_cfg,
                raw_records=[],
                extra_diagnostics=[Diagnostic(code="all_files_excluded", message=msg, impact=DiagnosticImpact.FATAL)],
                target_is_file=False,
            )
            return decide_report(facts, effective_policy), v1_report
        except ContractValidationError as exc:
            return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc), v1_report

    import os
    from concurrent.futures import ThreadPoolExecutor

    batch_ir = extract_files_batch(
        lean_files,
        decl_name=None,
        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
        timeout_s=max(cfg.extract_timeout_s, 180.0),
        allow_meta_exec=project_cfg.allow_metaprogramming,
    )
    dir_scope_decls = _build_global_scope_decls(batch_ir)
    if cfg.roots:
        for _pr in batch_ir.values():
            if _pr is None:
                continue
            if _pr.leanVersion and not v1_report.lean_version:
                v1_report.lean_version = _pr.leanVersion
            v1_report.excluded_constants.extend(_pr.excludedConstants)
        joint_res = _resolve_directory_roots(
            dir_root,
            batch_ir,
            cfg.roots,
            all_lean_files=all_lean_files,
            project_cfg=project_cfg,
            expected_lean_files=lean_files,
        )
        cache = _make_model_cache(cfg)
        if joint_res.cross_file or joint_res.resolved_file_path is None:
            _jr_errs = _format_joint_resolution_errors(joint_res)
            if not _jr_errs:
                _jr_errs = [
                    f"None of the requested --roots ({', '.join(cfg.roots)}) were found under '{target_path}'."
                ]
            v1_report.errors.extend(_jr_errs)
            if joint_res.error_code:
                _jr_diags = [
                    Diagnostic(code=joint_res.error_code, message=m, impact=DiagnosticImpact.FATAL)
                    for m in _jr_errs
                ]
            else:
                _jr_diags = [
                    Diagnostic(
                        code=_joint_resolution_diag_code(r.status),
                        message=r.reason or f"Root declaration {r.requested_name!r} ({r.status.value})",
                        impact=DiagnosticImpact.FATAL,
                    )
                    for r in joint_res.resolutions
                    if r.status != TargetResolutionStatus.RESOLVED
                ] or [
                    Diagnostic(code="missing_joint_root", message=_jr_errs[0], impact=DiagnosticImpact.FATAL)
                ]
            _excl_files = {
                lf.resolve(): "excluded by lean-faith.toml paths.exclude"
                for lf in all_lean_files
                if project_cfg.is_path_excluded(lf, base_dir=dir_root)
            }
            _g_idx = build_target_index_from_probes(
                dir_root,
                batch_ir,
                project=dir_root.name or "lean-faith",
                excluded_files=_excl_files,
                snapshot_fn=_file_snapshot_digest,
            )
            _cand_refs = _collect_resolution_candidate_refs(
                joint_res.resolutions, [e.target for e in _g_idx.entries]
            )
            try:
                facts = validate_and_freeze(
                    [],
                    [],
                    list(joint_res.resolutions),
                    run_id=run_id,
                    provenance=provenance,
                    targets=_cand_refs,
                    results=[],
                    errors=_jr_diags,
                    excluded_constants=v1_report.excluded_constants,
                    skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
                    external_gate_notes=v1_report.external_gate_notes,
                )
                return decide_report(facts, effective_policy), v1_report
            except ContractValidationError as exc:
                return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc), v1_report
        root_file = joint_res.resolved_file_path
        root_probe = next((p for fp, p in batch_ir.items() if p is not None and fp.resolve() == root_file), None)
        if root_probe is None:
            _miss_msg = f"{INCOMPLETE_BATCH_SCOPE}: batch IR extraction returned no result for {root_file}"
            v1_report.errors.append(_miss_msg)
            _miss_diags = [Diagnostic(code=INCOMPLETE_BATCH_SCOPE, message=_miss_msg, impact=DiagnosticImpact.FATAL)]
            try:
                facts = validate_and_freeze(
                    [], [], list(joint_res.resolutions), run_id=run_id, provenance=provenance,
                    targets=list(joint_res.candidate_targets), results=[], errors=_miss_diags,
                    excluded_constants=v1_report.excluded_constants,
                    skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
                    external_gate_notes=v1_report.external_gate_notes,
                )
                return decide_report(facts, effective_policy), v1_report
            except ContractValidationError as exc:
                return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc), v1_report
        jr_collector: list[JointRootRawRecord] = []
        results, errors = _audit_joint_roots(
            root_file,
            root_probe,
            cfg.roots,
            cfg,
            project_cfg,
            cache=cache,
            v2_collector=jr_collector,
            pre_joint_resolution=joint_res,
            scope_decls=dir_scope_decls,
        )
        v1_report.results.extend(results)
        v1_report.errors.extend(errors)
        jr = jr_collector[0] if jr_collector else JointRootRawRecord(
            file_path=root_file,
            requested_roots=list(cfg.roots),
            missing_roots=list(joint_res.missing_names),
            probe_ok=root_probe.ok,
            probe_error=root_probe.error,
            lean_version=root_probe.leanVersion,
            project_cfg=project_cfg,
            candidate_targets=list(joint_res.candidate_targets),
            resolutions=list(joint_res.resolutions),
            member_identity_map=dict(joint_res.member_identity_map),
            member_id_by_name=dict(joint_res.member_id_by_name),
            stable_key_by_id=dict(joint_res.stable_key_by_id),
            snapshot_by_id=dict(joint_res.snapshot_by_id),
        )
        v2_report = _audit_joint_roots_v2(
            run_id=run_id,
            target_path=root_file,
            cfg=cfg,
            project_cfg=project_cfg,
            jr=jr,
            v1_report=v1_report,
            policy=effective_policy,
        )
        return v2_report, v1_report

    dir_resolutions: list[TargetResolution] = []
    eff_lean_files = lean_files
    eff_batch_ir = batch_ir
    if cfg.decl_name:
        for _pr in batch_ir.values():
            if _pr is None:
                continue
            if _pr.leanVersion and not v1_report.lean_version:
                v1_report.lean_version = _pr.leanVersion
            v1_report.excluded_constants.extend(_pr.excludedConstants)
        matched_files, filtered_probes, _decl_res, decl_pre_errs, _cand_refs = _resolve_directory_single_decl(
            dir_root,
            batch_ir,
            cfg.decl_name,
            all_lean_files=all_lean_files,
            project_cfg=project_cfg,
            expected_lean_files=lean_files,
        )
        dir_resolutions.append(_decl_res)
        if decl_pre_errs:
            v1_report.errors.extend(decl_pre_errs)
            _decl_diag_code = (
                INCOMPLETE_BATCH_SCOPE
                if _decl_res.reason and _decl_res.reason.startswith(f"{INCOMPLETE_BATCH_SCOPE}:")
                else _decl_resolution_diag_code(_decl_res.status)
            )
            _err_diags = [
                Diagnostic(
                    code=_decl_diag_code,
                    message=decl_pre_errs[0],
                    impact=DiagnosticImpact.FATAL,
                )
            ]
            _prov_err = _build_provenance(cfg, lean_version=v1_report.lean_version, project_cfg=project_cfg)
            try:
                _err_facts = validate_and_freeze(
                    [], [], dir_resolutions, run_id=run_id, provenance=_prov_err,
                    targets=_cand_refs, results=[], errors=_err_diags,
                    excluded_constants=v1_report.excluded_constants,
                    skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
                    external_gate_notes=v1_report.external_gate_notes,
                )
                return decide_report(_err_facts, effective_policy), v1_report
            except ContractValidationError as exc:
                return build_contract_error_report(run_id=run_id, provenance=_prov_err, policy=effective_policy, error=exc), v1_report
        eff_lean_files = matched_files
        eff_batch_ir = filtered_probes
        v1_report.excluded_constants.clear()

    has_ext_dir = bool(cfg.with_axiom_audit or cfg.comparator_config is not None)
    dir_plan = _preplan_files(
        base_root=dir_root,
        cfg=cfg,
        project_cfg=project_cfg,
        file_entries=[(lf.resolve(), eff_batch_ir.get(lf.resolve())) for lf in eff_lean_files],
        is_diff=False,
        target_is_file=False,
        include_external_gates=has_ext_dir,
        external_target_path=dir_root,
        scope_decls=dir_scope_decls,
    )
    cache = _make_model_cache(cfg)
    block_cache: dict[Path, list[DeclBlock]] = {}
    block_cache_lock = threading.Lock()
    raw_lock = threading.Lock()
    dir_raw_records: list[RawDeclRecord] = []

    def _run_one_file_v2(lf: Path) -> tuple[str, list[DeclAuditResult], list[ExcludedConstIR], int, list[str]]:
        resolved_lf = lf.resolve()
        probe = eff_batch_ir.get(resolved_lf)
        if probe is None:
            return "", [], [], 0, [f"Batch IR extraction returned no result for {resolved_lf}"]
        local_raw: list[RawDeclRecord] = []
        res, sk, errs = _audit_extracted_file(
            resolved_lf,
            probe,
            cfg,
            project_cfg,
            cache=cache,
            block_cache=block_cache,
            block_cache_lock=block_cache_lock,
            v2_collector=local_raw,
            preallocated_targets=dir_plan.targets_by_file.get(resolved_lf),
            scope_decls=dir_scope_decls,
        )
        with raw_lock:
            dir_raw_records.extend(local_raw)
        return probe.leanVersion, res, list(probe.excludedConstants), sk, errs

    workers = min(len(eff_lean_files), max(1, min(6, os.cpu_count() or 1)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for lver, results, excluded, skipped, errors in pool.map(_run_one_file_v2, eff_lean_files):
            if lver and not v1_report.lean_version:
                v1_report.lean_version = lver
            v1_report.results.extend(results)
            v1_report.excluded_constants.extend(excluded)
            v1_report.skipped_unchanged_decls += skipped
            v1_report.errors.extend(errors)

    if (
        cfg.strict
        and not cfg.allow_empty
        and not v1_report.results
        and not v1_report.errors
    ):
        v1_report.errors.append(
            f"No target declarations found across {len(lean_files)} .lean file(s) under '{target_path}'."
        )

    extra_diags = []
    empty_reason = None
    if not v1_report.results and not v1_report.errors:
        if effective_policy.allow_empty:
            empty_reason = EmptyReason.ALLOWED_EMPTY
        else:
            extra_diags.append(
                Diagnostic(
                    code="empty_target",
                    message=f"No target declarations found across {len(lean_files)} .lean file(s) under '{target_path}'.",
                    impact=DiagnosticImpact.FATAL,
                )
            )

    sup_pairs = [(_safe_rel_path(r.file_path, dir_root), r.file_sup) for r in dir_raw_records]
    merged_sups = _collect_suppressions(
        project_cfg,
        sup_pairs,
        extra=effective_policy.suppressions,
        targets=dir_plan.targets,
    )
    if merged_sups != list(effective_policy.suppressions):
        effective_policy = effective_policy.model_copy(update={"suppressions": merged_sups})

    provenance = _build_provenance(cfg, lean_version=v1_report.lean_version, project_cfg=project_cfg)
    try:
        facts = _build_facts_from_raw_records(
            run_id=run_id,
            base_root=dir_root,
            cfg=cfg,
            project_cfg=project_cfg,
            raw_records=dir_raw_records,
            extra_results=v1_report.results,
            errors=v1_report.errors,
            extra_diagnostics=extra_diags,
            resolutions=dir_resolutions,
            lean_version=v1_report.lean_version,
            excluded_constants=v1_report.excluded_constants,
            skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
            external_gate_notes=v1_report.external_gate_notes,
            is_diff=False,
            empty_reason=empty_reason,
            target_is_file=False,
            attach_external_report=v1_report,
            external_target_path=dir_root,
            pre_plan=dir_plan,
        )
        return decide_report(facts, effective_policy), v1_report
    except ContractValidationError as exc:
        return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc), v1_report


def plan_extracted_file_v2(
    file_path: Path,
    probe: ProbeOutput | None,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    *,
    scope_decls: Sequence[str] | None = None,
) -> ExecutionPlan:
    """Build the Protocol 2.0 :class:`ExecutionPlan` for a pre-extracted single file."""
    resolved = file_path.resolve()
    has_ext_file = bool(
        cfg.with_axiom_audit
        or cfg.safeverify_spec is not None
        or cfg.comparator_config is not None
    )
    eff_scope = (
        list(scope_decls)
        if scope_decls is not None
        else ([d.declName for d in probe.declarations] if probe is not None else None)
    )
    return _preplan_files(
        base_root=resolved.parent,
        cfg=cfg,
        project_cfg=project_cfg,
        file_entries=[(resolved, probe)],
        is_diff=False,
        target_is_file=True,
        include_external_gates=has_ext_file,
        external_target_path=resolved,
        scope_decls=eff_scope,
    )


def finalize_extracted_file_v2(
    *,
    run_id: str,
    file_path: Path,
    probe: ProbeOutput,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    raw_records: Sequence[RawDeclRecord],
    v1_results: Sequence[DeclAuditResult],
    v1_errors: Sequence[str],
    policy: Policy,
    pre_plan: ExecutionPlan | None = None,
    resolutions: Sequence[TargetResolution] = (),
    excluded_constants: Sequence[ExcludedConstIR] = (),
    skipped_unchanged_decls: int = 0,
    external_gate_notes: Sequence[str] = (),
) -> AuditReportV2:
    """Finalize a single pre-extracted file's real Protocol 2.0 report from collected raw records."""
    resolved = file_path.resolve()
    base_root = resolved.parent
    effective_policy = policy
    extra_diags: list[Diagnostic] = []
    empty_reason: EmptyReason | None = None
    if not v1_results and not v1_errors and effective_policy.allow_empty:
        empty_reason = EmptyReason.ALLOWED_EMPTY
    elif not v1_results and not v1_errors:
        extra_diags.append(
            Diagnostic(
                code="empty_target",
                message=f"No target declarations found in '{file_path}'.",
                impact=DiagnosticImpact.FATAL,
            )
        )

    sup_pairs = [(_safe_rel_path(r.file_path, base_root), r.file_sup) for r in raw_records]
    merged_sups = _collect_suppressions(
        project_cfg,
        sup_pairs,
        extra=effective_policy.suppressions,
        targets=(pre_plan.targets if pre_plan is not None else ()),
    )
    if merged_sups != list(effective_policy.suppressions):
        effective_policy = effective_policy.model_copy(update={"suppressions": merged_sups})

    provenance = _build_provenance(cfg, lean_version=probe.leanVersion, project_cfg=project_cfg)
    v1_report = AuditReport(
        lean_version=probe.leanVersion,
        target=str(file_path),
        results=list(v1_results),
        errors=list(v1_errors),
        excluded_constants=list(excluded_constants),
        skipped_unchanged_decls=skipped_unchanged_decls,
        external_gate_notes=list(external_gate_notes),
    )
    try:
        facts = _build_facts_from_raw_records(
            run_id=run_id,
            base_root=base_root,
            cfg=cfg,
            project_cfg=project_cfg,
            raw_records=raw_records,
            extra_results=v1_report.results,
            errors=v1_report.errors,
            extra_diagnostics=extra_diags,
            resolutions=resolutions,
            lean_version=probe.leanVersion,
            excluded_constants=v1_report.excluded_constants,
            skipped_unchanged_decls=v1_report.skipped_unchanged_decls,
            external_gate_notes=v1_report.external_gate_notes,
            is_diff=False,
            empty_reason=empty_reason,
            target_is_file=True,
            attach_external_report=v1_report,
            external_target_path=resolved,
            pre_plan=pre_plan,
        )
        return decide_report(facts, effective_policy)
    except ContractValidationError as exc:
        return build_contract_error_report(run_id=run_id, provenance=provenance, policy=effective_policy, error=exc)


def audit_v2(
    request: AuditRequest,
    policy: Policy | None = None,
) -> AuditReportV2:
    """Run an end-to-end Protocol 2.0 audit and return its single-decision :class:`AuditReportV2`."""
    report_v2, _ = audit_v2_with_v1(request, policy)
    return report_v2
