"""Core data contracts, Intermediate Representation (IR), and semantic fingerprinting."""

from __future__ import annotations

import hashlib
import json
import re
from enum import StrEnum
from typing import Any, Literal

from pydantic import BaseModel, Field

from lean_faith import __version__


class Severity(StrEnum):
    INFO = "info"
    WARN = "warn"
    HIGH = "high"
    CRITICAL = "critical"

    def rank(self) -> int:
        return {
            Severity.INFO: 0,
            Severity.WARN: 1,
            Severity.HIGH: 2,
            Severity.CRITICAL: 3,
        }[self]


class SCIDimension(StrEnum):
    """FormalRx SCI taxonomy top-level dimensions."""

    SEMANTIC = "S"
    CONSTRAINT = "C"
    IMPLEMENTATION = "I"
    HYGIENE = "H"


class BinderInfoIR(BaseModel):
    name: str
    prettyType: str
    isProp: bool
    isInstance: bool
    binderKind: str
    enumConstructors: list[str] = Field(default_factory=list)


class NatSubSignal(BaseModel):
    lhsPretty: str
    rhsPretty: str
    exprPretty: str
    pathConds: list[str] = Field(default_factory=list)
    localBinders: list[BinderInfoIR] = Field(default_factory=list)
    fromLocalDef: bool = False


class DivSignal(BaseModel):
    domainType: str
    denomPretty: str
    isNonzeroLiteral: bool
    exprPretty: str
    pathConds: list[str] = Field(default_factory=list)
    localBinders: list[BinderInfoIR] = Field(default_factory=list)
    fromLocalDef: bool = False


class LocalDefIR(BaseModel):
    name: str
    alias: str
    kind: str
    prettyType: str
    prettyBody: str
    shadowsStandard: bool
    structureFields: list[str] = Field(default_factory=list)
    equations: list[str] = Field(default_factory=list)


class AstSignals(BaseModel):
    natSubExprs: list[str] = Field(default_factory=list)
    natSubSites: list[NatSubSignal] = Field(default_factory=list)
    divExprs: list[DivSignal] = Field(default_factory=list)
    unboundedSupInf: list[str] = Field(default_factory=list)
    supCheckedInKernel: bool = False
    hasSupBoundHyp: bool = False
    suspiciousCoercions: list[str] = Field(default_factory=list)
    unusedTypeBinders: list[str] = Field(default_factory=list)
    unusedProofHyps: list[str] = Field(default_factory=list)
    conclusionIsNatNonneg: bool = False
    conclusionIsTautology: bool = False
    untrustedAxioms: list[str] = Field(default_factory=list)
    usedConstants: list[str] = Field(default_factory=list)
    premiseConstants: list[str] = Field(default_factory=list)
    implementedByDecls: list[str] = Field(default_factory=list)
    csimpDecls: list[str] = Field(default_factory=list)
    localExternDecls: list[str] = Field(default_factory=list)
    unsafeDecls: list[str] = Field(default_factory=list)
    csimpSmuggledAxioms: list[str] = Field(default_factory=list)
    autoImplicitVars: list[str] = Field(default_factory=list)


class DeclIR(BaseModel):
    schemaVersion: str = "0.1"
    declName: str
    kind: str
    isPrivate: bool = False
    isMacroGenerated: bool = False
    hasHygienicLocalDef: bool = False
    nativeVacuityProved: bool = False
    usesSorry: bool = False
    axiomsUsed: list[str] = Field(default_factory=list)
    docstring: str | None = None
    prettyType: str
    probeType: str = ""
    probeTypeVerified: bool = True
    openNamespace: str | None = None
    levelParams: list[str] = Field(default_factory=list)
    explicitTypeExcerpt: str = ""
    binders: list[BinderInfoIR] = Field(default_factory=list)
    conclusionPretty: str = ""
    conclusionIsFalse: bool = False
    conclusionIsNot: bool = False
    localDefs: list[LocalDefIR] = Field(default_factory=list)
    astSignals: AstSignals = Field(default_factory=AstSignals)


class ExcludedConstIR(BaseModel):
    name: str
    kind: str
    reason: str
    hasDeclRange: bool = False


class ProbeOutput(BaseModel):
    schemaVersion: str = "0.1"
    leanVersion: str = ""
    mode: str = "file"
    target: str = ""
    ok: bool = False
    error: str | None = None
    declarations: list[DeclIR] = Field(default_factory=list)
    definitions: list[LocalDefIR] = Field(default_factory=list)
    excludedConstants: list[ExcludedConstIR] = Field(default_factory=list)
    missedSourceDecls: list[str] = Field(default_factory=list)
    kernelTCBypass: bool = False
    kernelTCBypassLines: list[int] = Field(default_factory=list)
    evalSkippedCount: int = 0
    metaExecBlocked: list[str] = Field(default_factory=list)


class Finding(BaseModel):
    rule_id: str
    layer: Literal["L1-static", "L2-probe", "L3-llm", "L3-witness"]
    severity: Severity
    sci_dimension: SCIDimension
    sci_category: str
    title: str
    detail: str
    evidence: str | None = None
    machine_verified: bool = False


class DynamicProbeSummary(BaseModel):
    ran: bool = False
    batched: bool = False
    used_olean_import: bool = False
    probe_status: Literal["complete", "incomplete", "skipped"] = "skipped"
    incomplete_probes: list[str] = Field(default_factory=list)
    incomplete_reasons: list[str] = Field(default_factory=list)
    vacuity_checked: bool = False
    premises_contradictory: bool = False
    falsifiability_checked: bool = False
    negation_provable: bool = False
    plausible_checked: bool = False
    plausible_counterexample: str | None = None
    triviality_checked: bool = False
    conclusion_trivial_without_hyps: bool = False
    ablation_checked: bool = False
    redundant_hypotheses: list[str] = Field(default_factory=list)
    reachability_checked: bool = False
    reachable_traps: list[str] = Field(default_factory=list)
    elapsed_ms: int = 0
    notes: list[str] = Field(default_factory=list)


class EquivalenceResult(BaseModel):
    """Machine-checked bidirectional semantic relationship (BEq+ / ShadowBench SA-Pass)."""

    relation: Literal["EQUIVALENT", "STRONGER", "WEAKER", "SEPARATED", "INCOMPARABLE", "ERROR"]
    forward_proved: bool = False
    backward_proved: bool = False
    separated_proved: bool = False
    sa_pass: bool | None = None
    sa_pass_soft: float | None = None
    shadow_results: list[bool] = Field(default_factory=list)
    elapsed_ms: int = 0
    note: str = ""
    structural_risk: bool = False
    evidence_conflict: bool = False
    direction_receipts: dict[str, list[str]] = Field(default_factory=dict)
    forward_axioms: list[str] | None = None
    backward_axioms: list[str] | None = None
    separation_axioms: list[str] | None = None
    forward_qualified: bool = False
    backward_qualified: bool = False
    separation_qualified: bool = False
    direction_proof_receipts: dict[str, dict[str, Any]] = Field(default_factory=dict)
    environment_digest: str | None = None
    proof_artifacts: dict[str, str] = Field(default_factory=dict, exclude=True)
    receipt_incomplete_reason: str | None = Field(default=None, exclude=True)


class DivergingWitness(BaseModel):
    object_description: str = ""
    lean_truth_value: str = ""
    informal_truth_value: str = ""
    optional_lean_example: str | None = None
    kernel_verified: bool = False
    kernel_check_note: str | None = None


class FixRecheckResult(BaseModel):
    """Result of re-auditing a Layer 3 minimal suggested fix through Layers 0-2."""

    ran: bool = False
    compiles: bool = False
    l0_2_clean: bool = False
    remaining_findings: list[str] = Field(default_factory=list)
    unified_diff: str = ""
    note: str = ""


class ReviewConeDef(BaseModel):
    """A project-local semantic definition retained inside the Lean Compass review cone."""

    name: str
    kind: str
    file: str
    depth: int
    shadows_standard: bool = False


class ReviewConeSummary(BaseModel):
    """Lean Compass asymmetric type/value dependency pruning metrics for a declaration."""

    root_decl: str
    total_project_decls: int
    total_project_defs: int
    pruned_theorem_count: int
    review_cone_nodes: int
    compression_ratio: float
    key_local_defs: list[ReviewConeDef] = Field(default_factory=list)


class LLMVerdict(BaseModel):
    ran: bool = False
    cached: bool = False
    model: str | None = None
    dealiased: bool = True
    samples: int = 1
    blind_translation: str = ""
    verdict: Literal[
        "ALIGNED", "SUSPICIOUS", "MISFORMALIZED", "UNDECIDABLE", "UNSPECIFIED", "SKIPPED"
    ] = "SKIPPED"
    sci_category: str = ""
    summary: str = ""
    missing_context: list[str] = Field(default_factory=list)
    suggested_lean_signature: str | None = None
    fix_equivalence: EquivalenceResult | None = None
    fix_recheck: FixRecheckResult | None = None
    diverging_witness: DivergingWitness | None = None
    prompt_tokens: int = 0
    completion_tokens: int = 0
    historical_prompt_tokens: int | None = None
    historical_completion_tokens: int | None = None
    request_digest: str | None = None
    cache_stage_digests: dict[str, str] = Field(default_factory=dict)
    stage_status: Literal["completed", "abstained", "error", "skipped"] = "skipped"
    error_reason: str | None = None
    abstain_reason: str | None = None
    model_calls: int = 0
    numeric_checks_run: int = 0
    numeric_not_run_reason: str | None = None
    numeric_outcome: dict[str, object] | None = None
    candidate_member: str | None = None
    candidate_ids: list[str] = Field(default_factory=list)


class DeclAuditResult(BaseModel):
    decl_name: str
    file_path: str
    lifecycle_stage: Literal["pre-proof", "post-proof"]
    fingerprint: str
    pretty_type: str
    joint_roots: list[str] = Field(default_factory=list)
    spec_source: str | None = None
    spec_text: str | None = None
    blueprint_node_id: str | None = None
    local_defs: list[LocalDefIR] = Field(default_factory=list)
    review_cone: ReviewConeSummary | None = None
    probe_status: Literal["complete", "incomplete", "skipped"] = "skipped"
    incomplete_probes: list[str] = Field(default_factory=list)
    dynamic_probes: DynamicProbeSummary = Field(default_factory=DynamicProbeSummary)
    diff_equivalence: EquivalenceResult | None = None
    llm_verdict: LLMVerdict = Field(default_factory=LLMVerdict)
    findings: list[Finding] = Field(default_factory=list)
    suppressed_rules: list[str] = Field(default_factory=list)

    @property
    def max_severity(self) -> Severity | None:
        if not self.findings:
            return None
        return max((f.severity for f in self.findings), key=lambda s: s.rank())


class AuditReport(BaseModel):
    tool: str = "lean-faith"
    version: str = __version__
    lean_version: str = ""
    target: str
    results: list[DeclAuditResult] = Field(default_factory=list)
    excluded_constants: list[ExcludedConstIR] = Field(default_factory=list)
    skipped_unchanged_decls: int = 0
    external_gate_notes: list[str] = Field(default_factory=list)
    errors: list[str] = Field(default_factory=list)

    @property
    def total_tokens(self) -> int:
        return sum(
            r.llm_verdict.prompt_tokens + r.llm_verdict.completion_tokens
            for r in self.results
        )

    @property
    def max_severity(self) -> Severity | None:
        sevs = [r.max_severity for r in self.results if r.max_severity is not None]
        if not sevs:
            return None
        return max(sevs, key=lambda s: s.rank())

    @property
    def incomplete_count(self) -> int:
        return sum(1 for r in self.results if r.probe_status == "incomplete")

    @property
    def has_incomplete(self) -> bool:
        return self.incomplete_count > 0 or bool(self.errors)


def _normalize_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


FOUNDATIONAL_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_FOUNDATIONAL_AXIOMS = FOUNDATIONAL_AXIOMS

NON_SUPPRESSIBLE_RULES = frozenset(
    {"LSG017", "LSG018", "LSG019", "LSG020", "LSG207", "LSG208", "LSG209", "LSG210"}
)


def compute_trust_digest(decl: DeclIR) -> str:
    """Compute a proof-trust digest covering `sorry`, non-foundational axioms, and TCB signals.

    Separate from `compute_fingerprint` (which is proof-body-immune for LLM caching) so
    `lean-faith diff` ALWAYS re-audits a theorem whose proof regressed to `sorry`, a custom
    `axiom`, `native_decide`, or `@[csimp]`/`@[implemented_by]` without changing its signature,
    while benign proof refactors that only differ in foundational axioms (`propext`/
    `Classical.choice`/`Quot.sound`) remain skipped.
    """
    non_foundational = sorted(ax for ax in decl.axiomsUsed if ax not in _FOUNDATIONAL_AXIOMS)
    payload = {
        "uses_sorry": decl.usesSorry,
        "non_foundational_axioms": non_foundational,
        "untrusted_axioms": sorted(decl.astSignals.untrustedAxioms),
        "csimp": sorted(decl.astSignals.csimpDecls),
        "implemented_by": sorted(decl.astSignals.implementedByDecls),
        "local_extern": sorted(decl.astSignals.localExternDecls),
        "unsafe": sorted(decl.astSignals.unsafeDecls),
        "smuggled": sorted(decl.astSignals.csimpSmuggledAxioms),
    }
    encoded = json.dumps(payload, sort_keys=True, ensure_ascii=False).encode("utf-8")
    return "trust:" + hashlib.sha256(encoded).hexdigest()


def compute_fingerprint(
    decl: DeclIR,
    spec_text: str | None = None,
    rules_version: str = "0.1",
) -> str:
    """Compute a proof-body-immune SHA-256 fingerprint for caching Layer 3 calls.

    Edits inside `:= by ...` do not change `prettyType`, `explicitTypeExcerpt`,
    or `localDefs`, so cache hits cost 0 LLM tokens while proving.
    """
    payload = {
        "rules_version": rules_version,
        "decl_name": decl.declName,
        "pretty_type": _normalize_ws(decl.prettyType),
        "explicit_type": _normalize_ws(decl.explicitTypeExcerpt),
        "local_defs": [
            {
                "name": d.name,
                "kind": d.kind,
                "type": _normalize_ws(d.prettyType),
                "body": _normalize_ws(d.prettyBody),
                **({"equations": d.equations} if d.equations else {}),
            }
            for d in sorted(decl.localDefs, key=lambda x: x.name)
        ],
        "spec_text": _normalize_ws(spec_text or ""),
    }
    encoded = json.dumps(payload, sort_keys=True, ensure_ascii=False).encode("utf-8")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def compact_lean_for_llm(code: str, strip_docstrings: bool = True) -> str:
    """Compact Lean 4 source before sending to Layer 3 to slash input tokens (~40-55%)
    with zero loss of semantic fidelity.

    - Collapses multi-line `import ...` headers into a single summary line.
    - Strips `--` line comments (and `/-- ... -/` docstrings in blind mode).
    - Omits `:= by ...` proof bodies of auxiliary `theorem`/`lemma` declarations while
      preserving 100% of `def`, `abbrev`, `structure`, `inductive`, and `instance` bodies.
    """
    text = code.replace("\r\n", "\n")
    if strip_docstrings:
        text = re.sub(r"/--.*?-\/", "", text, flags=re.DOTALL)
    # Remove block comments /- ... -/ (non-doc)
    text = re.sub(r"/-(?!-).*?-\/", "", text, flags=re.DOTALL)

    lines = text.splitlines()
    imports: list[str] = []
    out_lines: list[str] = []
    skipping_thm_proof = False
    thm_indent = 0

    for raw_line in lines:
        stripped = raw_line.strip()
        # Keep our synthetic target header comment
        if stripped.startswith("-- TARGET DECLARATION"):
            out_lines.append(stripped)
            continue
        # Strip pure line comments
        if stripped.startswith("--"):
            continue
        # Collect import lines into a compact 1-line summary
        if re.match(r"^(?:public\s+)?import\s+", stripped):
            mod = re.sub(r"^(?:public\s+)?import\s+", "", stripped).strip()
            imports.append(mod)
            continue

        # Detect start of proof body inside an auxiliary `theorem`/`lemma` (NOT `def`/`structure`)
        if skipping_thm_proof:
            indent = len(raw_line) - len(raw_line.lstrip(" "))
            if stripped and indent <= thm_indent and re.match(
                r"^(?:@\[|private|protected|noncomputable|unsafe|partial|theorem|lemma|def|abbrev|structure|inductive|class|instance|section|namespace|end|variable|open|universe|axiom)\b",
                stripped,
            ):
                skipping_thm_proof = False
            else:
                continue

        # Strip inline trailing `--` comment (safe when not inside string quotes)
        if " --" in raw_line and '"' not in raw_line:
            raw_line = raw_line.split(" --", 1)[0].rstrip()
            stripped = raw_line.strip()

        if not stripped:
            if out_lines and out_lines[-1] != "":
                out_lines.append("")
            continue

        # If a `theorem`/`lemma` header ends with `:= by` (multi-line tactic proof), replace proof with `:= <proof>`
        if re.match(r"^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\b", stripped):
            thm_indent = len(raw_line) - len(raw_line.lstrip(" "))
            if re.search(r":=\s*by\s*$", stripped):
                out_lines.append(re.sub(r":=\s*by\s*$", ":= <proof>", raw_line))
                skipping_thm_proof = True
                continue

        out_lines.append(raw_line.rstrip())

    header_parts: list[str] = []
    if imports:
        preview = ", ".join(imports[:5])
        suffix = f", +{len(imports) - 5} more" if len(imports) > 5 else ""
        header_parts.append(f"-- [imports: {preview}{suffix}]")

    body = "\n".join(out_lines).strip()
    if header_parts:
        return "\n".join(header_parts) + "\n" + body
    return body


def render_dealiased_declaration(decl: DeclIR, dealias: bool = True) -> tuple[str, list[str]]:
    """Render declaration signature + expanded local defs, optionally masking local names.

    Prevents LLMs from guessing standard textbook meanings from flattering local def names.
    """
    sig = decl.prettyType
    defs_rendered: list[str] = []

    # Sort longest names first to avoid partial suffix collisions during substitution
    ordered_defs = sorted(decl.localDefs, key=lambda d: len(d.name), reverse=True)
    replacements: list[tuple[str, str]] = []
    if dealias:
        for d in ordered_defs:
            replacements.append((d.name, d.alias))
            short = d.name.split(".")[-1]
            if short and short != d.name:
                replacements.append((short, d.alias))

    def _apply(text: str) -> str:
        if not dealias:
            return text
        out = text
        for orig, alias in replacements:
            out = re.sub(rf"\b{re.escape(orig)}\b", alias, out)
        return out

    sig_clean = _apply(sig)
    for d in decl.localDefs:
        display_name = d.alias if dealias else d.name
        ty_clean = _apply(d.prettyType)
        header = f"{d.kind} {display_name} : {ty_clean}"
        if d.equations:
            equations = "\n".join(_apply(eq) for eq in d.equations)
            defs_rendered.append(f"{header}\n-- Defining equations\n{equations}")
        else:
            defs_rendered.append(f"{header} := {_apply(d.prettyBody)}")

    return sig_clean, defs_rendered
