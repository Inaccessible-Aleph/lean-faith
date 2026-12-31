"""Layer 3: Cost-Optimized SOTA 3-Call Cascading Semantic Auditor (FormalRx-CC).

Architecture:
  - Pre-compaction (`compact_lean_for_llm`): strips boilerplate imports, comments, and helper
    theorem proof bodies (~40-55% token savings) while preserving 100% of `def`/`structure` bodies.
  - Call A (Fast Blind Back-Translator): literal clause-by-clause translation + algebraic expansion
    + helper definition audit (ZERO spec/comment leakage).
  - Call B (Fast Bidirectional Judge): atomic 6-point checklist (including incomplete formalization /
    uninstantiated witness detection) + calibrated `confidence` score.
  - Call C (Single Frontier Arbiter, optional `--escalate-model`): instead of re-running both
    Call A and Call B (4 calls), reuses Call A's blind translation and performs ONE deep frontier
    arbitration call ONLY on flagged, low-confidence, contradictory, or multi-definition cases
    (halving frontier cost while maximizing precision & recall!).
"""

from __future__ import annotations

import contextlib
import math
import os
import platform
import re
import uuid
from collections import Counter
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Any
from urllib.parse import urlsplit, urlunsplit

from lean_faith.audit_result import (
    Candidate,
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckStatus,
    Claim,
    ClaimKind,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    FindingDraft,
    Judgement,
    ModelRequest,
    ModelResult,
    ModelSource,
    ModelStage,
    ModelVerdict,
    NumericDetail,
    RetentionPolicy,
    TargetRef,
    Translation,
    Usage,
    VerificationStatus,
    canonical_digest,
)
from lean_faith.cache import (
    CachedCandidate,
    ModelCache,
    ModelCacheEntry,
    TargetBindingContext,
    _get_key_lock,
)
from lean_faith.config import ProjectConfig
from lean_faith.dep_slicer import build_decl_slice_with_defs
from lean_faith.equiv import check_statement_equivalence
from lean_faith.ir import (
    DeclIR,
    DivergingWitness,
    EquivalenceResult,
    Finding,
    FixRecheckResult,
    LLMVerdict,
    SCIDimension,
    Severity,
    compact_lean_for_llm,
    render_dealiased_declaration,
)
from lean_faith.num_falsifier import run_analytic_numeric_falsifier, should_run_numeric_check
from lean_faith.providers import ProviderLLMClient, call_provider_json, infer_provider
from lean_faith.witness_lifter import recheck_suggested_fix, verify_witness_with_receipt

LLM_TEMPLATE_VERSION = "formalrx-cc-v2.0"
LLM_PROTOCOL_VERSION = "model-cache-v2.0"
_VALID_MODEL_VERDICTS = frozenset({"ALIGNED", "SUSPICIOUS", "MISFORMALIZED", "UNDECIDABLE"})

_BLIND_SYSTEM_PROMPT = """You are a literal, ultra-precise Lean 4 semantics translator and algebraic auditor.
You are given ONLY a compacted Lean 4 declaration snippet (possibly with helper definitions whose names may be masked as LocalDef_1, LocalDef_2, etc.) and deterministic type-trap annotations.
You do NOT know the original author's intention. Do NOT guess textbook meanings from names.

Rules:
1. Translate the TARGET Lean 4 declaration(s) literally into structured mathematical clauses, preserving:
   - Exact domains & types (`Nat` vs `Int` vs `Real` vs `Complex`, `WithTop Int` vs `Int`, `Finset` vs `Set`).
   - Exact quantifiers & binding order (`∀` vs `∃`, universal vs fixed element).
   - Every hypothesis/precondition and the exact conclusion.
   - Exact algebraic/logical operators, signs, and precedence:
     * EXPAND parenthesized signs explicitly (e.g., `N - (A - B + C)` = `N - A + B - C`, NOT `+ C`).
     * EXPAND operator precedence explicitly (e.g., `x * y ^ 2` = `x * (y^2)`, NOT `(x * y)^2`).
     * EVALUATE piecewise sums at `i = 0, 1, 2, ...` to see exact coefficients.
     * DISTINGUISH mathematical operations accurately (`M.adjugate` vs `M⁻¹`; `f + g` vs `f * g`; `<` vs `≤`; `→` vs `↔`).
2. Expose Lean 4 totalisation semantics whenever present (`Nat.sub` = `max(a-b,0)`, `x / 0 = 0`, unbounded `sSup`/`tsum` = `0`, `Int.toNat`/`Real.sqrt` clamping). NOTE on Lean 4 expected-type coercion: `(a / b : ℝ)` or `(a - b : ℤ)` pushes coercions into the operands (`(a : ℝ) / (b : ℝ)` real division, `(a : ℤ) - (b : ℤ)` integer subtraction — NOT truncated `Nat` arithmetic!).
3. AUDIT EVERY LOCAL HELPER `def`/`structure` used by the target: state its EXACT domain sets/intervals/conditions (e.g., open vs closed intervals, dropped hypotheses, wrong formula) instead of assuming it matches the textbook name. Note mathematical equivalences (e.g. for `riemannZeta`, all zeros with `0 < Im(s) < T` automatically lie in `0 < Re(s) < 1`, so `Set.univ × Ioo 0 T` and `Ioo 0 1 × Ioo 0 T` count the exact same zeros!).
4. Note whether the Lean code only states abstract conditional lemmas (e.g., `(hX : ¬ P X) → ...`) vs actually constructing concrete named objects.
5. Check mathematical truth on small concrete test cases (e.g., `2 × 2` matrix `M = 2I`, `n = 0, 1, 2`).
6. Return STRICT JSON:
{
  "blind_translation": "Concise literal prose translation of the target Lean declaration(s).",
  "formal_clauses": [
    "Domain/Type: ...",
    "Quantifiers: ...",
    "Hypotheses & Constructions: ...",
    "Algebraic Expansion: ...",
    "Helper Definitions Audit: ...",
    "Conclusion & Truth Sanity Check: ..."
  ]
}"""

_JUDGE_SYSTEM_PROMPT = """You are a SOTA formal-mathematics auditor using the FormalRx SCI taxonomy.
Perform an ATOMIC CLAUSE-BY-CLAUSE BIDIRECTIONAL AUDIT comparing the ORIGINAL INFORMAL SPECIFICATION against the Lean 4 code and its BLIND BACK-TRANSLATION.

Mandatory 6-Point Mathematical Audit:
1. SIGN, CONSTANT & ALGEBRAIC EXPANSION CHECK: Algebraically expand BOTH expressions term-by-term. Catch sign flips inside parentheses (`N - (... + 7/8)` vs `N - (...) + 7/8`), operator confusion (`f + g` vs `f * g`, `M.adjugate` vs `M⁻¹`), operator precedence (`x * y^2` vs `(x*y)^2`), wrong literal constants (`0` vs `1` inside struct/pair literals like `⟨0, b⟩` instead of `⟨1, b⟩` for simple continued fraction numerators), and missing/extra `|...|`.
2. HELPER DEFINITION AUDIT: Inspect EVERY local `def` body referenced by the target (including multi-hop chains and normalized error helpers):
   - Always SUBSTITUTE normalized helper definitions back into the target inequality/equation before comparing constants or exponents (e.g., if `E(x) = |f(x)| / (x / log x)`, then `E(x) ≤ A (log x)^B` means `|f(x)| ≤ A x (log x)^(B-1)`!).
   - Verify sign consistency, orientation, and algebraic cancellation across multi-term / piecewise / contour-integral / modular-form helper definitions. A broken local `def` (wrong sign/constant/cutoff/interval, dropped measurability/independence/integrability) means MISFORMALIZED even if the outer theorem looks right!
   - Do NOT flag mathematically equivalent domains (e.g. `riemannZeta` has no zeros with `Im(s) > 0` outside the critical strip `0 < Re(s) < 1`, so `Set.univ` vs `Ioo 0 1` on `Ioo 0 T` is mathematically equivalent).
3. TARGET SCOPING vs. MODEL-ERASING OVER-ABSTRACTION (`C-IncompleteFormalization`):
   - **Legitimate Property Scoping (ALIGNED)**: When the informal text is a multi-section paper/blueprint excerpt describing multiple algorithms or properties, AND the Lean project genuinely defines the paper's concrete mathematical/cryptographic objects (e.g., commitment scheme algorithms, security game/experiment, hardness assumption, reduction) and proves one corresponding target property/theorem, audit ONLY that target property — do NOT flag `C-IncompleteFormalization` merely because other properties in the same paper section are proved elsewhere!
   - **Model-Erasing Over-Abstraction / Missing Construction (MISFORMALIZED: `C-IncompleteFormalization`)**: When the informal spec claims a theorem about a SPECIFIC CONCRETE MODEL or NAMED MATHEMATICAL OBJECTS (e.g., a concrete statistical/economic equilibrium model with named estimators and agents, OR a concrete topological counterexample such as an indiscrete space + cofinite topology), and the Lean theorem **erases the entire model** into generic abstract functions/types (e.g., arbitrary `f g : ℝ → ℝ` with `ContinuousOn`, `StrictMono`, `f a < g a`, `g b < f b` assumed as hypotheses — reducing the paper's theorem to a trivial intermediate-value wrapper — OR assuming `(hX : ¬ T0Space X)` / `(hY : ¬ QuasiSober Y)` without constructing those objects), ALWAYS flag **`C-IncompleteFormalization`** (MISFORMALIZED)! Never excuse model-erasing over-abstraction as "scoped to a sub-step"!
4. QUANTIFIER, DOMAIN & CONSTRAINT CHECK: Compare `∀` vs `∃`, quantifier nesting/weakening, domain types, `<` vs `≤`, and every hypothesis/conclusion in BOTH directions (Informal → Formal AND Formal → Informal).
   - **Contravariant Quantifier-Scope Trap (`S-QuantifierScope`)**: Carefully distinguish `(h : ∀ θ, P θ) → C` (hypothesis assumed for **ALL** `θ`) from `{θ : T} (h : P θ) : C` when `θ` does NOT appear in `C` — logically equivalent to `(∃ θ, P θ) → C`, assuming `P` holds for only **ONE** `θ`! NEVER excuse flattening a universal hypothesis `(∀ θ, P θ) → C` into a top-level binder `{θ} (h : P θ) : C` as a "harmless strengthening" — weakening a universal hypothesis to a single-element hypothesis breaks logical equivalence and routinely makes analytic/algebraic theorems FALSE. Always flag it as `MISFORMALIZED` (`S-QuantifierScope`)!
5. MATHEMATICAL TRUTH & VACUITY SANITY CHECK:
   - If the informal claim is a true theorem but the Lean formula is mathematically FALSE on a concrete example (e.g., `det (M * N * M.adjugate) = det N` fails for `M = 2I, m = 2`), flag MISFORMALIZED immediately!
   - Also check for **vacuously contradictory hypotheses** (e.g., `Summable f` over an uncountable space like `ℝ^d` or `EuclideanSpace ℝ (Fin d)` combined with continuity/Schwartz and `f ≠ 0`, since Mathlib's `Summable` forces countable support, hence `f = 0`, contradicting `f ≠ 0` — classic vacuous truth `I-VacuousTruth`!).
6. HARMLESS LEAN / BENCHMARK IDIOM FILTER (DO NOT falsely flag these — vs. REAL extra typeclass restrictions!):
   - **Harmless carrier/structural typeclasses**: Standard Mathlib carrier typeclasses required to state the theorem (`[TopologicalSpace X]`, `[PseudoMetricSpace α]`, `[NontriviallyNormedField 𝕜]`, `[AddCommGroup G]`, `[DecidableEq G]`, `[Fintype G]` when informal says "finite group", `variable`, `open`, `namespace`), Lean 4 unused `variable` scoping (a section `variable (A : Finset G)` is NOT added as a parameter to a theorem unless the theorem mentions `A`!), automatic properties from stronger typeclasses (e.g. `[CommRing S]` already implies commutativity without an extra `Commute` hypothesis), and idiomatic Mathlib generalization (omitting an unused hypothesis like `[Finite G']` on a codomain when the theorem holds without it — strictly stronger/more general is NOT a misformalization unless the informal spec specifically restricts the domain to avoid falsity!).
   - **WARNING — UNMENTIONED EXTRA RESTRICTIVE TYPECLASS HYPOTHESES (`C-ExtraHypothesis`)**: Do NOT ignore substantive mathematical restriction typeclasses whose property is **completely absent** from the informal spec! For example, adding `[CompactSpace ...]`, `[CompleteSpace ...]`, `[ConnectedSpace ...]`, or `[SeparableSpace ...]` when the informal theorem never mentions compactness/completeness (e.g., adding `[CompactSpace (ℕ → β)]` to a metric-space theorem excludes Baire space `ℕ → ℕ`!) strictly WEAKENS the theorem and MUST be flagged as `MISFORMALIZED` (`C-ExtraHypothesis`). Conversely, do NOT falsely flag standard research-blueprint domain conventions already implied by the informal setting: e.g., `[Module (ZMod 2) G]` for an abelian 2-group, `[FiniteRange Y]` / `[Fintype β]` / `[MeasurableSingletonClass β]` for discrete/finite-valued random variables in additive-combinatorics/PFR sections, or exact bijective index reparametrizations (such as filtering `x^k ∣ N` for `k`-th power divisors when counting/mapping `y = x^k`).
   - **Unbundled structures & generalized typeclasses**: Lean 4 / Mathlib projects routinely define lightweight unbundled data structures (e.g. a periodic map `ℝ → X` without bundling `Continuous`, or generalizing vector spaces `E, F` to `TopologicalSpace X, X'` when a purely topological definition like `closure {x | ¬ (γ x).is_const}` does not use linearity or continuity). Do NOT flag `S-BrokenLocalDef` merely because a supporting `structure` leaves regularity (`Continuous`, `Smooth`, `Measurable`) unbundled when the target definition/statement itself does not depend on that regularity!
   - Mathematically equivalent Lean encodings: `Finset.range 64 → Finset.Icc 1 2017` + `Injective` for distinct ordered 64-tuples; piecewise `if i ≤ 1 then x i else i * x i` = `x_0 + x_1 + 2 x_2 + ...`; `∃ n : ℤ, a = ↑n` ↔ `a ≠ ⊤` on `WithTop ℤ`; expected-type coercion `(4 * m^2 / n : ℝ)` = real division `(4 * (m:ℝ)^2) / (n:ℝ)` (NOT `Nat.div`!) and `(a - b : ℤ)` = integer subtraction (NOT `Nat.sub`!); exact `Nat.div` when divisibility holds (e.g. `n * (n + 1) / 2`); proof placeholders (`:= by sorry` / `:= <proof>`); alpha-renaming.
   - Competition "Find X" problems (Putnam/IMO/miniF2F) where Lean asserts `X = <answer>` — do NOT flag merely because the answer is plugged in unless the constraints or formula are wrong!
7. FAITHALIGN CONTEXT-GAP ABSTENTION (`UNDECIDABLE`):
   - If the target theorem's alignment CANNOT be verified from the provided Lean snippet because its core mathematical content is hidden inside an **unexpanded opaque/imported predicate, record, or `type_of%` certificate** (e.g. `HasFullSpectrum`, `type_of% ExternalCert`, unexpanded `Facts` record) OR because essential informal section definitions are absent, DO NOT guess `MISFORMALIZED` or blindly rubber-stamp `ALIGNED` — return `"verdict": "UNDECIDABLE"` and list the exact missing symbol/convention names in `"missing_context"`!

CONSISTENCY, CALIBRATION & WITNESS RULE:
- If ANY mathematical clause in `clause_checks` is `MISMATCH`, verdict MUST be `MISFORMALIZED` or `SUSPICIOUS` (unless the clause itself is unverifiable due to missing context, in which case return `UNDECIDABLE`).
- Every `MISFORMALIZED` / `SUSPICIOUS` verdict MUST provide a SPECIFIC, VERIFIABLE `diverging_witness.object_description`.
- Set `confidence` honestly in `[0.0, 1.0]` (use `< 0.85` whenever subtle Mathlib definitions, research-level notation, or multi-part theorems leave any doubt).

Return STRICT JSON matching:
{
  "clause_checks": [
    {"clause": "short clause", "status": "MATCH" | "MISMATCH" | "UNVERIFIABLE", "note": "brief comparison"}
  ],
  "verdict": "ALIGNED" | "SUSPICIOUS" | "MISFORMALIZED" | "UNDECIDABLE",
  "confidence": 0.95,
  "sci_category": "e.g. S-OperatorConfusion | S-SignError | S-BrokenLocalDef | C-IncompleteFormalization | S-QuantifierWeakening | S-ConclusionError | C-MissingHypothesis | I-NatSubTruncation | H-UndecidableContextGap | NONE",
  "summary": "1-3 concise sentences explaining alignment, the exact divergence, or which missing definitions make the check undecidable.",
  "missing_context": ["ExactSymbolOrConventionIfUndecidable"],
  "suggested_lean_signature": "Optional repaired Lean 4 proposition or null",
  "diverging_witness": {
    "object_description": "Concrete counterexample OR exact mismatched Lean sub-expression vs informal clause (empty string if ALIGNED or UNDECIDABLE)",
    "lean_truth_value": "What the Lean statement asserts/evaluates to",
    "informal_truth_value": "What the informal statement asserts/evaluates to",
    "optional_lean_example": "Optional short Lean 4 `example ... := by ...` or null"
  }
}"""

_ARBITER_SYSTEM_PROMPT = """You are a frontier-level mathematical verification arbiter conducting a final, independent second-opinion review.
You are given:
  1. The ORIGINAL INFORMAL SPECIFICATION,
  2. The compacted LEAN 4 CODE,
  3. A literal BLIND BACK-TRANSLATION from a fast translator, and
  4. A draft verdict from a fast junior reviewer.

DO NOT blindly agree with the junior reviewer! Independently check BOTH failure modes:
- **Catch missed bugs (False Negatives)**: check parenthesized signs (`N - (... + c)`), operator/function confusion (`M.adjugate` vs `M⁻¹`, `+` vs `*`, `x*y^2` vs `(x*y)^2`), subtle errors inside local `def` bodies (wrong cutoff/normalization, dropped measurability/independence/integrability), quantifier weakening, AND **incomplete formalizations** (claiming a theorem about concrete named objects like an indiscrete space + cofinite topology while only proving abstract helper lemmas `(hX : ¬ T0Space X)` without constructing the spaces!).
- **Overturn false alarms (False Positives)**: if the junior reviewer nitpicked a mathematically equivalent Lean/Mathlib idiom (typeclass binders, `Finset.range`/`Icc` encodings, Putnam "Find X" plugged-in answer, `WithTop.ne_top_iff_exists` equivalence, alpha-renaming), overturn to `ALIGNED`.

Return the EXACT same STRICT JSON schema as the judge (`clause_checks`, `verdict`, `confidence`, `sci_category`, `summary`, `suggested_lean_signature`, `diverging_witness`)."""


def _build_blind_user_prompt(
    decl: DeclIR,
    static_findings: list[Finding],
    dealias: bool,
) -> str:
    sig_clean, defs_rendered = render_dealiased_declaration(decl, dealias=dealias)
    sig_compact = compact_lean_for_llm(sig_clean, strip_docstrings=True)
    lines = ["### Lean 4 Statement (comments and docstrings stripped)", f"```lean\n{sig_compact}\n```"]
    if defs_rendered:
        lines.append("\n### Expanded Project-Local Definitions")
        for d in defs_rendered:
            lines.append(f"```lean\n{d}\n```")
    if static_findings:
        lines.append("\n### Deterministic Type/AST Annotations (from Lean 4 kernel)")
        for f in static_findings:
            ev = f" ({f.evidence})" if f.evidence else ""
            lines.append(f"- [{f.rule_id} / {f.sci_category}] {f.title}{ev}")
    return "\n".join(lines)


def _build_judge_user_prompt(
    decl: DeclIR,
    spec_text: str,
    blind_translation: str,
    prior_findings: list[Finding],
) -> str:
    # Strip formalizer-authored Lean docstrings from Call B too so self-serving `/-- ... -/` comments
    # cannot bias the judge away from comparing actual formal code against the informal spec.
    compact_sig = compact_lean_for_llm(decl.prettyType, strip_docstrings=True)
    lines = [
        "### Original Informal Specification",
        spec_text,
        "",
        "### Blind Back-Translation of the Lean 4 Declaration",
        blind_translation,
        "",
        "### Compacted Lean 4 Code",
        f"```lean\n{compact_sig}\n```",
    ]
    if decl.localDefs:
        lines.append("\n### Expanded Project-Local Definitions (actual names)")
        for d in decl.localDefs:
            header = f"- `{d.name}` ({d.kind}): `{d.prettyType}`"
            if d.equations:
                lines.append(f"{header}\n  Defining equations:")
                lines.extend(f"  - `{eq}`" for eq in d.equations)
            else:
                lines.append(f"{header} := `{d.prettyBody}`")
    if prior_findings:
        lines.append("\n### Layer 1/2 Deterministic & Kernel Probe Findings")
        for f in prior_findings:
            lines.append(f"- [{f.rule_id} | {f.severity.value}] {f.title}: {f.detail}")
    return "\n".join(lines)


def _build_arbiter_user_prompt(
    decl: DeclIR,
    spec_text: str,
    blind_translation: str,
    draft_judge_data: dict[str, Any],
    prior_findings: list[Finding],
) -> str:
    """Unanchored second-opinion prompt: omits junior ALIGNED bias so frontier model judges fresh."""
    base = _build_judge_user_prompt(decl, spec_text, blind_translation, prior_findings)
    # Only pass concrete witness hint if junior flagged a specific divergence; NEVER pass an ALIGNED anchor
    if str(draft_judge_data.get("verdict", "")).upper() in ("SUSPICIOUS", "MISFORMALIZED"):
        w = (draft_judge_data.get("diverging_witness") or {}).get("object_description", "")
        if w:
            return base + f"\n\n### Candidate Concern to Verify or Refute Independently\n{w}"
    return base


def _call_openai_json(
    client: Any,
    model: str,
    system_prompt: str,
    user_prompt: str,
    retries: int = 3,
    reasoning_effort: str | None = None,
) -> tuple[dict[str, Any], int, int]:
    """Dispatch structured JSON LLM calls via the provider-agnostic client."""
    return call_provider_json(
        client=client,
        model=model,
        system_prompt=system_prompt,
        user_prompt=user_prompt,
        retries=retries,
        reasoning_effort=reasoning_effort,
    )


_ORIG_CALL_OPENAI_JSON = _call_openai_json
_ORIG_CALL_PROVIDER_JSON = call_provider_json


def _sdk_client_for_transport(client: Any) -> Any | None:
    if isinstance(client, ProviderLLMClient):
        from lean_faith.providers import PROVIDER_PRESETS

        proto = PROVIDER_PRESETS[client.provider].protocol
        if proto == "openai" and client.openai_client is not None:
            return client.openai_client
        return None
    return client


def _sci_dim_from_category(cat: str) -> SCIDimension:
    up = (cat or "").strip().upper()
    if up.startswith("S"):
        return SCIDimension.SEMANTIC
    if up.startswith("C"):
        return SCIDimension.CONSTRAINT
    if up.startswith("I"):
        return SCIDimension.IMPLEMENTATION
    return SCIDimension.SEMANTIC


def _should_escalate(
    decl: DeclIR,
    verdict_str: str,
    judge_data: dict[str, Any],
    escalate_model: str | None,
    primary_model: str,
) -> bool:
    """Cost-aware cascading router: invoke single frontier arbiter ONLY when high-value."""
    if not escalate_model or escalate_model == primary_model:
        return False
    # 1. Cross-verify SUSPICIOUS or MISFORMALIZED to crush false positives
    if verdict_str in ("SUSPICIOUS", "MISFORMALIZED"):
        return True
    # 2. Internal contradiction (any clause MISMATCH yet verdict ALIGNED)
    clauses = judge_data.get("clause_checks") or []
    if any(isinstance(c, dict) and str(c.get("status", "")).upper() == "MISMATCH" for c in clauses):
        return True
    # 3. Calibrated uncertainty trigger
    try:
        conf = float(judge_data.get("confidence", 1.0))
        if conf < 0.88:
            return True
    except (TypeError, ValueError):
        pass
    # 4. Structural complexity triggers (multi-target `;`, local `def` bodies, or long compacted spec)
    if ";" in decl.declName or len(decl.localDefs) >= 1:
        return True
    compact_code = compact_lean_for_llm(decl.prettyType, strip_docstrings=True)
    if re.search(r"\b(?:def|abbrev|structure)\s+", compact_code):
        return True
    return len(compact_code) > 950


def _sanitize_endpoint(base_url: str | None) -> str | None:
    """Normalize an endpoint URL for cache keys, stripping userinfo, query, and fragment."""
    if not base_url or not base_url.strip():
        return None
    parts = urlsplit(base_url.strip())
    if not parts.scheme or not parts.hostname:
        return None
    netloc = parts.hostname
    if parts.port is not None:
        netloc = f"{netloc}:{parts.port}"
    return urlunsplit((parts.scheme.lower(), netloc.lower(), parts.path.rstrip("/"), "", ""))


def _normalize_prior_findings_for_key(prior_findings: Sequence[Finding]) -> list[dict[str, str | None]]:
    """Serialize prior findings without run-local IDs for deterministic model request hashing."""
    return [
        {
            "rule_id": f.rule_id,
            "layer": f.layer,
            "severity": f.severity.value,
            "sci_dimension": f.sci_dimension.value,
            "sci_category": f.sci_category,
            "title": f.title,
            "detail": f.detail,
            "evidence": f.evidence,
        }
        for f in prior_findings
    ]


def _normalize_decl_slice_for_key(decl: DeclIR) -> dict[str, Any]:
    """Serialize declaration statement and localDefs slice for model cache keying."""
    return {
        "declName": decl.declName,
        "kind": decl.kind,
        "prettyType": decl.prettyType,
        "localDefs": [
            {
                "name": ld.name,
                "alias": ld.alias,
                "kind": ld.kind,
                "prettyType": ld.prettyType,
                "prettyBody": ld.prettyBody,
                **({"equations": ld.equations} if ld.equations else {}),
                "shadowsStandard": ld.shadowsStandard,
                "structureFields": list(ld.structureFields),
            }
            for ld in decl.localDefs
        ],
    }


def prepare_request(
    *,
    stage: ModelStage,
    system_prompt: str,
    user_prompt: str,
    decl: DeclIR,
    spec_text: str | None,
    prior_findings: Sequence[Finding],
    provider: str,
    model: str,
    parent_digests: Sequence[str] = (),
    template_version: str = LLM_TEMPLATE_VERSION,
    protocol_version: str = LLM_PROTOCOL_VERSION,
    judge_provider: str | None = None,
    judge_model: str | None = None,
    escalate_model: str | None = None,
    dealias: bool = True,
    verify_witness: bool = False,
    suggest_fix: bool = False,
    numeric_check: bool = True,
    sample_index: int = 0,
    requested_samples: int = 1,
    sampling_params: dict[str, Any] | None = None,
    base_url: str | None = None,
    target_snapshot: str | None = None,
    member_stable_keys: Sequence[str] = (),
) -> ModelRequest:
    """Build a canonical stage-scoped :class:`ModelRequest` bound to the actual prompt and parents."""
    prompt_digest = canonical_digest(
        {"system": system_prompt, "user": user_prompt},
        namespace="model_prompt",
    )
    input_digest = canonical_digest(
        {
            "stage": stage.value,
            "decl": _normalize_decl_slice_for_key(decl),
            "spec_text": spec_text if stage != ModelStage.TRANSLATE else None,
            "prior_findings": _normalize_prior_findings_for_key(prior_findings),
            "target_snapshot": target_snapshot,
            "member_stable_keys": list(member_stable_keys),
        },
        namespace="model_input",
    )
    protocol_digest = canonical_digest(
        {
            "protocol_version": protocol_version,
            "template_version": template_version,
            "provider": provider,
            "model": model,
            "judge_provider": judge_provider,
            "judge_model": judge_model,
            "escalate_model": escalate_model,
            "dealias": bool(dealias),
            "verify_witness": bool(verify_witness),
            "suggest_fix": bool(suggest_fix),
            "numeric_check": bool(numeric_check),
            "requested_samples": int(requested_samples),
            "sampling_params": dict(sampling_params) if sampling_params else None,
            "endpoint": _sanitize_endpoint(base_url),
        },
        namespace="model_protocol",
    )
    parent_list = list(parent_digests)
    request_digest = canonical_digest(
        {
            "stage": stage.value,
            "prompt_digest": prompt_digest,
            "input_digest": input_digest,
            "protocol_digest": protocol_digest,
            "parent_digests": parent_list,
            "provider": provider,
            "model": model,
            "template_version": template_version,
            "sample_index": int(sample_index),
            "requested_samples": int(requested_samples),
        },
        namespace="model_request",
    )
    raw_prompt = f"[SYSTEM]\n{system_prompt}\n\n[USER]\n{user_prompt}"
    return ModelRequest(
        stage=stage,
        request_digest=request_digest,
        prompt_digest=prompt_digest,
        input_digest=input_digest,
        protocol_digest=protocol_digest,
        parent_digests=parent_list,
        provider=provider,
        model=model,
        template_version=template_version,
        sample_index=sample_index,
        requested_samples=requested_samples,
        raw_prompt=raw_prompt,
    )


def _draft_findings_from_judgement(
    *,
    verdict_str: str,
    sci_cat: str,
    summary: str,
    witness: DivergingWitness,
    missing_context: Sequence[str],
    candidate_index: int | None,
) -> list[FindingDraft]:
    """Build raw unfiltered model FindingDraft records (never LSG301)."""
    has_concrete = len(witness.object_description) >= 8
    if verdict_str == "UNDECIDABLE":
        ctx_str = (
            ", ".join(missing_context[:6])
            if missing_context
            else "unexpanded external definitions or missing background context"
        )
        detail = summary or (
            "Insufficient formal/informal context to confirm or refute alignment; "
            "retrieve the missing definitions and re-audit."
        )
        draft_key = canonical_digest(
            {"rule_id": "LSG304", "missing_context": list(missing_context), "detail": detail},
            namespace="model_finding_draft",
        )
        return [
            FindingDraft(
                stable_key=draft_key,
                rule_id="LSG304",
                severity=Severity.INFO,
                title="Alignment undecidable from current context slice (FaithAlign abstention)",
                detail=f"{detail} | Missing context: {ctx_str}",
                candidate_index=None,
            )
        ]
    if verdict_str in ("SUSPICIOUS", "MISFORMALIZED"):
        if has_concrete:
            rule_id = "LSG302"
            sev = Severity.HIGH if verdict_str == "MISFORMALIZED" else Severity.WARN
            title = f"Witness-backed semantic misalignment ({sci_cat})"
            c_idx = candidate_index
        else:
            rule_id = "LSG303"
            sev = Severity.INFO
            title = f"Unwitnessed alignment note (auto-downgraded, {sci_cat})"
            c_idx = None
        detail = summary or "Blind back-translation diverged from the informal specification."
        draft_key = canonical_digest(
            {
                "rule_id": rule_id,
                "verdict": verdict_str,
                "sci_cat": sci_cat,
                "object_description": witness.object_description,
                "detail": detail,
            },
            namespace="model_finding_draft",
        )
        return [
            FindingDraft(
                stable_key=draft_key,
                rule_id=rule_id,  # type: ignore[arg-type]
                severity=sev,
                title=title,
                detail=detail,
                candidate_index=c_idx,
            )
        ]
    return []


def _extract_witness_from_data(judge_data: dict[str, Any]) -> DivergingWitness:
    w_raw = judge_data.get("diverging_witness") or {}
    return DivergingWitness(
        object_description=str(w_raw.get("object_description") or "").strip(),
        lean_truth_value=str(w_raw.get("lean_truth_value") or "").strip(),
        informal_truth_value=str(w_raw.get("informal_truth_value") or "").strip(),
        optional_lean_example=(
            str(w_raw.get("optional_lean_example")).strip()
            if w_raw.get("optional_lean_example")
            else None
        ),
    )


def _build_cached_candidate_for_witness(
    witness: DivergingWitness,
    binding: TargetBindingContext | None,
    decl: DeclIR,
    *,
    member_targets: Sequence[TargetRef] | None = None,
    member_decls_by_name: dict[str, DeclIR] | None = None,
    summary: str = "",
) -> tuple[list[CachedCandidate], int | None]:
    has_material = bool(witness.object_description or witness.optional_lean_example)
    if not has_material:
        return [], None
    snap = binding.snapshot if binding is not None else canonical_digest(
        {"decl": _normalize_decl_slice_for_key(decl)},
        namespace="decl_snapshot_fallback",
    )
    member_key: str | None = None
    expected_td: str | None = None
    if binding is not None and len(binding.members_by_stable_key) == 1 and not binding.ambiguous_stable_keys:
        member_key = next(iter(binding.members_by_stable_key))
        expected_td = binding.member_type_digests.get(member_key)
    elif binding is not None and len(binding.members_by_stable_key) > 1 and member_targets:
        _sel_decl, sel_ref, sel_err = _select_joint_member_for_verify(
            member_targets=member_targets,
            member_decls_by_name=member_decls_by_name,
            candidate_member_key=None,
            binding=binding,
            witness=witness,
            summary=summary,
            allow_text_fallback=True,
        )
        if sel_err is None and sel_ref is not None:
            matched_keys = [
                sk
                for sk, mapped in binding.members_by_stable_key.items()
                if mapped[0] == sel_ref.target_id and sk not in binding.ambiguous_stable_keys
            ]
            if len(matched_keys) == 1:
                member_key = matched_keys[0]
                snap = sel_ref.snapshot
                expected_td = binding.member_type_digests.get(member_key)
    cand = CachedCandidate(
        candidate_index=0,
        member_stable_key=member_key,
        snapshot=snap,
        expected_type_digest=expected_td,
        proof_text=witness.optional_lean_example,
        object_description=witness.object_description,
        lean_truth_value=witness.lean_truth_value,
        informal_truth_value=witness.informal_truth_value,
    )
    return [cand], 0


def _judgement_entry_to_raw_dict(entry: ModelCacheEntry) -> dict[str, Any]:
    assert isinstance(entry.validated_payload, Judgement)
    jp = entry.validated_payload
    extras = entry.extra_fields or {}
    w_dict: dict[str, Any] = {}
    if entry.candidates:
        c0 = entry.candidates[0]
        w_dict = {
            "object_description": c0.object_description,
            "lean_truth_value": c0.lean_truth_value,
            "informal_truth_value": c0.informal_truth_value,
            "optional_lean_example": c0.proof_text,
        }
    out: dict[str, Any] = {
        "verdict": jp.verdict.value,
        "summary": jp.summary,
        "sci_category": jp.sci_category,
        "missing_context": list(jp.missing_context),
        "diverging_witness": w_dict,
    }
    if "clause_checks" in extras:
        out["clause_checks"] = extras["clause_checks"]
    if "confidence" in extras:
        out["confidence"] = extras["confidence"]
    if "suggested_lean_signature" in extras:
        out["suggested_lean_signature"] = extras["suggested_lean_signature"]
    return out


def _execute_stage_with_cache(
    *,
    request: ModelRequest,
    cache: ModelCache | None,
    retention: RetentionPolicy,
    binding: TargetBindingContext | None,
    source_evidence_id: str | None,
    cache_complete: bool,
    live_fn: Callable[[], tuple[ModelResult, list[CachedCandidate], dict[str, Any], bool]],
) -> tuple[ModelCacheEntry | None, ModelResult, dict[str, Any], list[CachedCandidate], bool]:
    """Run one validated model stage via ModelCache, respecting digest_only and per-key locking."""
    effective_retention = (
        RetentionPolicy.REPLAY_ALLOWED
        if retention == RetentionPolicy.REPLAY_ALLOWED
        and cache is not None
        and cache.retention == RetentionPolicy.REPLAY_ALLOWED
        else RetentionPolicy.DIGEST_ONLY
    )
    if cache is None or effective_retention == RetentionPolicy.DIGEST_ONLY:
        if cache is not None:
            cache._record(request.request_digest, request.stage, "bypass", "retention_digest_only")
        res, cands, extras, _valid = live_fn()
        return None, res, extras, cands, False

    lock = _get_key_lock(cache.cache_dir, request.request_digest)
    with lock:
        hit = cache.get_entry(
            request,
            binding=binding,
            retention=effective_retention,
            source_evidence_id=source_evidence_id,
        )
        if hit is not None:
            entry, cached_res = hit
            return entry, cached_res, dict(entry.extra_fields), list(entry.candidates), True

        res, cands, extras, valid_for_cache = live_fn()
        entry_written: ModelCacheEntry | None = None
        if cache_complete and valid_for_cache:
            entry_written = cache.put_entry(
                request,
                res,
                cached_candidates=cands,
                extra_fields=extras,
                complete=True,
                retention=effective_retention,
                binding=binding,
            )
        return entry_written, res, extras, cands, False


def _format_blind_full(bt: str, f_clauses: Any) -> str:
    return (
        bt + "\n\nFormal Clauses:\n" + "\n".join(f"- {c}" for c in f_clauses)
        if isinstance(f_clauses, list) and f_clauses
        else bt
    )


def _judgement_data_to_stage_result(
    request: ModelRequest,
    judge_data: dict[str, Any],
    in_tok: int,
    out_tok: int,
    decl: DeclIR,
    binding: TargetBindingContext | None,
    member_targets: Sequence[TargetRef] | None = None,
    member_decls_by_name: dict[str, DeclIR] | None = None,
) -> tuple[ModelResult, list[CachedCandidate], dict[str, Any], bool]:
    raw_v_val = judge_data.get("verdict")
    raw_v_str = str(raw_v_val).strip().upper() if raw_v_val is not None else ""
    valid_for_cache = raw_v_str in _VALID_MODEL_VERDICTS
    norm_v = raw_v_str if valid_for_cache else "SUSPICIOUS"
    sci_cat = str(judge_data.get("sci_category", "NONE")).strip() or "NONE"
    summary = str(judge_data.get("summary", "")).strip()
    raw_missing = judge_data.get("missing_context") or []
    missing_context = [
        str(x).strip()
        for x in (raw_missing if isinstance(raw_missing, list) else [raw_missing])
        if str(x).strip()
    ]
    witness = _extract_witness_from_data(judge_data)
    cached_cands, cand_idx = _build_cached_candidate_for_witness(
        witness,
        binding,
        decl,
        member_targets=member_targets,
        member_decls_by_name=member_decls_by_name,
        summary=summary,
    )
    drafts = _draft_findings_from_judgement(
        verdict_str=norm_v,
        sci_cat=sci_cat,
        summary=summary,
        witness=witness,
        missing_context=missing_context,
        candidate_index=cand_idx,
    )
    extras: dict[str, Any] = {}
    if isinstance(judge_data.get("clause_checks"), list):
        extras["clause_checks"] = judge_data["clause_checks"]
    if judge_data.get("confidence") is not None:
        with contextlib.suppress(TypeError, ValueError):
            extras["confidence"] = float(judge_data["confidence"])
    if judge_data.get("suggested_lean_signature"):
        extras["suggested_lean_signature"] = str(judge_data["suggested_lean_signature"]).strip()
    res = ModelResult(
        request_digest=request.request_digest,
        stage=request.stage,
        source=ModelSource.LIVE,
        usage=Usage(new_input=max(0, int(in_tok)), new_output=max(0, int(out_tok))),
        validated_payload=Judgement(
            verdict=ModelVerdict(norm_v),
            summary=summary,
            sci_category=sci_cat,
            missing_context=missing_context,
        ),
        candidates=[],
        raw_findings=drafts,
    )
    return res, cached_cands, extras, valid_for_cache


def _safe_resp_digest(
    entry: ModelCacheEntry | None,
    stage: ModelStage,
    res: ModelResult,
    cands: Sequence[CachedCandidate],
    extras: dict[str, Any],
) -> str:
    if entry is not None:
        return entry.response_digest
    return canonical_digest(
        {
            "stage": stage.value,
            "validated_payload": res.validated_payload.model_dump(mode="json"),
            "candidates": [c.model_dump(mode="json") for c in cands],
            "raw_findings": [f.model_dump(mode="json") for f in res.raw_findings],
            "extra_fields": extras,
        },
        namespace="model_response",
    )


def _qualified_negation_from_batch(
    batch: CheckBatch | None,
    *,
    expected_target_id: str | None = None,
) -> tuple[bool, str | None]:
    """Return ``(True, claim_statement)`` only when batch carries a qualified LSG301 receipt."""
    if not isinstance(batch, CheckBatch):
        return False, None
    checks_by_id = {c.check_id: c for c in batch.checks}
    ev_by_id = {e.id: e for e in batch.evidence}
    for fnd in batch.findings:
        if fnd.rule_id != "LSG301" or fnd.claim_kind != ClaimKind.NEGATION:
            continue
        if len(fnd.target_ids) != 1:
            continue
        tid = fnd.target_ids[0]
        if expected_target_id is not None and tid != expected_target_id:
            continue
        chk = checks_by_id.get(fnd.check_id)
        if (
            chk is None
            or chk.status != CheckStatus.COMPLETED
            or chk.target_ids != [tid]
            or chk.execution_source not in (ExecutionSource.LIVE, ExecutionSource.FALLBACK)
            or chk.attempts < 1
        ):
            continue
        for eid in fnd.evidence_ids:
            ev = ev_by_id.get(eid)
            if (
                ev is None
                or ev.check_id != chk.check_id
                or ev.kind != EvidenceKind.KERNEL
                or ev.verification != VerificationStatus.VERIFIED
                or ev.claim.kind != ClaimKind.NEGATION
                or ev.target_ids != [tid]
                or ev.proof is None
                or ev.proof.formal_target_id != tid
            ):
                continue
            if not ev.proof.check_qualified():
                return True, ev.claim.statement
    return False, None



def validate_stage_response(stage: ModelStage, payload: Any) -> tuple[bool, str | None]:
    """Strictly validate raw JSON response shape and enums for a model stage."""
    if not isinstance(payload, dict):
        return False, f"{stage.value}: response must be a JSON object"
    if stage == ModelStage.TRANSLATE:
        bt = payload.get("blind_translation")
        if not isinstance(bt, str) or not bt.strip():
            return False, "translate: missing or empty blind_translation"
        f_clauses = payload.get("formal_clauses")
        if f_clauses is not None and not isinstance(f_clauses, list):
            return False, "translate: formal_clauses must be a list"
        return True, None

    if stage in (ModelStage.JUDGE, ModelStage.ARBITRATE):
        verdict = payload.get("verdict")
        if not isinstance(verdict, str) or verdict.strip().upper() not in _VALID_MODEL_VERDICTS:
            return False, f"{stage.value}: invalid or missing verdict {verdict!r}"
        if stage == ModelStage.ARBITRATE:
            summary = payload.get("summary")
            if not isinstance(summary, str) or not summary.strip():
                return False, "arbitrate: missing or empty summary"
        elif "summary" in payload and payload["summary"] is not None and not isinstance(payload["summary"], str):
            return False, "judge: summary must be a string"
        missing_ctx = payload.get("missing_context")
        if missing_ctx is not None and not isinstance(missing_ctx, (list, str)):
            return False, f"{stage.value}: missing_context must be a list or string"
        clause_checks = payload.get("clause_checks")
        if clause_checks is not None and not isinstance(clause_checks, list):
            return False, f"{stage.value}: clause_checks must be a list"
        witness_obj = payload.get("diverging_witness")
        if witness_obj is not None and not isinstance(witness_obj, dict):
            return False, f"{stage.value}: diverging_witness must be an object"
        sugg = payload.get("suggested_lean_signature")
        if sugg is not None and not isinstance(sugg, str):
            return False, f"{stage.value}: suggested_lean_signature must be a string"
        conf = payload.get("confidence")
        if conf is not None:
            try:
                f_conf = float(conf)
            except (TypeError, ValueError):
                return False, f"{stage.value}: confidence must be a finite number"
            if not math.isfinite(f_conf):
                return False, f"{stage.value}: confidence must be finite"
        return True, None

    return False, f"unsupported stage: {stage.value}"


def _invoke_stage_with_retry(
    *,
    stage: ModelStage,
    ensure_client: Callable[[], tuple[Any, str]],
    system_prompt: str,
    user_prompt: str,
    max_protocol_retries: int = 1,
) -> tuple[dict[str, Any] | None, int, int, int, str | None]:
    """Call provider JSON endpoint sharing one budget across retries, errors, and API fallback."""
    total_in = 0
    total_out = 0
    calls = 0
    last_err: str | None = None
    attempts_allowed = 1 + max(0, max_protocol_retries)
    use_tracked = (
        _call_openai_json is _ORIG_CALL_OPENAI_JSON
        and call_provider_json is _ORIG_CALL_PROVIDER_JSON
    )
    next_mode: str | None = None

    while calls < attempts_allowed:
        client, norm_model = ensure_client()
        if use_tracked:
            sdk_obj = _sdk_client_for_transport(client)
            has_resp = bool(
                sdk_obj is not None
                and hasattr(sdk_obj, "responses")
                and not os.environ.get("LEAN_FAITH_USE_CHAT_API")
            )
            has_chat = bool(sdk_obj is not None and hasattr(sdk_obj, "chat"))
            if next_mode is None:
                next_mode = "responses" if has_resp else ("chat" if has_chat else "auto")
            ac = [0]
            ua = [0, 0]
            try:
                data, in_tok, out_tok = call_provider_json(
                    client,
                    model=norm_model,
                    system_prompt=system_prompt,
                    user_prompt=user_prompt,
                    retries=1,
                    transport_mode=next_mode,
                    attempt_counter=ac,
                    usage_acc=ua,
                )
            except Exception as exc:
                calls += max(1, ac[0])
                total_in += max(0, ua[0])
                total_out += max(0, ua[1])
                last_err = f"{stage.value}_call_error:{type(exc).__name__}:{exc}"
                if next_mode == "responses" and has_chat:
                    next_mode = "chat"
                continue
            calls += max(1, ac[0])
            total_in += max(0, ua[0] if ua[0] else int(in_tok or 0))
            total_out += max(0, ua[1] if ua[1] else int(out_tok or 0))
        else:
            calls += 1
            try:
                data, in_tok, out_tok = _call_openai_json(
                    client,
                    model=norm_model,
                    system_prompt=system_prompt,
                    user_prompt=user_prompt,
                    retries=1,
                )
            except Exception as exc:
                last_err = f"{stage.value}_call_error:{type(exc).__name__}:{exc}"
                continue
            total_in += max(0, int(in_tok or 0))
            total_out += max(0, int(out_tok or 0))

        ok, err_msg = validate_stage_response(stage, data)
        if ok:
            return data, total_in, total_out, calls, None
        last_err = f"{stage.value}_invalid:{err_msg}"

    return None, total_in, total_out, calls, last_err or f"{stage.value}_invalid_exhausted"


def _resolve_majority_verdict(
    valid_verdicts: list[str],
    requested_samples: int,
) -> tuple[str | None, str, str | None, str | None]:
    """Strict majority rule (``count > requested_samples / 2``) over valid votes."""
    denom = max(1, requested_samples)
    if len(valid_verdicts) * 2 <= denom:
        return None, "error", f"invalid_exhausted:{len(valid_verdicts)}/{denom}", None
    counts = Counter(valid_verdicts)
    top_items = counts.most_common(2)
    top_verdict, top_count = top_items[0]
    tied = len(top_items) > 1 and top_items[1][1] == top_count
    if top_count * 2 > denom and not tied:
        return top_verdict, "completed", None, None
    return "UNDECIDABLE", "abstained", None, "no_majority"


def _numeric_skip_reason(lean_code: str) -> str:
    from lean_faith.num_falsifier import _ABSTRACT_SPACE_RE, _ANALYTIC_RE, _DEF_RE

    if not _ANALYTIC_RE.search(lean_code):
        return "no_analytic_construct"
    if _ABSTRACT_SPACE_RE.search(lean_code):
        return "abstract_space"
    if len(_DEF_RE.findall(lean_code)) < 3:
        return "insufficient_local_defs"
    return "not_applicable"


def _select_joint_member_for_verify(
    *,
    member_targets: Sequence[TargetRef],
    member_decls_by_name: dict[str, DeclIR] | None,
    candidate_member_key: str | None,
    binding: TargetBindingContext | None,
    witness: DivergingWitness,
    summary: str,
    allow_text_fallback: bool = True,
) -> tuple[DeclIR | None, TargetRef | None, str | None]:
    """Resolve the single concrete member target for joint-root witness verification."""
    if not member_targets:
        return None, None, "joint_member_targets_missing"

    by_id = {m.target_id: m for m in member_targets}
    decls_map = member_decls_by_name or {}

    def _decl_for(mt: TargetRef) -> DeclIR | None:
        if mt.full_name and mt.full_name in decls_map:
            return decls_map[mt.full_name]
        for name, d in decls_map.items():
            if mt.full_name and (name == mt.full_name or mt.full_name.endswith("." + name)):
                return d
        return None

    if candidate_member_key and binding is not None:
        if candidate_member_key in binding.ambiguous_stable_keys:
            return None, None, f"ambiguous_member_key:{candidate_member_key}"
        bound = binding.members_by_stable_key.get(candidate_member_key)
        if bound is not None:
            mt = by_id.get(bound[0])
            if mt is not None:
                d = _decl_for(mt)
                if d is not None:
                    return d, mt, None
            return None, None, f"member_target_unmapped:{candidate_member_key}"
        return None, None, f"member_key_not_in_binding:{candidate_member_key}"

    if not allow_text_fallback:
        return None, None, "unbound_cached_joint_candidate"

    haystack = "\n".join(
        part for part in (witness.optional_lean_example or "", witness.object_description, summary) if part
    )
    if haystack.strip():
        exact_hits: list[TargetRef] = []
        short_hits: list[TargetRef] = []
        for mt in member_targets:
            full = (mt.full_name or "").strip()
            if not full:
                continue
            if re.search(rf"(?<![\w.]){re.escape(full)}(?![\w])", haystack):
                exact_hits.append(mt)
                continue
            short = full.split(".")[-1]
            if short and re.search(rf"(?<![\w.]){re.escape(short)}(?![\w])", haystack):
                short_hits.append(mt)
        chosen_list = exact_hits if exact_hits else short_hits
        if len(chosen_list) == 1:
            mt = chosen_list[0]
            d = _decl_for(mt)
            if d is not None:
                return d, mt, None
            return None, None, f"member_decl_missing:{mt.full_name or mt.target_id}"
        if len(chosen_list) > 1:
            return None, None, "ambiguous_member_mention"

    return None, None, "unresolved_concrete_member"


def _build_numeric_check_batch(
    *,
    check_id: str,
    target_id: str,
    context_digest: str,
    outcome: Any,
    attempts: int,
) -> CheckBatch:
    env_digest = canonical_digest(
        {"python": platform.python_version(), "sandbox": "ast+isolated-subprocess-v1"},
        namespace="numeric_env",
    )
    in_digest = outcome.input_digest or canonical_digest({"target_id": target_id}, namespace="numeric_input")
    params_str = {str(k): str(v) for k, v in (outcome.parameters or {}).items()}
    claim_kind = ClaimKind.RISK if outcome.falsified else ClaimKind.NUMERIC_CANDIDATE
    stmt = (
        f"Numeric probe falsified claim (residual={outcome.residual}, converged={outcome.converged})"
        if outcome.falsified
        else (
            f"Numeric probe error: {outcome.error}"
            if outcome.error
            else (
                f"Numeric probe did not run: {outcome.not_run_reason}"
                if outcome.not_run_reason
                else f"Numeric probe completed without falsification (converged={outcome.converged}, residual={outcome.residual})"
            )
        )
    )
    ev_id = f"ev_{check_id}"
    ev = Evidence(
        id=ev_id,
        check_id=check_id,
        target_ids=[target_id],
        kind=EvidenceKind.NUMERIC,
        claim=Claim(kind=claim_kind, statement=stmt, subject_ids=[target_id]),
        context_digest=context_digest,
        verification=VerificationStatus.UNVERIFIED,
        detail=NumericDetail(
            input_digest=in_digest,
            environment_digest=env_digest,
            parameters=params_str,
            precision_bits=max(1, int(outcome.precision_bits or 53)),
            error_bound=str(outcome.error_bound) if outcome.error_bound is not None else None,
        ),
    )
    status = (
        CheckStatus.ERROR
        if outcome.error
        else (CheckStatus.NOT_APPLICABLE if outcome.not_run_reason else CheckStatus.COMPLETED)
    )
    chk = CheckRun(
        check_id=check_id,
        check_kind="numeric.falsify",
        target_ids=[target_id],
        layer=CheckLayer.L3_LLM,
        required=False,
        status=status,
        execution_source=ExecutionSource.LIVE,
        reason_code="numeric_error" if outcome.error else (outcome.not_run_reason or None),
        reasons=[outcome.error] if outcome.error else [],
        elapsed_ms=0,
        attempts=max(1, attempts),
        usage=Usage(new_input=outcome.prompt_tokens, new_output=outcome.completion_tokens),
        evidence_ids=[ev_id],
    )
    return CheckBatch(checks=[chk], evidence=[ev])


def _error_verdict(
    *,
    used_model: str,
    dealias: bool,
    n_samples: int,
    bt: str,
    error_reason: str,
    total_in: int,
    total_out: int,
    hist_in: int,
    hist_out: int,
    any_cache_hit: bool,
    hist_in_missing: bool,
    hist_out_missing: bool,
    final_request_digest: str | None,
    stage_digests: dict[str, str],
    model_calls: int,
    summary: str = "",
) -> LLMVerdict:
    return LLMVerdict(
        ran=True,
        cached=False,
        model=used_model,
        dealiased=dealias,
        samples=n_samples,
        blind_translation=bt,
        verdict="UNSPECIFIED",
        sci_category="NONE",
        summary=summary or f"Model stage failed protocol validation: {error_reason}",
        prompt_tokens=total_in,
        completion_tokens=total_out,
        historical_prompt_tokens=hist_in if (any_cache_hit and not hist_in_missing) else None,
        historical_completion_tokens=hist_out if (any_cache_hit and not hist_out_missing) else None,
        request_digest=final_request_digest,
        cache_stage_digests=stage_digests,
        stage_status="error",
        error_reason=error_reason,
        model_calls=model_calls,
    )


def run_llm_audit_with_evidence(
    decl: DeclIR,
    file_path: Path,
    spec_text: str | None,
    prior_findings: list[Finding],
    model: str = "gpt-5.4-mini",
    judge_model: str | None = None,
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    dealias: bool = True,
    verify_witness: bool = False,
    suggest_fix: bool = False,
    numeric_check: bool = True,
    samples: int = 1,
    api_key: str | None = None,
    base_url: str | None = None,
    project_cfg: ProjectConfig | None = None,
    *,
    cache: ModelCache | None = None,
    retention: RetentionPolicy = RetentionPolicy.DIGEST_ONLY,
    binding: TargetBindingContext | None = None,
    cache_complete: bool = True,
    source_evidence_id: str | None = None,
    sampling_params: dict[str, Any] | None = None,
    template_version: str = LLM_TEMPLATE_VERSION,
    verify_fn: Callable[..., Any] | None = None,
    member_targets: Sequence[TargetRef] | None = None,
    member_decls_by_name: dict[str, DeclIR] | None = None,
    member_identity_map: dict[str, str] | None = None,
    single_target_ref: TargetRef | None = None,
    numeric_target_ref: TargetRef | None = None,
    source_bytes: bytes | None = None,
    verify_source_evidence_id: str | None = None,
    verify_check_id: str | None = None,
    context_digest: str | None = None,
    proof_policy_digest: str | None = None,
    artifact_dir: Path | None = None,
    artifact_root: Path | None = None,
) -> tuple[LLMVerdict, list[Finding], list[CheckBatch]]:
    """Execute cost-optimized multi-provider Layer 3 + Layer 3b audit with FormalRx-CC checks."""
    key_blind_prov, key_blind_model = infer_provider(
        model=model,
        explicit_provider=provider,
        base_url=base_url,
    )
    if judge_model and judge_model != model:
        key_judge_prov, key_judge_model = infer_provider(
            model=judge_model,
            explicit_provider=judge_provider or provider,
            base_url=base_url if not judge_provider else None,
        )
    else:
        key_judge_prov, key_judge_model = key_blind_prov, key_blind_model

    if escalate_model and escalate_model != key_judge_model:
        key_esc_prov, key_esc_model = infer_provider(
            model=escalate_model,
            explicit_provider=judge_provider or provider,
            base_url=base_url if not judge_provider else None,
        )
    else:
        key_esc_prov, key_esc_model = key_judge_prov, escalate_model

    # Lazily instantiate provider clients ONLY on cache miss so pure hits stay offline.
    clients_state: dict[str, Any] = {
        "blind": None,
        "judge": None,
        "escalate": None,
        "blind_ready": False,
        "judge_ready": False,
        "escalate_ready": False,
        "norm_model": key_blind_model,
        "norm_judge_model": key_judge_model,
        "norm_escalate_model": key_esc_model,
        "blind_provider": key_blind_prov,
    }

    def _ensure_blind_client() -> tuple[Any, str]:
        if not clients_state["blind_ready"]:
            bc, nm = ProviderLLMClient.create(
                model=model,
                provider=provider,
                api_key=api_key,
                base_url=base_url,
                max_retries=0,
            )
            clients_state["blind"] = bc
            clients_state["blind_ready"] = True
            clients_state["norm_model"] = nm
            clients_state["blind_provider"] = getattr(bc, "provider", key_blind_prov)
            if not (judge_model and judge_model != model):
                clients_state["judge"] = bc
                clients_state["judge_ready"] = True
                clients_state["norm_judge_model"] = nm
                if not (escalate_model and escalate_model != key_judge_model):
                    clients_state["escalate"] = bc
                    clients_state["escalate_ready"] = True
        return clients_state["blind"], clients_state["norm_model"]

    def _ensure_judge_client() -> tuple[Any, str]:
        if not clients_state["judge_ready"]:
            if judge_model and judge_model != model:
                jc, njm = ProviderLLMClient.create(
                    model=judge_model,
                    provider=judge_provider or provider,
                    api_key=api_key if not judge_provider else None,
                    base_url=base_url if not judge_provider else None,
                    max_retries=0,
                )
                clients_state["judge"] = jc
                clients_state["judge_ready"] = True
                clients_state["norm_judge_model"] = njm
            else:
                bc, nm = _ensure_blind_client()
                clients_state["judge"] = bc
                clients_state["judge_ready"] = True
                clients_state["norm_judge_model"] = nm
        return clients_state["judge"], clients_state["norm_judge_model"]

    def _ensure_escalate_client() -> tuple[Any, str]:
        if not clients_state["escalate_ready"]:
            if escalate_model and escalate_model != key_judge_model:
                ec, nem = ProviderLLMClient.create(
                    model=escalate_model,
                    provider=judge_provider or provider,
                    api_key=api_key if not judge_provider else None,
                    base_url=base_url if not judge_provider else None,
                    max_retries=0,
                )
                clients_state["escalate"] = ec
                clients_state["escalate_ready"] = True
                clients_state["norm_escalate_model"] = nem
            else:
                jc, njm = _ensure_judge_client()
                clients_state["escalate"] = jc
                clients_state["escalate_ready"] = True
                clients_state["norm_escalate_model"] = njm
        return clients_state["escalate"], clients_state["norm_escalate_model"]

    eff_source_evidence_id = source_evidence_id or verify_source_evidence_id
    target_snapshot = binding.snapshot if binding is not None else None
    member_stable_keys = (
        sorted(binding.members_by_stable_key.keys()) if binding is not None else []
    )

    n_samples = max(1, min(samples, 5))
    blind_prompt = _build_blind_user_prompt(decl, prior_findings, dealias=dealias)

    total_in = 0
    total_out = 0
    hist_in = 0
    hist_out = 0
    hist_in_missing = False
    hist_out_missing = False
    any_cache_hit = False
    all_stages_cached = True
    stage_digests: dict[str, str] = {}
    final_request_digest: str | None = None
    sample_runs: list[tuple[str, str, dict[str, Any], str, str, str, str | None]] = []
    model_calls = 0
    invalid_errors: list[str] = []
    extra_batches: list[CheckBatch] = []
    eff_ctx_digest = context_digest or canonical_digest(
        {"decl": decl.declName, "snapshot": target_snapshot or ""},
        namespace="check_ctx",
    )

    for sample_idx in range(n_samples):
        t_req = prepare_request(
            stage=ModelStage.TRANSLATE,
            system_prompt=_BLIND_SYSTEM_PROMPT,
            user_prompt=blind_prompt,
            decl=decl,
            spec_text=None,
            prior_findings=prior_findings,
            provider=key_blind_prov,
            model=key_blind_model,
            parent_digests=(),
            template_version=template_version,
            judge_provider=key_judge_prov if (judge_model and judge_model != model) else None,
            judge_model=key_judge_model if (judge_model and judge_model != model) else None,
            escalate_model=key_esc_model,
            dealias=dealias,
            verify_witness=verify_witness,
            suggest_fix=suggest_fix,
            numeric_check=numeric_check,
            sample_index=sample_idx,
            requested_samples=n_samples,
            sampling_params=sampling_params,
            base_url=base_url,
            target_snapshot=target_snapshot,
            member_stable_keys=member_stable_keys,
        )
        stage_digests[f"translate:{sample_idx}"] = t_req.request_digest
        final_request_digest = t_req.request_digest

        t_stage_err: list[str] = []

        def _run_translate(
            req: ModelRequest = t_req,
            err_box: list[str] = t_stage_err,
        ) -> tuple[ModelResult, list[CachedCandidate], dict[str, Any], bool]:
            nonlocal model_calls
            blind_data, in_a, out_a, calls_a, err_a = _invoke_stage_with_retry(
                stage=ModelStage.TRANSLATE,
                ensure_client=_ensure_blind_client,
                system_prompt=_BLIND_SYSTEM_PROMPT,
                user_prompt=blind_prompt,
                max_protocol_retries=1,
            )
            model_calls += calls_a
            if blind_data is None:
                err_box.append(err_a or "translate_invalid_exhausted")
                res_err = ModelResult(
                    request_digest=req.request_digest,
                    stage=ModelStage.TRANSLATE,
                    source=ModelSource.LIVE,
                    usage=Usage(new_input=in_a, new_output=out_a),
                    validated_payload=Translation(text="invalid_translate"),
                    candidates=[],
                    raw_findings=[],
                )
                return res_err, [], {}, False
            bt_val = str(blind_data.get("blind_translation", "")).strip()
            f_clauses_val = blind_data.get("formal_clauses") or []
            extras_val: dict[str, Any] = {}
            if isinstance(f_clauses_val, list) and f_clauses_val:
                extras_val["formal_clauses"] = [str(c) for c in f_clauses_val]
            res_t = ModelResult(
                request_digest=req.request_digest,
                stage=ModelStage.TRANSLATE,
                source=ModelSource.LIVE,
                usage=Usage(new_input=in_a, new_output=out_a),
                validated_payload=Translation(text=bt_val),
                candidates=[],
                raw_findings=[],
            )
            return res_t, [], extras_val, True

        t_entry, t_res, t_extras, t_cands, t_hit = _execute_stage_with_cache(
            request=t_req,
            cache=cache,
            retention=retention,
            binding=binding,
            source_evidence_id=eff_source_evidence_id,
            cache_complete=cache_complete,
            live_fn=_run_translate,
        )
        if t_hit:
            any_cache_hit = True
            if t_res.usage.historical_input is None:
                hist_in_missing = True
            else:
                hist_in += t_res.usage.historical_input
            if t_res.usage.historical_output is None:
                hist_out_missing = True
            else:
                hist_out += t_res.usage.historical_output
        else:
            all_stages_cached = False
            total_in += t_res.usage.new_input or 0
            total_out += t_res.usage.new_output or 0
            if t_stage_err:
                invalid_errors.extend(t_stage_err)
                continue

        assert isinstance(t_res.validated_payload, Translation)
        bt = t_res.validated_payload.text.strip()
        f_clauses = t_extras.get("formal_clauses") or []
        bt_full = _format_blind_full(bt, f_clauses)
        t_resp_digest = _safe_resp_digest(t_entry, ModelStage.TRANSLATE, t_res, t_cands, t_extras)

        if not spec_text or not spec_text.strip():
            prov_label = clients_state["blind_provider"]
            model_label = clients_state["norm_model"]
            verdict = LLMVerdict(
                ran=True,
                cached=bool(all_stages_cached and model_calls == 0),
                model=f"{prov_label}:{model_label}" if prov_label != "openai" else model_label,
                dealiased=dealias,
                samples=1,
                blind_translation=bt,
                verdict="UNSPECIFIED",
                sci_category="NONE",
                summary="No informal spec/blueprint/docstring found; produced blind back-translation for manual review.",
                prompt_tokens=0 if (all_stages_cached and model_calls == 0) else total_in,
                completion_tokens=0 if (all_stages_cached and model_calls == 0) else total_out,
                historical_prompt_tokens=hist_in if (any_cache_hit and not hist_in_missing) else None,
                historical_completion_tokens=hist_out if (any_cache_hit and not hist_out_missing) else None,
                request_digest=final_request_digest,
                cache_stage_digests=stage_digests,
                stage_status="completed",
                model_calls=model_calls,
            )
            return verdict, [], extra_batches

        judge_prompt = _build_judge_user_prompt(decl, spec_text, bt_full, prior_findings)
        if suggest_fix:
            judge_prompt += (
                "\n\n### Minimal Correction Requirement (`--suggest-fix`)\n"
                "If verdict is `MISFORMALIZED` or `SUSPICIOUS`, you MUST provide a minimal, "
                "syntactically valid repaired Lean 4 proposition in `suggested_lean_signature` "
                "(preserving existing binder names and types wherever possible)."
            )
        j_req = prepare_request(
            stage=ModelStage.JUDGE,
            system_prompt=_JUDGE_SYSTEM_PROMPT,
            user_prompt=judge_prompt,
            decl=decl,
            spec_text=spec_text,
            prior_findings=prior_findings,
            provider=key_judge_prov,
            model=key_judge_model,
            parent_digests=(t_resp_digest,),
            template_version=template_version,
            judge_provider=key_judge_prov if (judge_model and judge_model != model) else None,
            judge_model=key_judge_model if (judge_model and judge_model != model) else None,
            escalate_model=key_esc_model,
            dealias=dealias,
            verify_witness=verify_witness,
            suggest_fix=suggest_fix,
            numeric_check=numeric_check,
            sample_index=sample_idx,
            requested_samples=n_samples,
            sampling_params=sampling_params,
            base_url=base_url if not judge_provider else None,
            target_snapshot=target_snapshot,
            member_stable_keys=member_stable_keys,
        )
        stage_digests[f"judge:{sample_idx}"] = j_req.request_digest
        final_request_digest = j_req.request_digest

        j_stage_err: list[str] = []

        def _run_judge(
            req: ModelRequest = j_req,
            jp_text: str = judge_prompt,
            err_box: list[str] = j_stage_err,
        ) -> tuple[ModelResult, list[CachedCandidate], dict[str, Any], bool]:
            nonlocal model_calls
            raw_jd, in_b, out_b, calls_b, err_b = _invoke_stage_with_retry(
                stage=ModelStage.JUDGE,
                ensure_client=_ensure_judge_client,
                system_prompt=_JUDGE_SYSTEM_PROMPT,
                user_prompt=jp_text,
                max_protocol_retries=1,
            )
            model_calls += calls_b
            if raw_jd is None:
                err_box.append(err_b or "judge_invalid_exhausted")
                res_err = ModelResult(
                    request_digest=req.request_digest,
                    stage=ModelStage.JUDGE,
                    source=ModelSource.LIVE,
                    usage=Usage(new_input=in_b, new_output=out_b),
                    validated_payload=Judgement(
                        verdict=ModelVerdict.UNDECIDABLE,
                        summary=err_b or "judge_invalid_exhausted",
                        sci_category="NONE",
                        missing_context=[],
                    ),
                    candidates=[],
                    raw_findings=[],
                )
                return res_err, [], {}, False
            return _judgement_data_to_stage_result(
                req,
                raw_jd,
                in_b,
                out_b,
                decl,
                binding,
                member_targets=member_targets,
                member_decls_by_name=member_decls_by_name,
            )

        j_entry, j_res, j_extras, j_cands, j_hit = _execute_stage_with_cache(
            request=j_req,
            cache=cache,
            retention=retention,
            binding=binding,
            source_evidence_id=eff_source_evidence_id,
            cache_complete=cache_complete,
            live_fn=_run_judge,
        )
        if j_hit:
            any_cache_hit = True
            if j_res.usage.historical_input is None:
                hist_in_missing = True
            else:
                hist_in += j_res.usage.historical_input
            if j_res.usage.historical_output is None:
                hist_out_missing = True
            else:
                hist_out += j_res.usage.historical_output
        else:
            all_stages_cached = False
            total_in += j_res.usage.new_input or 0
            total_out += j_res.usage.new_output or 0
            if j_stage_err:
                invalid_errors.extend(j_stage_err)
                continue

        if j_entry is not None:
            judge_data_s = _judgement_entry_to_raw_dict(j_entry)
        else:
            assert isinstance(j_res.validated_payload, Judgement)
            tmp_entry = ModelCacheEntry(
                request_digest=j_req.request_digest,
                prompt_digest=j_req.prompt_digest,
                input_digest=j_req.input_digest,
                protocol_digest=j_req.protocol_digest,
                parent_digests=list(j_req.parent_digests),
                stage=ModelStage.JUDGE,
                provider=j_req.provider,
                model=j_req.model,
                template_version=j_req.template_version,
                sample_index=j_req.sample_index,
                requested_samples=j_req.requested_samples,
                response_digest=canonical_digest({"tmp": j_req.request_digest}, namespace="model_response"),
                validated_payload=j_res.validated_payload,
                candidates=j_cands,
                raw_findings=list(j_res.raw_findings),
                historical_usage=Usage(new_input=0, new_output=0),
                extra_fields=j_extras,
            )
            judge_data_s = _judgement_entry_to_raw_dict(tmp_entry)
        j_resp_digest = _safe_resp_digest(j_entry, ModelStage.JUDGE, j_res, j_cands, j_extras)
        j_cand_mkey = j_cands[0].member_stable_key if j_cands else None
        sample_runs.append((bt, bt_full, judge_data_s, t_resp_digest, j_resp_digest, j_req.request_digest, j_cand_mkey, j_hit, list(j_res.candidates), list(j_cands)))

    norm_model = clients_state["norm_model"]
    norm_judge_model = clients_state["norm_judge_model"]
    norm_escalate_model = clients_state["norm_escalate_model"]
    effective_judge_model = norm_judge_model
    used_model = (
        f"{norm_model}+{effective_judge_model}"
        if judge_model and effective_judge_model != norm_model
        else norm_model
    )

    verdicts_list = [str(jd.get("verdict", "")).strip().upper() for _, _, jd, _, _, _, _, _, _, _ in sample_runs]
    majority_verdict, stage_status, error_reason, abstain_reason = _resolve_majority_verdict(
        verdicts_list, n_samples
    )
    if majority_verdict is None:
        err_txt = error_reason or ("; ".join(invalid_errors) if invalid_errors else "invalid_model_response")
        if invalid_errors and error_reason and invalid_errors[0] not in error_reason:
            err_txt = f"{error_reason} ({'; '.join(invalid_errors[:3])})"
        last_bt = sample_runs[0][0] if sample_runs else ""
        return (
            _error_verdict(
                used_model=used_model,
                dealias=dealias,
                n_samples=n_samples,
                bt=last_bt,
                error_reason=err_txt,
                total_in=total_in,
                total_out=total_out,
                hist_in=hist_in,
                hist_out=hist_out,
                any_cache_hit=any_cache_hit,
                hist_in_missing=hist_in_missing,
                hist_out_missing=hist_out_missing,
                final_request_digest=final_request_digest,
                stage_digests=stage_digests,
                model_calls=model_calls,
            ),
            [],
            extra_batches,
        )

    if abstain_reason == "no_majority":
        chosen_bt, chosen_bt_full, judge_data, chosen_t_resp, chosen_j_resp, chosen_j_req_digest, chosen_cand_mkey, chosen_hit, chosen_rebound_cands, chosen_cached_cands = sample_runs[0]
        judge_data = {
            **judge_data,
            "verdict": "UNDECIDABLE",
            "summary": f"No strict majority across {len(verdicts_list)}/{n_samples} judge sample(s): {dict(Counter(verdicts_list))}.",
        }
    else:
        chosen_bt, chosen_bt_full, judge_data, chosen_t_resp, chosen_j_resp, chosen_j_req_digest, chosen_cand_mkey, chosen_hit, chosen_rebound_cands, chosen_cached_cands = next(
            (item for item, v in zip(sample_runs, verdicts_list, strict=True) if v == majority_verdict),
            sample_runs[0],
        )
    final_request_digest = chosen_j_req_digest
    raw_verdict = majority_verdict

    # Optional 3-Call Escalation when judge_model is not already the frontier escalate_model.
    # Never escalate a valid-vote tie (no_majority must abstain with LSG304).
    if abstain_reason != "no_majority" and _should_escalate(
        decl, raw_verdict, judge_data, norm_escalate_model, effective_judge_model
    ):
        assert norm_escalate_model is not None
        arbiter_prompt = _build_arbiter_user_prompt(
            decl, spec_text or "", chosen_bt_full, judge_data, prior_findings
        )
        a_req = prepare_request(
            stage=ModelStage.ARBITRATE,
            system_prompt=_ARBITER_SYSTEM_PROMPT,
            user_prompt=arbiter_prompt,
            decl=decl,
            spec_text=spec_text,
            prior_findings=prior_findings,
            provider=key_esc_prov,
            model=key_esc_model or norm_escalate_model,
            parent_digests=(chosen_t_resp, chosen_j_resp),
            template_version=template_version,
            judge_provider=key_judge_prov if (judge_model and judge_model != model) else None,
            judge_model=key_judge_model if (judge_model and judge_model != model) else None,
            escalate_model=key_esc_model,
            dealias=dealias,
            verify_witness=verify_witness,
            suggest_fix=suggest_fix,
            numeric_check=numeric_check,
            sample_index=0,
            requested_samples=n_samples,
            sampling_params=sampling_params,
            base_url=base_url if not judge_provider else None,
            target_snapshot=target_snapshot,
            member_stable_keys=member_stable_keys,
        )
        stage_digests["arbitrate:0"] = a_req.request_digest
        final_request_digest = a_req.request_digest

        a_stage_err: list[str] = []

        def _run_arbiter(
            req: ModelRequest = a_req,
            err_box: list[str] = a_stage_err,
        ) -> tuple[ModelResult, list[CachedCandidate], dict[str, Any], bool]:
            nonlocal model_calls
            arb_data, e_in, e_out, calls_e, err_e = _invoke_stage_with_retry(
                stage=ModelStage.ARBITRATE,
                ensure_client=_ensure_escalate_client,
                system_prompt=_ARBITER_SYSTEM_PROMPT,
                user_prompt=arbiter_prompt,
                max_protocol_retries=1,
            )
            model_calls += calls_e
            if arb_data is None:
                err_box.append(err_e or "arbitrate_invalid_exhausted")
                res_err = ModelResult(
                    request_digest=req.request_digest,
                    stage=ModelStage.ARBITRATE,
                    source=ModelSource.LIVE,
                    usage=Usage(new_input=e_in, new_output=e_out),
                    validated_payload=Judgement(
                        verdict=ModelVerdict.UNDECIDABLE,
                        summary=err_e or "arbitrate_invalid_exhausted",
                        sci_category="NONE",
                        missing_context=[],
                    ),
                    candidates=[],
                    raw_findings=[],
                )
                return res_err, [], {}, False
            return _judgement_data_to_stage_result(
                req,
                arb_data,
                e_in,
                e_out,
                decl,
                binding,
                member_targets=member_targets,
                member_decls_by_name=member_decls_by_name,
            )

        a_entry, a_res, a_extras, a_cands, a_hit = _execute_stage_with_cache(
            request=a_req,
            cache=cache,
            retention=retention,
            binding=binding,
            source_evidence_id=eff_source_evidence_id,
            cache_complete=cache_complete,
            live_fn=_run_arbiter,
        )
        if a_hit:
            any_cache_hit = True
            if a_res.usage.historical_input is None:
                hist_in_missing = True
            else:
                hist_in += a_res.usage.historical_input
            if a_res.usage.historical_output is None:
                hist_out_missing = True
            else:
                hist_out += a_res.usage.historical_output
        else:
            all_stages_cached = False
            total_in += a_res.usage.new_input or 0
            total_out += a_res.usage.new_output or 0
            if a_stage_err:
                return (
                    _error_verdict(
                        used_model=f"{norm_model}->{clients_state['norm_escalate_model']}",
                        dealias=dealias,
                        n_samples=n_samples,
                        bt=chosen_bt,
                        error_reason=a_stage_err[0],
                        total_in=total_in,
                        total_out=total_out,
                        hist_in=hist_in,
                        hist_out=hist_out,
                        any_cache_hit=any_cache_hit,
                        hist_in_missing=hist_in_missing,
                        hist_out_missing=hist_out_missing,
                        final_request_digest=final_request_digest,
                        stage_digests=stage_digests,
                        model_calls=model_calls,
                    ),
                    [],
                    extra_batches,
                )

        if a_entry is not None:
            arb_data_out = _judgement_entry_to_raw_dict(a_entry)
        else:
            assert isinstance(a_res.validated_payload, Judgement)
            tmp_a = ModelCacheEntry(
                request_digest=a_req.request_digest,
                prompt_digest=a_req.prompt_digest,
                input_digest=a_req.input_digest,
                protocol_digest=a_req.protocol_digest,
                parent_digests=list(a_req.parent_digests),
                stage=ModelStage.ARBITRATE,
                provider=a_req.provider,
                model=a_req.model,
                template_version=a_req.template_version,
                sample_index=a_req.sample_index,
                requested_samples=a_req.requested_samples,
                response_digest=canonical_digest({"tmp": a_req.request_digest}, namespace="model_response"),
                validated_payload=a_res.validated_payload,
                candidates=a_cands,
                raw_findings=list(a_res.raw_findings),
                historical_usage=Usage(new_input=0, new_output=0),
                extra_fields=a_extras,
            )
            arb_data_out = _judgement_entry_to_raw_dict(tmp_a)
        arb_v = str(arb_data_out.get("verdict", "")).strip().upper()
        if arb_v not in _VALID_MODEL_VERDICTS:
            return (
                _error_verdict(
                    used_model=f"{norm_model}->{clients_state['norm_escalate_model']}",
                    dealias=dealias,
                    n_samples=n_samples,
                    bt=chosen_bt,
                    error_reason=f"arbitrate_invalid_verdict:{arb_v!r}",
                    total_in=total_in,
                    total_out=total_out,
                    hist_in=hist_in,
                    hist_out=hist_out,
                    any_cache_hit=any_cache_hit,
                    hist_in_missing=hist_in_missing,
                    hist_out_missing=hist_out_missing,
                    final_request_digest=final_request_digest,
                    stage_digests=stage_digests,
                    model_calls=model_calls,
                ),
                [],
                extra_batches,
            )
        raw_verdict = arb_v
        judge_data = arb_data_out
        chosen_hit = a_hit
        chosen_rebound_cands = list(a_res.candidates)
        chosen_cached_cands = list(a_cands)
        chosen_cand_mkey = a_cands[0].member_stable_key if a_cands else None
        stage_status = "abstained" if arb_v == "UNDECIDABLE" else "completed"
        abstain_reason = None if arb_v != "UNDECIDABLE" else "arbiter_undecidable"
        used_model = f"{norm_model}->{clients_state['norm_escalate_model']}"

    # Layer 3b: Sandboxed Python Numerical Falsifier for noncomputable analytic multi-def chains
    # Both trigger and execution share the exact slice including ``decl.localDefs``.
    numeric_checks_run = 0
    numeric_not_run_reason: str | None = None
    numeric_outcome_meta: dict[str, object] | None = None
    compact_for_num = build_decl_slice_with_defs(decl, strip_docstrings=True)
    if not numeric_check:
        numeric_not_run_reason = "disabled"
    elif raw_verdict != "ALIGNED":
        numeric_not_run_reason = "verdict_not_aligned"
    elif not spec_text:
        numeric_not_run_reason = "missing_spec"
    elif not should_run_numeric_check(compact_for_num):
        numeric_not_run_reason = _numeric_skip_reason(compact_for_num)
    else:
        if clients_state["norm_escalate_model"]:
            num_client, num_model = _ensure_escalate_client()
        else:
            num_client, num_model = _ensure_judge_client()

        def _num_call_json(c: Any, model: str, system_prompt: str, user_prompt: str) -> tuple[dict[str, Any], int, int]:
            use_tracked = (
                _call_openai_json is _ORIG_CALL_OPENAI_JSON
                and call_provider_json is _ORIG_CALL_PROVIDER_JSON
            )
            if use_tracked:
                ac = [0]
                ua = [0, 0]
                try:
                    return call_provider_json(
                        c,
                        model=model,
                        system_prompt=system_prompt,
                        user_prompt=user_prompt,
                        retries=2,
                        attempt_counter=ac,
                        usage_acc=ua,
                    )
                finally:
                    _num_call_json.last_stats = {"calls": max(1, ac[0]), "in": max(0, ua[0]), "out": max(0, ua[1])}  # type: ignore[attr-defined]
            try:
                data_n, in_n, out_n = _call_openai_json(
                    c,
                    model=model,
                    system_prompt=system_prompt,
                    user_prompt=user_prompt,
                    retries=1,
                )
            except Exception:
                _num_call_json.last_stats = {"calls": 1, "in": 0, "out": 0}  # type: ignore[attr-defined]
                raise
            _num_call_json.last_stats = {  # type: ignore[attr-defined]
                "calls": 1,
                "in": max(0, int(in_n or 0)),
                "out": max(0, int(out_n or 0)),
            }
            return data_n, in_n, out_n

        _num_call_json.last_stats = {"calls": 0, "in": 0, "out": 0}  # type: ignore[attr-defined]

        num_outcome, num_audit = run_analytic_numeric_falsifier(
            client=num_client,
            call_json_fn=_num_call_json,
            model=num_model,
            lean_code=compact_for_num,
            spec_text=spec_text,
        )
        numeric_checks_run = 1
        model_calls += num_outcome.model_calls
        all_stages_cached = False
        total_in += num_outcome.prompt_tokens
        total_out += num_outcome.completion_tokens
        numeric_not_run_reason = num_outcome.not_run_reason
        numeric_outcome_meta = {
            "ran": num_outcome.ran,
            "evaluable": num_outcome.evaluable,
            "falsified": num_outcome.falsified,
            "converged": num_outcome.converged,
            "residual": num_outcome.residual,
            "error": num_outcome.error or None,
            "not_run_reason": num_outcome.not_run_reason,
            "input_digest": num_outcome.input_digest,
            "parameters": num_outcome.parameters,
            "precision_bits": num_outcome.precision_bits,
            "error_bound": num_outcome.error_bound,
            "repro_condition": num_outcome.repro_condition,
            "model_calls": num_outcome.model_calls,
        }
        num_tid = (
            numeric_target_ref.target_id
            if numeric_target_ref is not None
            else (
                single_target_ref.target_id
                if single_target_ref is not None
                else f"decl:{decl.declName}"
            )
        )
        extra_batches.append(
            _build_numeric_check_batch(
                check_id=f"chk_num_{num_tid}",
                target_id=num_tid,
                context_digest=eff_ctx_digest,
                outcome=num_outcome,
                attempts=max(1, num_outcome.model_calls),
            )
        )
        if num_outcome.falsified and num_audit is not None:
            raw_verdict = "MISFORMALIZED"
            judge_data = num_audit
            used_model = f"{used_model}+num"

    sci_cat = str(judge_data.get("sci_category", "NONE")).strip() or "NONE"
    summary = str(judge_data.get("summary", "")).strip()
    raw_missing = judge_data.get("missing_context") or []
    missing_context = [
        str(x).strip()
        for x in (raw_missing if isinstance(raw_missing, list) else [raw_missing])
        if str(x).strip()
    ]
    suggested_sig = (
        str(judge_data.get("suggested_lean_signature")).strip()
        if judge_data.get("suggested_lean_signature")
        else None
    )

    w_raw = judge_data.get("diverging_witness") or {}
    witness = DivergingWitness(
        object_description=str(w_raw.get("object_description") or "").strip(),
        lean_truth_value=str(w_raw.get("lean_truth_value") or "").strip(),
        informal_truth_value=str(w_raw.get("informal_truth_value") or "").strip(),
        optional_lean_example=(
            str(w_raw.get("optional_lean_example")).strip()
            if w_raw.get("optional_lean_example")
            else None
        ),
    )

    findings: list[Finding] = []
    has_concrete_witness = len(witness.object_description) >= 8
    fix_equiv: EquivalenceResult | None = None
    fix_recheck: FixRecheckResult | None = None
    negation_certified = False
    candidate_member_name: str | None = None
    verify_batch: CheckBatch | None = None
    verdict_candidate_ids: list[str] = []
    chosen_verify_cand: Candidate | None = None
    if chosen_hit and chosen_rebound_cands:
        chosen_verify_cand = chosen_rebound_cands[0]
        if eff_source_evidence_id is not None:
            verdict_candidate_ids = [chosen_verify_cand.candidate_id]
    elif chosen_cached_cands and eff_source_evidence_id is not None:
        _cc0 = chosen_cached_cands[0]
        _live_mid: str | None = None
        _live_snap = _cc0.snapshot
        _live_td = _cc0.expected_type_digest
        if binding is not None and _cc0.member_stable_key:
            _bm = binding.members_by_stable_key.get(_cc0.member_stable_key)
            if _bm is not None and _cc0.member_stable_key not in binding.ambiguous_stable_keys:
                _live_mid, _live_snap = _bm
                _live_td = binding.member_type_digests.get(_cc0.member_stable_key, _live_td)
        elif single_target_ref is not None:
            _live_mid = single_target_ref.target_id
            _live_snap = single_target_ref.snapshot
        chosen_verify_cand = Candidate(
            candidate_id=f"cand_{uuid.uuid4().hex[:12]}",
            source_evidence_id=eff_source_evidence_id,
            member_id=_live_mid,
            snapshot=_live_snap,
            expected_type_digest=_live_td,
            assignments=[],
            proof_text=_cc0.proof_text,
        )
        verdict_candidate_ids = [chosen_verify_cand.candidate_id]

    if verify_witness and raw_verdict in ("SUSPICIOUS", "MISFORMALIZED"):
        target_decl_for_verify: DeclIR | None = decl
        target_ref_for_verify: TargetRef | None = single_target_ref
        member_resolve_err: str | None = None
        if member_targets:
            if chosen_hit and len(member_targets) > 1:
                if chosen_verify_cand is None:
                    target_decl_for_verify, target_ref_for_verify, member_resolve_err = (
                        None,
                        None,
                        "missing_cached_candidate",
                    )
                elif chosen_cand_mkey is None or chosen_verify_cand.member_id is None:
                    target_decl_for_verify, target_ref_for_verify, member_resolve_err = (
                        None,
                        None,
                        "unbound_cached_joint_candidate",
                    )
                else:
                    _exp_td = (
                        binding.member_type_digests.get(chosen_cand_mkey)
                        if binding is not None
                        else None
                    )
                    if _exp_td is not None and chosen_verify_cand.expected_type_digest != _exp_td:
                        target_decl_for_verify, target_ref_for_verify, member_resolve_err = (
                            None,
                            None,
                            "type_digest_missing_or_mismatch",
                        )
                    else:
                        target_decl_for_verify, target_ref_for_verify, member_resolve_err = (
                            _select_joint_member_for_verify(
                                member_targets=member_targets,
                                member_decls_by_name=member_decls_by_name,
                                candidate_member_key=chosen_cand_mkey,
                                binding=binding,
                                witness=witness,
                                summary=summary,
                                allow_text_fallback=False,
                            )
                        )
                        if (
                            member_resolve_err is None
                            and target_ref_for_verify is not None
                            and chosen_verify_cand.member_id != target_ref_for_verify.target_id
                        ):
                            target_decl_for_verify, target_ref_for_verify, member_resolve_err = (
                                None,
                                None,
                                "cached_candidate_member_mismatch",
                            )
            else:
                target_decl_for_verify, target_ref_for_verify, member_resolve_err = _select_joint_member_for_verify(
                    member_targets=member_targets,
                    member_decls_by_name=member_decls_by_name,
                    candidate_member_key=chosen_cand_mkey,
                    binding=binding,
                    witness=witness,
                    summary=summary,
                    allow_text_fallback=not chosen_hit,
                )
            if target_ref_for_verify is not None:
                candidate_member_name = target_ref_for_verify.full_name or target_ref_for_verify.target_id
                if chosen_verify_cand is not None and not chosen_hit and chosen_verify_cand.member_id is None:
                    _live_sk_td = chosen_verify_cand.expected_type_digest
                    if binding is not None:
                        _mkeys = [
                            sk
                            for sk, mapped in binding.members_by_stable_key.items()
                            if mapped[0] == target_ref_for_verify.target_id
                        ]
                        if len(_mkeys) == 1:
                            _live_sk_td = binding.member_type_digests.get(_mkeys[0], _live_sk_td)
                    chosen_verify_cand = chosen_verify_cand.model_copy(
                        update={
                            "member_id": target_ref_for_verify.target_id,
                            "snapshot": target_ref_for_verify.snapshot,
                            "expected_type_digest": _live_sk_td,
                        }
                    )

        expected_tid = target_ref_for_verify.target_id if target_ref_for_verify is not None else None
        if member_resolve_err is not None or target_decl_for_verify is None:
            negation_certified = False
            note = f"Skipped witness certification: {member_resolve_err or 'concrete member unresolved'}"
            lifted_snippet = None
        elif verify_fn is not None:
            raw_verify = verify_fn(
                decl=target_decl_for_verify,
                file_path=file_path,
                witness=witness,
            )
            if isinstance(raw_verify, CheckBatch):
                verify_batch = raw_verify
                certified, claim_stmt = _qualified_negation_from_batch(
                    verify_batch,
                    expected_target_id=expected_tid,
                )
                negation_certified = certified
                note = claim_stmt or (
                    verify_batch.evidence[0].claim.statement
                    if verify_batch.evidence
                    else "Candidate negation verification did not produce a qualified ProofReceipt."
                )
                lifted_snippet = None
            elif (
                isinstance(raw_verify, tuple)
                and len(raw_verify) == 4
                and isinstance(raw_verify[0], CheckBatch)
            ):
                verify_batch, _legacy_ok, note, lifted_snippet = raw_verify
                negation_certified, _ = _qualified_negation_from_batch(
                    verify_batch,
                    expected_target_id=expected_tid,
                )
            else:
                _legacy_ok, legacy_note, lifted_snippet = raw_verify
                verify_batch = None
                negation_certified = False
                note = (
                    f"{legacy_note} (not certified: verifier returned legacy boolean without ProofReceipt)"
                    if _legacy_ok
                    else str(legacy_note)
                )
        else:
            eff_verify_cid = verify_check_id or (
                f"chk_verify_{target_ref_for_verify.target_id}"
                if target_ref_for_verify is not None
                else None
            )
            verify_batch, _legacy_ok, note, lifted_snippet = verify_witness_with_receipt(
                decl=target_decl_for_verify,
                file_path=file_path,
                witness=witness,
                project_cfg=project_cfg,
                retention=retention,
                sci_category=sci_cat,
                sci_dimension=_sci_dim_from_category(sci_cat),
                summary=summary,
                target_ref=target_ref_for_verify,
                source_evidence_id=eff_source_evidence_id,
                check_id=eff_verify_cid,
                source_bytes=source_bytes,
                proof_policy_digest=proof_policy_digest,
                artifact_dir=artifact_dir,
                artifact_root=artifact_root,
                candidate=chosen_verify_cand,
            )
            negation_certified, _ = _qualified_negation_from_batch(
                verify_batch,
                expected_target_id=expected_tid,
            )

        if verify_batch is not None:
            extra_batches.append(verify_batch)

        witness.kernel_verified = negation_certified
        witness.kernel_check_note = note
        if negation_certified and lifted_snippet and not witness.optional_lean_example:
            witness.optional_lean_example = lifted_snippet

        if suggested_sig:
            fix_decl = target_decl_for_verify if target_decl_for_verify is not None else decl
            fix_equiv = check_statement_equivalence(
                candidate_prop=fix_decl.prettyType,
                reference_prop=suggested_sig,
                context_file=file_path if file_path.suffix == ".lean" else None,
            )
            if fix_equiv.relation == "EQUIVALENT":
                equiv_note = (
                    f"Equiv note (does not suppress semantic verdict): proposed fix is formally "
                    f"EQUIVALENT to original statement ({fix_equiv.elapsed_ms} ms)."
                )
                witness.kernel_check_note = (
                    f"{witness.kernel_check_note} | {equiv_note}"
                    if witness.kernel_check_note
                    else equiv_note
                )
            elif fix_equiv.relation in ("SEPARATED", "WEAKER") and not negation_certified:
                equiv_note = f"Equiv note (not a negation certificate): {fix_equiv.relation} -- {fix_equiv.note}"
                witness.kernel_check_note = (
                    f"{witness.kernel_check_note} | {equiv_note}"
                    if witness.kernel_check_note
                    else equiv_note
                )

    if suggest_fix and raw_verdict in ("SUSPICIOUS", "MISFORMALIZED") and suggested_sig:
        fix_recheck = recheck_suggested_fix(
            decl=decl,
            file_path=file_path,
            suggested_signature=suggested_sig,
            project_cfg=project_cfg,
        )

    if raw_verdict == "UNDECIDABLE":
        ctx_str = ", ".join(missing_context[:6]) if missing_context else "unexpanded external definitions or missing background context"
        findings.append(
            Finding(
                rule_id="LSG304",
                layer="L3-llm",
                severity=Severity.INFO,
                sci_dimension=SCIDimension.HYGIENE,
                sci_category="H-UndecidableContextGap",
                title="Alignment undecidable from current context slice (FaithAlign abstention)",
                detail=(
                    summary
                    or "Insufficient formal/informal context to confirm or refute alignment; retrieve the missing definitions and re-audit."
                ),
                evidence=f"Missing context: {ctx_str}",
                machine_verified=False,
            )
        )
    elif raw_verdict in ("SUSPICIOUS", "MISFORMALIZED"):
        if negation_certified:
            sev = Severity.CRITICAL
            layer = "L3-witness"
            rule_id = "LSG301"
            title = f"Machine-verified semantic divergence ({sci_cat})"
        elif has_concrete_witness:
            sev = Severity.HIGH if raw_verdict == "MISFORMALIZED" else Severity.WARN
            layer = "L3-llm"
            rule_id = "LSG302"
            title = f"Witness-backed semantic misalignment ({sci_cat})"
        else:
            sev = Severity.INFO
            layer = "L3-llm"
            rule_id = "LSG303"
            title = f"Unwitnessed alignment note (auto-downgraded, {sci_cat})"

        evidence_parts = []
        if witness.object_description:
            evidence_parts.append(f"Witness: {witness.object_description}")
        if witness.lean_truth_value or witness.informal_truth_value:
            evidence_parts.append(
                f"Lean={witness.lean_truth_value} vs Informal={witness.informal_truth_value}"
            )
        if witness.kernel_check_note:
            evidence_parts.append(witness.kernel_check_note)

        findings.append(
            Finding(
                rule_id=rule_id,
                layer=layer,
                severity=sev,
                sci_dimension=_sci_dim_from_category(sci_cat),
                sci_category=sci_cat,
                title=title,
                detail=summary or "Blind back-translation diverged from the informal specification.",
                evidence=" | ".join(evidence_parts) if evidence_parts else None,
                machine_verified=negation_certified,
            )
        )

    all_cached_no_live = bool(all_stages_cached and model_calls == 0)
    verdict = LLMVerdict(
        ran=True,
        cached=all_cached_no_live,
        model=used_model,
        dealiased=dealias,
        samples=n_samples,
        blind_translation=chosen_bt,
        verdict=raw_verdict,
        sci_category=sci_cat,
        summary=summary,
        missing_context=missing_context,
        suggested_lean_signature=suggested_sig if raw_verdict not in ("ALIGNED", "UNDECIDABLE") else None,
        fix_equivalence=fix_equiv,
        fix_recheck=fix_recheck if raw_verdict not in ("ALIGNED", "UNDECIDABLE") else None,
        diverging_witness=witness if has_concrete_witness else None,
        prompt_tokens=0 if all_cached_no_live else total_in,
        completion_tokens=0 if all_cached_no_live else total_out,
        historical_prompt_tokens=hist_in if (any_cache_hit and not hist_in_missing) else None,
        historical_completion_tokens=hist_out if (any_cache_hit and not hist_out_missing) else None,
        request_digest=final_request_digest,
        cache_stage_digests=stage_digests,
        stage_status="abstained" if raw_verdict == "UNDECIDABLE" else stage_status,
        error_reason=None,
        abstain_reason=abstain_reason,
        model_calls=model_calls,
        numeric_checks_run=numeric_checks_run,
        numeric_not_run_reason=numeric_not_run_reason,
        numeric_outcome=numeric_outcome_meta,
        candidate_member=candidate_member_name,
        candidate_ids=verdict_candidate_ids,
    )
    return verdict, findings, extra_batches


def run_llm_audit(
    decl: DeclIR,
    file_path: Path,
    spec_text: str | None,
    prior_findings: list[Finding],
    model: str = "gpt-5.4-mini",
    judge_model: str | None = None,
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    dealias: bool = True,
    verify_witness: bool = False,
    suggest_fix: bool = False,
    numeric_check: bool = True,
    samples: int = 1,
    api_key: str | None = None,
    base_url: str | None = None,
    project_cfg: ProjectConfig | None = None,
    *,
    cache: ModelCache | None = None,
    retention: RetentionPolicy = RetentionPolicy.DIGEST_ONLY,
    binding: TargetBindingContext | None = None,
    cache_complete: bool = True,
    source_evidence_id: str | None = None,
    sampling_params: dict[str, Any] | None = None,
    template_version: str = LLM_TEMPLATE_VERSION,
    verify_fn: Callable[..., Any] | None = None,
) -> tuple[LLMVerdict, list[Finding]]:
    """Backward-compatible wrapper around :func:`run_llm_audit_with_evidence`."""
    verdict, findings, _batches = run_llm_audit_with_evidence(
        decl=decl,
        file_path=file_path,
        spec_text=spec_text,
        prior_findings=prior_findings,
        model=model,
        judge_model=judge_model,
        escalate_model=escalate_model,
        provider=provider,
        judge_provider=judge_provider,
        dealias=dealias,
        verify_witness=verify_witness,
        suggest_fix=suggest_fix,
        numeric_check=numeric_check,
        samples=samples,
        api_key=api_key,
        base_url=base_url,
        project_cfg=project_cfg,
        cache=cache,
        retention=retention,
        binding=binding,
        cache_complete=cache_complete,
        source_evidence_id=source_evidence_id,
        sampling_params=sampling_params,
        template_version=template_version,
        verify_fn=verify_fn,
    )
    return verdict, findings
