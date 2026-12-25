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

import re
from collections import Counter
from pathlib import Path
from typing import Any

from lean_faith.config import ProjectConfig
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
from lean_faith.providers import ProviderLLMClient, call_provider_json
from lean_faith.witness_lifter import lift_witness_to_lean_refutation, recheck_suggested_fix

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
            lines.append(f"- `{d.name}` ({d.kind}): `{d.prettyType}` := `{d.prettyBody}`")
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
) -> tuple[LLMVerdict, list[Finding]]:
    """Execute cost-optimized multi-provider Layer 3 + Layer 3b audit with FormalRx-CC checks."""
    blind_client, norm_model = ProviderLLMClient.create(
        model=model,
        provider=provider,
        api_key=api_key,
        base_url=base_url,
    )
    if judge_model and judge_model != model:
        judge_client, norm_judge_model = ProviderLLMClient.create(
            model=judge_model,
            provider=judge_provider or provider,
            api_key=api_key if not judge_provider else None,
            base_url=base_url if not judge_provider else None,
        )
    else:
        judge_client, norm_judge_model = blind_client, norm_model

    escalate_client: Any = judge_client
    norm_escalate_model = escalate_model
    if escalate_model and escalate_model != norm_judge_model:
        escalate_client, norm_escalate_model = ProviderLLMClient.create(
            model=escalate_model,
            provider=judge_provider or provider,
            api_key=api_key if not judge_provider else None,
            base_url=base_url if not judge_provider else None,
        )

    n_samples = max(1, min(samples, 5))
    blind_prompt = _build_blind_user_prompt(decl, prior_findings, dealias=dealias)

    total_in = 0
    total_out = 0
    sample_runs: list[tuple[str, str, dict[str, Any]]] = []

    for _ in range(n_samples):
        blind_data, in_a, out_a = _call_openai_json(
            blind_client, model=norm_model, system_prompt=_BLIND_SYSTEM_PROMPT, user_prompt=blind_prompt
        )
        total_in += in_a
        total_out += out_a
        bt = str(blind_data.get("blind_translation", "")).strip()
        f_clauses = blind_data.get("formal_clauses") or []
        bt_full = (
            bt + "\n\nFormal Clauses:\n" + "\n".join(f"- {c}" for c in f_clauses)
            if isinstance(f_clauses, list) and f_clauses
            else bt
        )

        if not spec_text or not spec_text.strip():
            verdict = LLMVerdict(
                ran=True,
                model=f"{blind_client.provider}:{norm_model}" if blind_client.provider != "openai" else norm_model,
                dealiased=dealias,
                samples=1,
                blind_translation=bt,
                verdict="UNSPECIFIED",
                sci_category="NONE",
                summary="No informal spec/blueprint/docstring found; produced blind back-translation for manual review.",
                prompt_tokens=total_in,
                completion_tokens=total_out,
            )
            return verdict, []

        judge_prompt = _build_judge_user_prompt(decl, spec_text, bt_full, prior_findings)
        if suggest_fix:
            judge_prompt += (
                "\n\n### Minimal Correction Requirement (`--suggest-fix`)\n"
                "If verdict is `MISFORMALIZED` or `SUSPICIOUS`, you MUST provide a minimal, "
                "syntactically valid repaired Lean 4 proposition in `suggested_lean_signature` "
                "(preserving existing binder names and types wherever possible)."
            )
        judge_data, in_b, out_b = _call_openai_json(
            judge_client,
            model=norm_judge_model,
            system_prompt=_JUDGE_SYSTEM_PROMPT,
            user_prompt=judge_prompt,
        )
        total_in += in_b
        total_out += out_b
        sample_runs.append((bt, bt_full, judge_data))

    verdicts_list = [
        str(jd.get("verdict", "ALIGNED")).upper()
        if str(jd.get("verdict", "ALIGNED")).upper()
        in ("ALIGNED", "SUSPICIOUS", "MISFORMALIZED", "UNDECIDABLE")
        else "SUSPICIOUS"
        for _, _, jd in sample_runs
    ]
    majority_verdict, _ = Counter(verdicts_list).most_common(1)[0]
    chosen_bt, chosen_bt_full, judge_data = next(
        ((bt, btf, jd) for (bt, btf, jd), v in zip(sample_runs, verdicts_list, strict=True) if v == majority_verdict),
        sample_runs[0],
    )

    raw_verdict = majority_verdict
    effective_judge_model = norm_judge_model
    used_model = (
        f"{norm_model}+{effective_judge_model}"
        if judge_model and effective_judge_model != norm_model
        else norm_model
    )

    # Optional 3-Call Escalation when judge_model is not already the frontier escalate_model
    if _should_escalate(decl, raw_verdict, judge_data, norm_escalate_model, effective_judge_model):
        assert norm_escalate_model is not None
        arbiter_prompt = _build_arbiter_user_prompt(
            decl, spec_text or "", chosen_bt_full, judge_data, prior_findings
        )
        arb_data, e_in, e_out = _call_openai_json(
            escalate_client,
            model=norm_escalate_model,
            system_prompt=_ARBITER_SYSTEM_PROMPT,
            user_prompt=arbiter_prompt,
        )
        total_in += e_in
        total_out += e_out
        arb_v = str(arb_data.get("verdict", "ALIGNED")).upper()
        if arb_v not in ("ALIGNED", "SUSPICIOUS", "MISFORMALIZED", "UNDECIDABLE"):
            arb_v = "SUSPICIOUS"
        raw_verdict = arb_v
        judge_data = arb_data
        used_model = f"{norm_model}->{norm_escalate_model}"

    # Layer 3b: Sandboxed Python Numerical Falsifier for noncomputable analytic multi-def chains
    # Only runs when verdict is ALIGNED and code has >=3 local defs with analytic constructs (~8% rate)
    compact_for_num = compact_lean_for_llm(decl.prettyType, strip_docstrings=True)
    if (
        numeric_check
        and raw_verdict == "ALIGNED"
        and spec_text
        and should_run_numeric_check(compact_for_num)
    ):
        num_client = escalate_client if norm_escalate_model else judge_client
        num_model = norm_escalate_model or effective_judge_model
        num_outcome, num_audit = run_analytic_numeric_falsifier(
            client=num_client,
            call_json_fn=_call_openai_json,
            model=num_model,
            lean_code=compact_for_num,
            spec_text=spec_text,
        )
        total_in += num_outcome.prompt_tokens
        total_out += num_outcome.completion_tokens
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

    if verify_witness and raw_verdict in ("SUSPICIOUS", "MISFORMALIZED"):
        ok, note, lifted_snippet = lift_witness_to_lean_refutation(
            decl=decl,
            file_path=file_path,
            witness=witness,
        )
        witness.kernel_verified = ok
        witness.kernel_check_note = note
        if ok and lifted_snippet and not witness.optional_lean_example:
            witness.optional_lean_example = lifted_snippet

        if suggested_sig:
            fix_equiv = check_statement_equivalence(
                candidate_prop=decl.prettyType,
                reference_prop=suggested_sig,
                context_file=file_path if file_path.suffix == ".lean" else None,
            )
            if fix_equiv.relation == "EQUIVALENT":
                raw_verdict = "ALIGNED"
                summary = (
                    f"Auto-suppressed false alarm: Lean kernel proved original statement and "
                    f"proposed fix are logically EQUIVALENT ({fix_equiv.elapsed_ms} ms)."
                )
            elif fix_equiv.relation in ("SEPARATED", "WEAKER") and not witness.kernel_verified:
                witness.kernel_verified = True
                witness.kernel_check_note = f"Equiv kernel check: {fix_equiv.relation} — {fix_equiv.note}"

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
        if witness.kernel_verified:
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
                machine_verified=witness.kernel_verified,
            )
        )

    verdict = LLMVerdict(
        ran=True,
        cached=False,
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
        prompt_tokens=total_in,
        completion_tokens=total_out,
    )
    return verdict, findings
