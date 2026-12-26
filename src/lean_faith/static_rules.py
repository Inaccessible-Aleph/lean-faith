"""Layer 1: Deterministic static semantic rules mapped to FormalRx SCI taxonomy (0 Token)."""

from __future__ import annotations

import re

from lean_faith.ir import DeclIR, Finding, SCIDimension, Severity
from lean_faith.junk_registry import JunkValueRule, evaluate_junk_registry

_COMPILER_TRUST_AXIOMS = frozenset({"Lean.ofReduceBool", "Lean.trustCompiler"})


def _has_denom_guard(decl: DeclIR, denom_pretty: str) -> bool:
    """Heuristic check for an explicit nonzero/positivity guard on `denom_pretty` in premises."""
    denom = denom_pretty.strip()
    if not denom:
        return False
    escaped = re.escape(denom)
    guard_patterns = [
        rf"\b{escaped}\s*(≠|!=|>)\s*0\b",
        rf"\b0\s*<\s*{escaped}\b",
        rf"\b(?:instLTNat\.lt|LT\.lt|Nat\.lt)\s+0\s+{escaped}\b",
        rf"\b(?:GT\.gt)\s+{escaped}\s+0\b",
        rf"\bNe\s+{escaped}\s+0\b",
        rf"\bNe\s+0\s+{escaped}\b",
        rf"\bNot\s*\(\s*Eq\s+{escaped}\s+0\s*\)",
        rf"\bNeZero\s+{escaped}\b",
        rf"\bIsUnit\s+{escaped}\b",
        rf"\bPos\b.*\b{escaped}\b",
    ]
    for b in decl.binders:
        if not b.isProp:
            continue
        t = b.prettyType
        if any(re.search(pat, t) for pat in guard_patterns):
            return True
    return False


def evaluate_static_rules(
    decl: DeclIR,
    custom_junk_rules: list[JunkValueRule] | tuple[JunkValueRule, ...] = (),
    defer_nat_sub_to_probes: bool = False,
) -> list[Finding]:
    """Run Layer 1 deterministic rules (LSG001-LSG015 + custom Guard-Aware junk registry).

    When `defer_nat_sub_to_probes=True`, per-site `Nat.sub` guard verification (`b ≤ a`)
    is performed in Layer 2 with full path-sensitive context (`omega`/`assumption`/`simp_all`).
    """
    findings: list[Finding] = []
    sig = decl.astSignals

    # LSG001: Per-site Nat truncated subtraction (fallback when Layer 2 probes are skipped)
    if not defer_nat_sub_to_probes or (sig.natSubExprs and not sig.natSubSites):
        if sig.natSubSites:
            for site in sig.natSubSites:
                findings.append(
                    Finding(
                        rule_id="LSG001",
                        layer="L1-static",
                        severity=Severity.WARN,
                        sci_dimension=SCIDimension.IMPLEMENTATION,
                        sci_category="I-NatSubTruncation",
                        title=f"Nat subtraction guard not confirmed statically at `{site.exprPretty}`",
                        detail=(
                            f"Layer 2 probes did not run to verify `{site.rhsPretty} ≤ {site.lhsPretty}` "
                            "under this site's path context. This does not prove the statement is wrong, "
                            "but unguarded `Nat.sub` truncates to `0` when the RHS exceeds the LHS."
                        ),
                        evidence=f"{site.exprPretty} (unconfirmed: {site.rhsPretty} ≤ {site.lhsPretty})",
                    )
                )
        elif sig.natSubExprs:
            for expr_str in sig.natSubExprs:
                findings.append(
                    Finding(
                        rule_id="LSG001",
                        layer="L1-static",
                        severity=Severity.WARN,
                        sci_dimension=SCIDimension.IMPLEMENTATION,
                        sci_category="I-NatSubTruncation",
                        title=f"Nat subtraction guard not confirmed statically at `{expr_str}`",
                        detail=(
                            "Declaration uses natural-number subtraction (`Nat.sub`), which truncates "
                            "to `0` whenever `a < b`. Run Layer 2 probes to check per-site guards."
                        ),
                        evidence=expr_str,
                    )
                )

    # LSG002: Division without denominator nonzero guard
    unguarded_divs = [
        d
        for d in sig.divExprs
        if not d.isNonzeroLiteral and not _has_denom_guard(decl, d.denomPretty)
    ]
    if unguarded_divs:
        examples = [f"`{d.exprPretty}` (domain `{d.domainType}`)" for d in unguarded_divs[:3]]
        findings.append(
            Finding(
                rule_id="LSG002",
                layer="L1-static",
                severity=Severity.WARN,
                sci_dimension=SCIDimension.IMPLEMENTATION,
                sci_category="I-TotalisedDivision",
                title="Division without explicit nonzero denominator guard",
                detail=(
                    "In Lean 4, division by zero evaluates to `0` (totalisation). No explicit "
                    "`≠ 0` / `> 0` / `NeZero` guard was detected for the denominator(s); check "
                    "whether the `denom = 0` boundary silently shifts semantics."
                ),
                evidence="; ".join(examples),
            )
        )

    # LSG003, LSG007, LSG011-LSG014 + custom user rules via declarative Guard-Aware Junk-Value Registry
    findings.extend(evaluate_junk_registry(decl, custom_rules=custom_junk_rules))

    # LSG004: Unused explicit non-Prop type binder (ghost quantifier variable)
    if sig.unusedTypeBinders:
        findings.append(
            Finding(
                rule_id="LSG004",
                layer="L1-static",
                severity=Severity.HIGH,
                sci_dimension=SCIDimension.SEMANTIC,
                sci_category="S-UnusedQuantifierBinder",
                title="Quantified variable does not appear in hypotheses or conclusion",
                detail=(
                    "Explicit non-`Prop` binder(s) are never referenced anywhere in the theorem "
                    "statement. This often indicates a typo, dropped constraint, or malformed "
                    "statement."
                ),
                evidence=", ".join(sig.unusedTypeBinders),
            )
        )

    # LSG005: Unused Prop hypothesis in completed proof body
    if sig.unusedProofHyps and not decl.usesSorry:
        findings.append(
            Finding(
                rule_id="LSG005",
                layer="L1-static",
                severity=Severity.WARN,
                sci_dimension=SCIDimension.CONSTRAINT,
                sci_category="C-UnusedProofHypothesis",
                title="Hypothesis declared in theorem signature is never used in proof",
                detail=(
                    "The compiled proof term does not reference one or more explicit `Prop` "
                    "hypotheses. Either the premise is redundant, the conclusion holds trivially, "
                    "or other premises are already contradictory."
                ),
                evidence=", ".join(sig.unusedProofHyps),
            )
        )

    # LSG006: Local definition shadows a standard mathematical concept name
    shadowing = [d for d in decl.localDefs if d.shadowsStandard]
    if shadowing:
        findings.append(
            Finding(
                rule_id="LSG006",
                layer="L1-static",
                severity=Severity.WARN,
                sci_dimension=SCIDimension.SEMANTIC,
                sci_category="S-LocalDefShadowing",
                title="Local definition shadows a standard mathematical concept name",
                detail=(
                    "The theorem depends on project-local definition(s) whose name resembles a "
                    "standard mathematical notion. Inspect the expanded body carefully (or run "
                    "Layer 3 with `--dealias`) to ensure no conditions were silently omitted."
                ),
                evidence=", ".join(f"`{d.name}` ({d.alias})" for d in shadowing),
            )
        )

    # LSG008: Tautological conclusion or trivially true Nat non-negativity (0 ≤ n / n ≥ 0 on Nat)
    if sig.conclusionIsNatNonneg:
        findings.append(
            Finding(
                rule_id="LSG008",
                layer="L1-static",
                severity=Severity.HIGH,
                sci_dimension=SCIDimension.SEMANTIC,
                sci_category="S-NatNonnegTautology",
                title="Trivially true `Nat` non-negativity conclusion (`0 ≤ e` / `e ≥ 0`)",
                detail=(
                    "Every `Nat` is unconditionally ≥ 0 in Lean (`Nat.zero_le`). Proving a "
                    "non-negativity inequality over `Nat` instead of `Int` or `Real` is a classic "
                    "domain-downgrade misformalization."
                ),
                evidence=decl.conclusionPretty,
            )
        )
    elif sig.conclusionIsTautology:
        findings.append(
            Finding(
                rule_id="LSG008",
                layer="L1-static",
                severity=Severity.HIGH,
                sci_dimension=SCIDimension.SEMANTIC,
                sci_category="S-SyntacticTautology",
                title="Conclusion is a syntactic tautology (`True`, `x = x`, or `P ↔ P`)",
                detail=(
                    "The theorem conclusion holds identically by reflexivity or `True.intro`, "
                    "strongly indicating a degenerate or corrupted formalization."
                ),
                evidence=decl.conclusionPretty,
            )
        )

    # LSG009: Non-standard / untrusted axioms (native_decide -> Lean.ofReduceBool, custom axioms)
    if sig.untrustedAxioms:
        findings.append(
            Finding(
                rule_id="LSG009",
                layer="L1-static",
                severity=Severity.CRITICAL,
                sci_dimension=SCIDimension.HYGIENE,
                sci_category="H-UntrustedAxioms",
                title="Declaration transitively depends on non-standard or compiler-trust axioms",
                detail=(
                    "Found transitive axiom(s) outside Lean's standard foundational trio "
                    "(`propext`, `Classical.choice`, `Quot.sound`), such as `Lean.ofReduceBool` "
                    "(from `native_decide`) or custom `axiom` declarations."
                ),
                evidence=", ".join(sig.untrustedAxioms),
                machine_verified=True,
            )
        )

    # LSG010: TCB expansion & @[csimp] / @[implemented_by] / @[extern] / unsafe axiom smuggling
    tcb_parts: list[str] = []
    if sig.csimpDecls:
        tcb_parts.append(f"@[csimp]: {', '.join(sig.csimpDecls[:3])}")
    if sig.implementedByDecls:
        tcb_parts.append(f"@[implemented_by]: {', '.join(sig.implementedByDecls[:3])}")
    if sig.localExternDecls:
        tcb_parts.append(f"@[extern]: {', '.join(sig.localExternDecls[:3])}")
    if sig.unsafeDecls:
        tcb_parts.append(f"unsafe: {', '.join(sig.unsafeDecls[:3])}")

    uses_compiler_trust = any(ax in _COMPILER_TRUST_AXIOMS for ax in decl.axiomsUsed)
    if sig.csimpSmuggledAxioms or (uses_compiler_trust and tcb_parts):
        ev_items = list(tcb_parts)
        if sig.csimpSmuggledAxioms:
            ev_items.append(f"smuggled axioms: {', '.join(sig.csimpSmuggledAxioms[:4])}")
        if uses_compiler_trust:
            ev_items.append("co-occurs with `native_decide`/compiler-trust axiom")
        findings.append(
            Finding(
                rule_id="LSG010",
                layer="L1-static",
                severity=Severity.CRITICAL,
                sci_dimension=SCIDimension.HYGIENE,
                sci_category="H-CSimpAxiomSmuggling",
                title="Critical TCB expansion / `@[csimp]` or `@[implemented_by]` axiom smuggling detected",
                detail=(
                    "A transitive dependency uses `@[csimp]`, `@[implemented_by]`, `@[extern]`, or "
                    "`unsafe` alongside `native_decide` or a `sorry`/untrusted axiom hidden inside "
                    "the compiler replacement lemma/target (bypassing standard `#print axioms`)."
                ),
                evidence=" | ".join(ev_items),
                machine_verified=True,
            )
        )
    elif tcb_parts:
        findings.append(
            Finding(
                rule_id="LSG010",
                layer="L1-static",
                severity=Severity.HIGH,
                sci_dimension=SCIDimension.HYGIENE,
                sci_category="H-TCBExpansion",
                title="Declaration transitively depends on project-local TCB-expanding attributes",
                detail=(
                    "Detected project-local `@[csimp]`, `@[implemented_by]`, `@[extern]`, or "
                    "`unsafe` declarations in the transitive dependency closure. Verify these "
                    "compiler overrides do not introduce unsoundness when combined with codegen."
                ),
                evidence=" | ".join(tcb_parts),
                machine_verified=True,
            )
        )

    # LSG015: `formal-conjectures` / empty-set `sInf S = 0` and misplaced `answer(...)` patterns
    ty_text = decl.prettyType or ""
    has_nonempty_guard = bool(
        re.search(r"\b(?:Set\.Nonempty|Nonempty|BddBelow|ENNReal|ℝ≥0∞)\b", ty_text)
    )
    if (
        re.search(r"(?:Real\.sInf|\bsInf\b)\s*\{[^}]*\}\s*=\s*0\b|\b0\s*=\s*(?:Real\.sInf|\bsInf\b)\s*\{", ty_text)
        and not has_nonempty_guard
    ):
        findings.append(
            Finding(
                rule_id="LSG015",
                layer="L1-static",
                severity=Severity.WARN,
                sci_dimension=SCIDimension.IMPLEMENTATION,
                sci_category="I-EmptySetInfZeroTrap",
                title="Real `sInf {...} = 0` without `Nonempty`/`BddBelow` guard (empty-set junk trap)",
                detail=(
                    "In Mathlib, `sInf (∅ : Set ℝ) = 0`. Equating `sInf S = 0` without establishing "
                    "`S.Nonempty` (or returning `Option`) allows the statement to hold vacuously via "
                    "the empty-set junk default."
                ),
                evidence=ty_text[:180],
            )
        )
    if re.search(r"\banswer\s*\(\s*(?:sorry|True|False)\s*\)\s*(?:→|->|↔|<->)", ty_text) or re.search(
        r"(?:∀|∃)\s+[^,:]+,\s*answer\s*\(", ty_text
    ):
        findings.append(
            Finding(
                rule_id="LSG015",
                layer="L1-static",
                severity=Severity.HIGH,
                sci_dimension=SCIDimension.SEMANTIC,
                sci_category="S-MisplacedAnswerMacro",
                title="Suspicious `answer(...)` placement inside quantifier or implication/biconditional",
                detail=(
                    "In `formal-conjectures` style files, `answer(sorry)` should wrap the top-level "
                    "truth value (`theorem ... : ... ↔ answer(sorry)`), not sit inside a quantifier "
                    "or on the LHS of an implication."
                ),
                evidence=ty_text[:180],
            )
        )

    # LSG016: Declaration depends on `autoImplicit`-introduced variables (potential typo)
    if sig.autoImplicitVars:
        vars_str = ", ".join(sig.autoImplicitVars)
        findings.append(
            Finding(
                rule_id="LSG016",
                layer="L1-static",
                severity=Severity.WARN,
                sci_dimension=SCIDimension.SEMANTIC,
                sci_category="S-AutoImplicitVariable",
                title=f"Declaration uses `autoImplicit`-introduced variable(s): {vars_str}",
                detail=(
                    "Re-elaborating with `set_option autoImplicit false` rejected undeclared "
                    f"identifier(s) ({vars_str}). Lean silently quantifies undeclared names as "
                    "implicit binders, which often hides variable typos or unintended free parameters."
                ),
                evidence=vars_str,
                machine_verified=True,
            )
        )

    return findings
