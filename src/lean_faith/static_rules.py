"""Layer 1: Deterministic static semantic rules mapped to FormalRx SCI taxonomy (0 Token)."""

from __future__ import annotations

import re

from lean_faith.ir import DeclIR, Finding, SCIDimension, Severity

_COMPLETE_LATTICE_HINTS = ("ENNReal", "EReal", "WithTop", "WithBot")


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


def _has_nonneg_or_pos_guard(decl: DeclIR) -> bool:
    for b in decl.binders:
        if not b.isProp:
            continue
        t = b.prettyType
        if any(tok in t for tok in ("0 ≤", "0 <", "≥ 0", "> 0", "0 <=")):
            return True
    return False


def _mentions_complete_lattice_domain(decl: DeclIR) -> bool:
    return any(tok in decl.prettyType for tok in _COMPLETE_LATTICE_HINTS)


def evaluate_static_rules(decl: DeclIR) -> list[Finding]:
    """Run Layer 1 deterministic rules LSG001-LSG007 over a DeclarationIR."""
    findings: list[Finding] = []
    sig = decl.astSignals

    # LSG001: Nat truncated subtraction without obvious order guard
    if sig.natSubExprs:
        if not sig.hasNatOrderGuard:
            findings.append(
                Finding(
                    rule_id="LSG001",
                    layer="L1-static",
                    severity=Severity.WARN,
                    sci_dimension=SCIDimension.IMPLEMENTATION,
                    sci_category="I-NatSubTruncation",
                    title="Unguarded Nat truncated subtraction detected",
                    detail=(
                        "Declaration uses natural-number subtraction (`Nat.sub`), which truncates "
                        "to `0` whenever `a < b`, and no `Nat` order/nonzero guard was found in "
                        "the hypotheses. Verify that truncation does not trivialize the claim."
                    ),
                    evidence=", ".join(sig.natSubExprs[:4]),
                )
            )
        else:
            findings.append(
                Finding(
                    rule_id="LSG001",
                    layer="L1-static",
                    severity=Severity.INFO,
                    sci_dimension=SCIDimension.IMPLEMENTATION,
                    sci_category="I-NatSubTruncation",
                    title="Nat subtraction present (order guard detected in premises)",
                    detail=(
                        "Declaration uses `Nat` subtraction alongside a `Nat` order/inequality "
                        "premise; verify that the guard covers every subtraction site."
                    ),
                    evidence=", ".join(sig.natSubExprs[:4]),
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

    # LSG003: Unbounded sSup / iSup / sInf / iInf / tsum
    if sig.unboundedSupInf and not sig.hasSupBoundHyp:
        sev = Severity.INFO if _mentions_complete_lattice_domain(decl) else Severity.HIGH
        findings.append(
            Finding(
                rule_id="LSG003",
                layer="L1-static",
                severity=sev,
                sci_dimension=SCIDimension.CONSTRAINT,
                sci_category="C-MissingBoundedness",
                title="Supremum/infimum/tsum used without boundedness or summability premise",
                detail=(
                    "Operators like `sSup`, `iSup`, `sInf`, `iInf`, and `tsum` return a junk "
                    "default value (`0` on `ℝ`) when unbounded or non-summable. Add `BddAbove`, "
                    "`BddBelow`, `Summable`, or `Finite` premises if intended."
                ),
                evidence=", ".join(sig.unboundedSupInf),
            )
        )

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

    # LSG007: Domain-restricted / truncating coercions without non-negativity guard
    if sig.suspiciousCoercions and not _has_nonneg_or_pos_guard(decl):
        findings.append(
            Finding(
                rule_id="LSG007",
                layer="L1-static",
                severity=Severity.WARN,
                sci_dimension=SCIDimension.IMPLEMENTATION,
                sci_category="I-DomainTruncationCoercion",
                title="Truncating coercion or domain-restricted function without sign guard",
                detail=(
                    "Functions such as `Int.toNat`, `Real.sqrt`, `Real.log`, or `Nat.floor` "
                    "silently clamp negative inputs to `0` in Lean. Confirm the intended domain "
                    "constraint is explicitly stated."
                ),
                evidence=", ".join(sig.suspiciousCoercions),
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

    return findings
