"""Layer 1: Deterministic static semantic rules mapped to FormalRx SCI taxonomy (0 Token)."""

from __future__ import annotations

import re
from typing import TYPE_CHECKING

from lean_faith.ir import DeclIR, DivSignal, Finding, NatSubSignal, SCIDimension, Severity
from lean_faith.junk_registry import JunkValueRule, evaluate_junk_registry

if TYPE_CHECKING:
    from lean_faith.audit_result import CheckBatch

_COMPILER_TRUST_AXIOMS = frozenset({"Lean.ofReduceBool", "Lean.trustCompiler"})


_TYPED_NAT_INT_LIT_RE = re.compile(r"\(\s*(-?\d+)\s*:\s*(?:Nat|ℕ|Int|ℤ)\s*\)")


def _norm_expr(s: str) -> str:
    s = re.sub(r"\s+", " ", s.strip())
    s = _TYPED_NAT_INT_LIT_RE.sub(r"\1", s)
    while s.startswith("(") and s.endswith(")"):
        # Strip redundant outer parens only if balanced
        depth = 0
        balanced = True
        for i, ch in enumerate(s[:-1]):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i > 0:
                    balanced = False
                    break
        if balanced and depth == 1:
            s = s[1:-1].strip()
        else:
            break
    return s


def _is_nat_sub_syntactically_guarded(site: NatSubSignal) -> bool:
    """Sound syntactic per-site guard check used ONLY when `--no-probes` skips Layer 2.

    Relies on capture-avoiding alpha-renamed `lhsPretty`/`rhsPretty`/`pathConds` from Extract.lean,
    so shadowed inner variables (`a__lf1`) never match outer guards (`b ≤ a`).
    """
    lhs = _norm_expr(site.lhsPretty)
    rhs = _norm_expr(site.rhsPretty)
    if not lhs or not rhs:
        return False
    if rhs == "0" or lhs == rhs:
        return True
    # `(k + c) - r` where literal c >= r (e.g. `(k + 1) - 1`)
    if rhs.isdigit():
        r_val = int(rhs)
        m_add = re.match(r"^.+\+\s*(\d+)$", lhs)
        if m_add and int(m_add.group(1)) >= r_val:
            return True

    le_edges: set[tuple[str, str]] = set()
    for raw_pc in site.pathConds:
        pc = _norm_expr(raw_pc)
        # Direct `rhs ≤ lhs`, `rhs < lhs`, `lhs ≥ rhs`, `lhs > rhs`
        for op, swap in (("≤", False), ("<=", False), ("<", False), ("≥", True), (">=", True), (">", True)):
            pat = rf"^(.+?)\s*{re.escape(op)}\s*(.+)$"
            m = re.match(pat, pc)
            if m:
                a_t = _norm_expr(m.group(1))
                b_t = _norm_expr(m.group(2))
                lo, hi = (b_t, a_t) if swap else (a_t, b_t)
                if lo == rhs and hi == lhs:
                    return True
                le_edges.add((lo, hi))
                # Handle `rhs + k ≤ lhs`
                if rhs.isdigit() is False and lo.startswith(f"{rhs} + ") and hi == lhs:
                    return True
        # Negated strict order from `else` branch: `¬ (lhs < rhs)` or `¬ (rhs > lhs)`
        m_neg = re.match(r"^¬\s*\((.+)\)$", pc)
        if m_neg:
            inner = _norm_expr(m_neg.group(1))
            if inner in (f"{lhs} < {rhs}", f"{rhs} > {lhs}"):
                return True
        # `rhs == 1` guarded by `lhs = _.succ` / `lhs = _ + 1` / `lhs ≠ 0` / `0 < lhs` / `lhs > 0`
        if rhs == "1":
            if pc in (f"{lhs} ≠ 0", f"0 ≠ {lhs}", f"0 < {lhs}", f"{lhs} > 0"):
                return True
            if re.match(rf"^\(?{re.escape(lhs)}\)?\s*=\s*\(?.*(?:\.succ|\+\s*1)\)?$", pc):
                return True

    # 1-hop transitivity: rhs ≤ mid and mid ≤ lhs
    return any(lo == rhs and (mid, lhs) in le_edges for lo, mid in le_edges)


_NAT_INT_DOMAINS = frozenset({"Nat", "ℕ", "Int", "ℤ"})


def _is_div_syntactically_guarded(div: DivSignal, decl: DeclIR) -> bool:
    """Path-sensitive syntactic nonzero/positivity guard check for division denominators.

    Uses `div.pathConds` (alpha-renamed in Extract.lean so shadowed variables never capture
    outer guards); falls back to `decl.binders` only when `div.pathConds` and `div.localBinders`
    are both empty (synthetic unit-test DeclIRs).
    """
    denom = _norm_expr(div.denomPretty)
    if not denom:
        return False
    if div.isNonzeroLiteral:
        return True
    # Unconditionally positive Nat expression like `b + 1`, `n + 2`, `k.succ`
    dom = div.domainType.strip()
    if dom in ("Nat", "ℕ"):
        if re.match(r"^.+\+\s*[1-9]\d*$", denom) or re.match(r"^[1-9]\d*\s*\+\s*.+$", denom):
            return True
        if denom.endswith(".succ") or denom.startswith("Nat.succ "):
            return True

    escaped = re.escape(denom)
    guard_patterns = [
        rf"(?:^|\b){escaped}\s*(?:≠|!=|>|<)\s*0(?:\b|$)",
        rf"(?:^|\b)0\s*(?:<|>|≠|!=)\s*{escaped}(?:\b|$)",
        rf"\b(?:instLTNat\.lt|LT\.lt|Nat\.lt)\s+0\s+{escaped}\b",
        rf"\b(?:GT\.gt)\s+{escaped}\s+0\b",
        rf"\bNe\s+{escaped}\s+0\b",
        rf"\bNe\s+0\s+{escaped}\b",
        rf"\bNot\s*\(\s*Eq\s+{escaped}\s+0\s*\)",
        rf"¬\s*\(\s*{escaped}\s*=\s*0\s*\)",
        rf"¬\s*\(\s*0\s*=\s*{escaped}\s*\)",
        rf"\bNeZero\s+{escaped}\b",
        rf"\bIsUnit\s+{escaped}\b",
        rf"\bPos\b.*\b{escaped}\b",
        rf"^\(?{escaped}\)?\s*=\s*\(?.*(?:\.succ|\+\s*[1-9]\d*)\)?$",
        rf"^(?:[1-9]\d*)\s*(?:≤|<=|<)\s*{escaped}$",
        rf"^{escaped}\s*(?:≥|>=|>)\s*(?:[1-9]\d*)$",
    ]

    if div.pathConds or div.localBinders:
        conds = [_norm_expr(pc) for pc in div.pathConds]
        # Also include named Prop binders from localBinders
        for lb in div.localBinders:
            if lb.isProp:
                conds.append(_norm_expr(lb.prettyType))
    else:
        conds = [_norm_expr(b.prettyType) for b in decl.binders if b.isProp]

    # Check direct guard patterns and 1-hop positivity transitivity (`0 < c` and `c ≤ denom`)
    pos_vars: set[str] = set()
    le_edges: list[tuple[str, str]] = []
    for t in conds:
        if any(re.search(pat, t) for pat in guard_patterns):
            return True
        m_pos1 = re.match(r"^0\s*<\s*(.+)$", t)
        m_pos2 = re.match(r"^(.+?)\s*>\s*0$", t)
        m_ge1 = re.match(r"^([1-9]\d*)\s*(?:≤|<=)\s*(.+)$", t)
        m_ge2 = re.match(r"^(.+?)\s*(?:≥|>=)\s*([1-9]\d*)$", t)
        if m_pos1:
            pos_vars.add(_norm_expr(m_pos1.group(1)))
        elif m_pos2:
            pos_vars.add(_norm_expr(m_pos2.group(1)))
        elif m_ge1:
            pos_vars.add(_norm_expr(m_ge1.group(2)))
        elif m_ge2:
            pos_vars.add(_norm_expr(m_ge2.group(1)))
        for op, swap in (("≤", False), ("<=", False), ("<", False), ("≥", True), (">=", True), (">", True)):
            m_rel = re.match(rf"^(.+?)\s*{re.escape(op)}\s*(.+)$", t)
            if m_rel:
                a_t = _norm_expr(m_rel.group(1))
                b_t = _norm_expr(m_rel.group(2))
                lo, hi = (b_t, a_t) if swap else (a_t, b_t)
                le_edges.append((lo, hi))
    if denom in pos_vars:
        return True
    return any(lo in pos_vars and hi == denom for lo, hi in le_edges)


def _has_denom_guard(decl: DeclIR, denom_pretty: str) -> bool:
    """Backwards-compatible helper checking whether `denom_pretty` is guarded in `decl`."""
    return _is_div_syntactically_guarded(
        DivSignal(
            domainType="",
            denomPretty=denom_pretty,
            isNonzeroLiteral=False,
            exprPretty=denom_pretty,
        ),
        decl,
    )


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
                if site.fromLocalDef:
                    continue
                if _is_nat_sub_syntactically_guarded(site):
                    continue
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
    # When Layer 2 probes run (`defer_nat_sub_to_probes=True`), Nat/Int division sites with
    # local context are verified per-site in Layer 2 via `omega`/`simp_all`; non-Nat/Int domains
    # (Real, Rat, Complex, generic) and `--no-probes` runs use path-sensitive syntactic checks.
    unguarded_divs = [
        d
        for d in sig.divExprs
        if not d.fromLocalDef
        and not d.isNonzeroLiteral
        and not (
            defer_nat_sub_to_probes
            and d.domainType.strip() in _NAT_INT_DOMAINS
        )
        and not _is_div_syntactically_guarded(d, decl)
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


# Verifiable program, option, config, and diff facts (contract v2 ?3).
OBSERVED_STATIC_RULES = frozenset(
    {
        "LSG009",
        "LSG010",
        "LSG016",
        "LSG017",
        "LSG018",
        "LSG019",
        "LSG020",
        "LSG208",
        "LSG209",
        "LSG210",
    }
)


def static_findings_to_check_batch(
    *,
    check_id: str,
    target_id: str,
    findings: list[Finding],
    context_digest: str,
    required: bool = True,
    check_kind: str = "static.rules",
    rule_version: str = "1.0",
    elapsed_ms: int = 0,
) -> CheckBatch:
    """Adapt Layer 1 static findings into a Protocol 2.0 :class:`CheckBatch`.

    Separates verifiable program facts (``OBSERVED_FACT`` + ``observed``) from
    heuristic risk rules (``RISK`` + ``unverified``) without changing rule logic.
    """
    from lean_faith.audit_result import (
        CheckBatch,
        CheckLayer,
        CheckRun,
        CheckStatus,
        Claim,
        ClaimKind,
        Evidence,
        EvidenceKind,
        ExecutionSource,
        FindingV2,
        ObservationDetail,
        VerificationStatus,
        canonical_digest,
    )

    ev_list: list[Evidence] = []
    fnd_list: list[FindingV2] = []
    ev_ids: list[str] = []

    for idx, f in enumerate(findings):
        rid = f.rule_id.upper()
        is_observed = rid in OBSERVED_STATIC_RULES and f.machine_verified
        claim_kind = ClaimKind.OBSERVED_FACT if is_observed else ClaimKind.RISK
        verif = VerificationStatus.OBSERVED if is_observed else VerificationStatus.UNVERIFIED
        eid = f"ev_{check_id}_{idx}"
        fid = f"fnd_{check_id}_{idx}"
        stmt = (f.evidence or f.title).strip() or f.rule_id
        input_digest = canonical_digest(
            {"rule_id": rid, "target_id": target_id, "evidence": f.evidence or "", "title": f.title},
            namespace="static_obs",
        )
        ev_list.append(
            Evidence(
                id=eid,
                check_id=check_id,
                target_ids=[target_id],
                kind=EvidenceKind.RULE,
                claim=Claim(
                    kind=claim_kind,
                    statement=stmt,
                    subject_ids=[target_id],
                ),
                context_digest=context_digest,
                verification=verif,
                detail=ObservationDetail(
                    predicate=rid,
                    version=rule_version,
                    location=None,
                    input_digest=input_digest,
                ),
            )
        )
        ev_ids.append(eid)
        fnd_list.append(
            FindingV2(
                finding_id=fid,
                check_id=check_id,
                target_ids=[target_id],
                rule_id=f.rule_id,
                sci_dimension=f.sci_dimension,
                sci_category=f.sci_category,
                layer=CheckLayer.L1_STATIC,
                claim_kind=claim_kind,
                evidence_ids=[eid],
                severity=f.severity,
                title=f.title,
                detail=f.detail + (f" [evidence: {f.evidence}]" if f.evidence else ""),
                location=None,
            )
        )

    check = CheckRun(
        check_id=check_id,
        check_kind=check_kind,
        target_ids=[target_id],
        layer=CheckLayer.L1_STATIC,
        required=required,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        elapsed_ms=max(0, int(elapsed_ms)),
        attempts=1,
        evidence_ids=ev_ids,
    )
    return CheckBatch(checks=[check], evidence=ev_list, findings=fnd_list)
