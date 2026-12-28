"""Declarative Guard-Aware Junk-Value Registry loader & evaluator (P1.2).

Loads built-in Mathlib 4 / Lean 4 junk-value rules from `junk_registry.toml` and merges
any user-defined `[[junk_values]]` rules from `lean-faith.toml` with zero Mathlib build dependency.
"""

from __future__ import annotations

import re
import tomllib
from dataclasses import dataclass
from functools import lru_cache
from importlib import resources
from typing import Any

from lean_faith.ir import DeclIR, Finding, SCIDimension, Severity

_COMPLETE_LATTICE_HINTS = ("ENNReal", "ℝ≥0∞", "EReal", "WithTop", "WithBot")


@dataclass(frozen=True)
class JunkValueRule:
    id: str
    rule_id: str
    severity: Severity
    sci_dimension: SCIDimension
    sci_category: str
    constants: tuple[str, ...]
    guard_constants: tuple[str, ...] = ()
    guard_patterns: tuple[str, ...] = ()
    complete_lattice_exempt: bool = False
    title: str = ""
    detail: str = ""


def parse_junk_rule_dict(raw: dict[str, Any]) -> JunkValueRule | None:
    """Parse a single TOML table into a `JunkValueRule` (tolerates partial user entries)."""
    constants = tuple(str(c).strip() for c in (raw.get("constants") or []) if str(c).strip())
    if not constants:
        return None
    try:
        sev = Severity(str(raw.get("severity", "warn")).lower())
    except ValueError:
        sev = Severity.WARN
    try:
        dim = SCIDimension(str(raw.get("sci_dimension", "I")).upper())
    except ValueError:
        dim = SCIDimension.IMPLEMENTATION
    return JunkValueRule(
        id=str(raw.get("id") or constants[0]),
        rule_id=str(raw.get("rule_id") or "LSG007").upper(),
        severity=sev,
        sci_dimension=dim,
        sci_category=str(raw.get("sci_category") or "I-JunkValueTrap"),
        constants=constants,
        guard_constants=tuple(str(g).strip() for g in (raw.get("guard_constants") or []) if str(g).strip()),
        guard_patterns=tuple(str(p) for p in (raw.get("guard_patterns") or []) if str(p)),
        complete_lattice_exempt=bool(raw.get("complete_lattice_exempt", False)),
        title=str(raw.get("title") or f"Unguarded junk-value operator ({', '.join(constants[:2])})"),
        detail=str(
            raw.get("detail")
            or "Operator returns a totalised junk default outside its classical domain; add a guard premise."
        ),
    )


@lru_cache(maxsize=1)
def load_builtin_junk_registry() -> tuple[JunkValueRule, ...]:
    """Load the bundled `junk_registry.toml` rules once."""
    toml_file = resources.files("lean_faith").joinpath("junk_registry.toml")
    data = tomllib.loads(toml_file.read_text(encoding="utf-8"))
    rules: list[JunkValueRule] = []
    for entry in data.get("entry") or []:
        if isinstance(entry, dict):
            parsed = parse_junk_rule_dict(entry)
            if parsed is not None:
                rules.append(parsed)
    return tuple(rules)


def _match_constants(target_consts: tuple[str, ...], used_consts: set[str], fallback_text: str) -> list[str]:
    """Match rule constants against exact/suffix kernel `usedConstants`, with fallback to AST labels."""
    hits: list[str] = []
    for want in target_consts:
        if want in used_consts:
            hits.append(want)
            continue
        # Match qualified suffix when rule specifies short name (e.g. `sSup` matches `SupSet.sSup`)
        suffix = "." + want
        matched_qual = [u for u in used_consts if u.endswith(suffix)]
        if matched_qual:
            hits.append(matched_qual[0])
            continue
        if "." in want and want in fallback_text:
            hits.append(want)
    return hits


def _has_rule_guard(rule: JunkValueRule, decl: DeclIR) -> bool:
    """Check whether any `Prop` premise satisfies `rule.guard_constants` or `rule.guard_patterns`."""
    prem_consts = set(decl.astSignals.premiseConstants)
    for gc in rule.guard_constants:
        if gc in prem_consts or any(pc.endswith("." + gc) for pc in prem_consts):
            return True

    prop_texts = [b.prettyType for b in decl.binders if b.isProp]
    if not prop_texts:
        return False
    combined_props = "\n".join(prop_texts)
    for pat in rule.guard_patterns:
        if re.search(pat, combined_props):
            return True
    # Also check legacy AST signal flags for synthetic DeclIR objects in unit tests
    return bool(rule.rule_id == "LSG003" and decl.astSignals.hasSupBoundHyp)


def evaluate_junk_registry(
    decl: DeclIR,
    custom_rules: list[JunkValueRule] | tuple[JunkValueRule, ...] = (),
) -> list[Finding]:
    """Evaluate built-in + user-configured Guard-Aware Junk-Value rules over `decl`."""
    all_rules = [*load_builtin_junk_registry(), *custom_rules]
    sig = decl.astSignals
    used_consts = set(sig.usedConstants)
    # Include legacy AST fields so manually constructed unit-test DeclIRs still trigger cleanly
    used_consts.update(sig.unboundedSupInf)
    used_consts.update(sig.suspiciousCoercions)
    fallback_text = " ".join(sig.suspiciousCoercions + sig.unboundedSupInf)
    is_complete_lattice = any(tok in decl.prettyType for tok in _COMPLETE_LATTICE_HINTS)

    findings: list[Finding] = []
    seen_rule_evidence: set[tuple[str, str]] = set()

    for rule in all_rules:
        if rule.rule_id == "LSG003" and sig.supCheckedInKernel:
            matched = _match_constants(rule.constants, set(sig.unboundedSupInf), " ".join(sig.unboundedSupInf))
        else:
            matched = _match_constants(rule.constants, used_consts, fallback_text)
        if not matched:
            continue
        if _has_rule_guard(rule, decl):
            continue

        sev = (
            Severity.INFO
            if (rule.complete_lattice_exempt and is_complete_lattice)
            else rule.severity
        )
        ev = ", ".join(dict.fromkeys(matched))
        key = (rule.rule_id, ev)
        if key in seen_rule_evidence:
            continue
        seen_rule_evidence.add(key)

        findings.append(
            Finding(
                rule_id=rule.rule_id,
                layer="L1-static",
                severity=sev,
                sci_dimension=rule.sci_dimension,
                sci_category=rule.sci_category,
                title=rule.title,
                detail=rule.detail,
                evidence=ev,
            )
        )

    return findings
