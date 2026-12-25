"""Layer 2: Batched kernel dynamic probes + `.olean` import reuse + `Plausible` counterexamples.

Probes merged into ONE single Lean 4 invocation via `first | <tactics> | sorry` + `#print axioms`:
  - `LSG201`: Not-safe Vacuity Probe (`Premises → False`)
  - `LSG202`: Pre-Proof Falsifiability Probe (`¬ Statement` on `sorry` stubs)
  - `LSG203`: No-Hypothesis Triviality Probe (conclusion holds with ALL `Prop` hyps stripped)
  - `LSG204`: `leanprover-community/plausible` shrunk QuickCheck counterexamples (auto-detected)
  - `LSG205`: Leave-One-Out Premise Ablation Probe (machine-proves individual hypothesis redundancy)
  - `LSG206`: Trap Reachability Probe (machine-proves `Nat.sub` truncation `a < b` or `Div` `b = 0`
              is actually reachable under the theorem's hypotheses — 0% false positives!)
"""

from __future__ import annotations

import itertools
import re
from dataclasses import dataclass
from pathlib import Path

from lean_faith.ir import DeclIR, DynamicProbeSummary, Finding, SCIDimension, Severity
from lean_faith.lean_runner import (
    find_lake_root,
    is_plausible_available,
    resolve_compiled_module_name,
    run_lean_snippet,
)

_PROBE_PREAMBLE = """
set_option maxHeartbeats 50000
set_option maxRecDepth 512
set_option linter.unusedVariables false
"""

_AXIOM_NONE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")
_AXIOM_LIST_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")


@dataclass
class _ProbeSpec:
    probe_name: str
    decl_name: str
    kind: str  # "vacuity" | "falsifiability" | "triviality" | "ablation" | "reachability"
    code_block: str
    meta_label: str = ""


_VALID_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")


def _format_binder(name: str, ty: str, kind: str) -> str:
    clean_name = (
        name
        if name and not name.startswith(("✝", "[")) and _VALID_IDENT_RE.match(name)
        else "_"
    )
    if kind == "implicit":
        return f"{{{clean_name} : {ty}}}"
    if kind == "strict_implicit":
        return f"⦃{clean_name} : {ty}⦄"
    if kind == "inst_implicit":
        return f"[{ty}]"
    return f"({clean_name} : {ty})"


def _sanitize_ident(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", name)


def _extract_module_open_prefix(decl_name: str) -> str:
    parts = decl_name.split(".")
    if len(parts) <= 1:
        return ""
    ns = ".".join(parts[:-1])
    return f"open {ns} in\n"


def _boundary_values_for_type(ty: str) -> list[str] | None:
    t = ty.strip()
    if t in ("Nat", "ℕ"):
        return ["0", "1", "2"]
    if t in ("Int", "ℤ"):
        return ["0", "1", "(-1)"]
    if t == "Bool":
        return ["false", "true"]
    return None


def _make_vacuity_probe(decl: DeclIR, idx: int) -> _ProbeSpec | None:
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return None
    prop_binders = [b for b in decl.binders if b.isProp and not b.isInstance]
    if not prop_binders:
        return None
    binders_str = " ".join(_format_binder(b.name, b.prettyType, b.binderKind) for b in decl.binders)
    probe_name = f"_lf_vac_{idx}_{_sanitize_ident(decl.declName)}"
    open_prefix = _extract_module_open_prefix(decl.declName)
    block = (
        f"{open_prefix}"
        f"theorem {probe_name} {binders_str} : False := by\n"
        f"  first | contradiction | (exfalso; omega) | (exfalso; simp_all; done) | grind | sorry\n"
        f"#print axioms {probe_name}\n"
    )
    return _ProbeSpec(probe_name=probe_name, decl_name=decl.declName, kind="vacuity", code_block=block)


def _make_falsifiability_probe(decl: DeclIR, idx: int) -> _ProbeSpec | None:
    if not decl.usesSorry:
        return None
    probe_name = f"_lf_neg_{idx}_{_sanitize_ident(decl.declName)}"
    open_prefix = _extract_module_open_prefix(decl.declName)

    lead_choices: list[list[str]] = []
    for b in decl.binders:
        if b.isProp:
            break
        if b.binderKind != "default":
            lead_choices = []
            break
        vals = _boundary_values_for_type(b.prettyType)
        if vals is None:
            lead_choices = []
            break
        lead_choices.append(vals)

    branches: list[str] = []
    if 1 <= len(lead_choices) <= 3:
        combos = list(itertools.product(*lead_choices))[:27]
        combos.sort(key=lambda c: (len(set(c)) == 1, c))
        for combo in combos:
            args_str = " ".join(combo)
            branches.append(f"exact absurd (_lf_h {args_str}) (by first | decide | omega | (simp; done))")

    branches.extend(["omega", "decide", "(simp_all; done)", "grind", "sorry"])
    first_chain = "\n    | ".join(branches)
    block = (
        f"{open_prefix}"
        f"theorem {probe_name} : ¬ ({decl.prettyType}) := by\n"
        f"  intro _lf_h\n"
        f"  first\n"
        f"    | {first_chain}\n"
        f"#print axioms {probe_name}\n"
    )
    return _ProbeSpec(probe_name=probe_name, decl_name=decl.declName, kind="falsifiability", code_block=block)


def _make_triviality_probe(decl: DeclIR, idx: int) -> _ProbeSpec | None:
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return None
    prop_binders = [b for b in decl.binders if b.isProp and not b.isInstance]
    if not prop_binders:
        return None
    non_prop_binders = [b for b in decl.binders if not b.isProp or b.isInstance]
    binders_str = " ".join(_format_binder(b.name, b.prettyType, b.binderKind) for b in non_prop_binders)
    probe_name = f"_lf_triv_{idx}_{_sanitize_ident(decl.declName)}"
    open_prefix = _extract_module_open_prefix(decl.declName)
    block = (
        f"{open_prefix}"
        f"theorem {probe_name} {binders_str} : {decl.conclusionPretty} := by\n"
        f"  first | rfl | trivial | (simp; done) | omega | decide | sorry\n"
        f"#print axioms {probe_name}\n"
    )
    return _ProbeSpec(probe_name=probe_name, decl_name=decl.declName, kind="triviality", code_block=block)


def _make_ablation_probes(decl: DeclIR, idx: int) -> list[_ProbeSpec]:
    """Leave-one-out premise minimality probes for declarations with 2..6 explicit Prop hypotheses."""
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return []
    prop_indices = [
        i for i, b in enumerate(decl.binders) if b.isProp and not b.isInstance and not b.name.startswith("_")
    ]
    if not (2 <= len(prop_indices) <= 6):
        return []

    open_prefix = _extract_module_open_prefix(decl.declName)
    specs: list[_ProbeSpec] = []
    for drop_pos, drop_i in enumerate(prop_indices):
        dropped = decl.binders[drop_i]
        kept_binders = [b for i, b in enumerate(decl.binders) if i != drop_i]
        binders_str = " ".join(_format_binder(b.name, b.prettyType, b.binderKind) for b in kept_binders)
        probe_name = f"_lf_abl_{idx}_{drop_pos}_{_sanitize_ident(decl.declName)}"
        block = (
            f"{open_prefix}"
            f"theorem {probe_name} {binders_str} : {decl.conclusionPretty} := by\n"
            f"  first | rfl | trivial | (simp; done) | omega | decide | grind | sorry\n"
            f"#print axioms {probe_name}\n"
        )
        specs.append(
            _ProbeSpec(
                probe_name=probe_name,
                decl_name=decl.declName,
                kind="ablation",
                code_block=block,
                meta_label=f"{dropped.name} : {dropped.prettyType}",
            )
        )
    return specs


def _make_reachability_probes(decl: DeclIR, idx: int) -> list[_ProbeSpec]:
    """Prove whether `Nat.sub` truncation (`lhs < rhs`) or `Div` by zero (`denom = 0`) is reachable.

    Tests `∃ x₁ ... xₖ, Premises ∧ TrapCondition` via boundary witnesses.
    Proved without `sorryAx` => 0% false positive mathematical proof that the trap fires in domain!
    """
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return []

    non_prop = [b for b in decl.binders if not b.isProp and not b.isInstance]
    if not (1 <= len(non_prop) <= 3):
        return []
    if any(b.binderKind != "default" or b.name.startswith("✝") or b.name.startswith("_") for b in non_prop):
        return []

    choices: list[list[str]] = []
    for b in non_prop:
        vals = _boundary_values_for_type(b.prettyType)
        if vals is None:
            return []
        choices.append(vals)

    prop_hyps = [b.prettyType for b in decl.binders if b.isProp and not b.isInstance]
    combos = list(itertools.product(*choices))[:27]
    combos.sort(key=lambda c: (len(set(c)) == 1, c))

    def _build_exists_probe(probe_name: str, trap_cond: str, label: str) -> _ProbeSpec:
        open_prefix = _extract_module_open_prefix(decl.declName)
        quant = " ".join(f"({b.name} : {b.prettyType})" for b in non_prop)
        conj_parts = [*prop_hyps, trap_cond]
        body_prop = " ∧ ".join(f"({p})" for p in conj_parts)
        branches = []
        for combo in combos:
            witness_tuple = ", ".join(combo)
            branches.append(f"(refine ⟨{witness_tuple}, ?_⟩; first | omega | decide | (simp; done))")
        branches.append("sorry")
        chain = "\n    | ".join(branches)
        block = (
            f"{open_prefix}"
            f"theorem {probe_name} : ∃ {quant}, {body_prop} := by\n"
            f"  first\n"
            f"    | {chain}\n"
            f"#print axioms {probe_name}\n"
        )
        return _ProbeSpec(
            probe_name=probe_name,
            decl_name=decl.declName,
            kind="reachability",
            code_block=block,
            meta_label=label,
        )

    specs: list[_ProbeSpec] = []
    for s_idx, site in enumerate(decl.astSignals.natSubSites[:2]):
        trap = f"({site.lhsPretty}) < ({site.rhsPretty})"
        pname = f"_lf_rsub_{idx}_{s_idx}_{_sanitize_ident(decl.declName)}"
        specs.append(_build_exists_probe(pname, trap, f"Nat.sub truncation reachable: {site.lhsPretty} < {site.rhsPretty}"))

    for d_idx, div in enumerate(decl.astSignals.divExprs[:2]):
        if div.isNonzeroLiteral or div.domainType.strip() not in ("Nat", "ℕ", "Int", "ℤ"):
            continue
        trap = f"({div.denomPretty}) = 0"
        pname = f"_lf_rdiv_{idx}_{d_idx}_{_sanitize_ident(decl.declName)}"
        specs.append(_build_exists_probe(pname, trap, f"Division by zero reachable: {div.denomPretty} = 0 in `{div.exprPretty}`"))

    return specs


def parse_print_axioms_hits(output: str) -> dict[str, bool]:
    """Parse `#print axioms` output into `{probe_name: proved_without_sorry}`."""
    results: dict[str, bool] = {}
    for m in _AXIOM_NONE_RE.finditer(output):
        results[m.group(1)] = True
    for m in _AXIOM_LIST_RE.finditer(output):
        name = m.group(1)
        axioms = [tok.strip() for tok in m.group(2).split(",") if tok.strip()]
        results[name] = "sorryAx" not in axioms
    return results


def parse_plausible_counterexample(output: str) -> str | None:
    """Extract a shrunk counterexample from `plausible` tactic output, if present."""
    marker = "Found a counter-example!"
    idx = output.find(marker)
    if idx == -1:
        return None
    tail = output[idx:].splitlines()
    captured = [tail[0].strip()]
    for line in tail[1:12]:
        s = line.strip()
        if not s:
            if len(captured) > 1:
                break
            continue
        if ":=" in s or s.startswith("issue:") or s.startswith("guard:"):
            captured.append(s)
        elif s.startswith("error:") or s.startswith("warning:") or len(captured) > 1:
            break
    return " | ".join(captured)


def _prepend_import(header_code: str, import_line: str) -> str:
    if import_line in header_code:
        return header_code
    return f"{import_line}\n{header_code}"


def _run_plausible_probe(
    context_code: str,
    decl: DeclIR,
    cwd: Path,
    lake_root: Path | None,
    timeout_s: float,
) -> tuple[str | None, int]:
    """Invoke `leanprover-community/plausible` on a `sorry`-stubbed declaration."""
    open_prefix = _extract_module_open_prefix(decl.declName)
    probe_name = f"_lf_plausible_{_sanitize_ident(decl.declName)}"
    snippet = (
        f"{_prepend_import(context_code, 'import Plausible')}\n"
        f"{_PROBE_PREAMBLE}\n"
        f"{open_prefix}"
        f"private theorem {probe_name} : {decl.prettyType} := by\n"
        f"  plausible\n"
    )
    res = run_lean_snippet(snippet, cwd=cwd, lake_root=lake_root, timeout_s=timeout_s)
    combined = f"{res.stdout}\n{res.stderr}"
    return parse_plausible_counterexample(combined), res.elapsed_ms


def run_dynamic_probes_batch(
    file_path: Path,
    decls: list[DeclIR],
    timeout_s: float = 15.0,
    enable_plausible: bool = True,
) -> dict[str, tuple[DynamicProbeSummary, list[Finding]]]:
    """Run all Layer 2 dynamic probes for ALL declarations in `file_path` in ONE Lean invocation."""
    target = file_path.resolve()
    lake_root = find_lake_root(target)
    compiled_mod = resolve_compiled_module_name(target, lake_root)
    used_olean = compiled_mod is not None

    if used_olean and compiled_mod is not None:
        context_code = f"import {compiled_mod}\n"
    else:
        context_code = target.read_text(encoding="utf-8", errors="replace").rstrip() + "\n\n"

    summaries: dict[str, DynamicProbeSummary] = {}
    findings_map: dict[str, list[Finding]] = {}
    specs: list[_ProbeSpec] = []

    for idx, decl in enumerate(decls):
        s = DynamicProbeSummary(ran=True, batched=True, used_olean_import=used_olean)
        if decl.conclusionIsFalse or decl.conclusionIsNot:
            s.notes.append("vacuity_skipped_negation_or_false_conclusion")
        summaries[decl.declName] = s
        findings_map[decl.declName] = []

        vac = _make_vacuity_probe(decl, idx)
        if vac is not None:
            s.vacuity_checked = True
            specs.append(vac)

        neg = _make_falsifiability_probe(decl, idx)
        if neg is not None:
            s.falsifiability_checked = True
            specs.append(neg)

        triv = _make_triviality_probe(decl, idx)
        if triv is not None:
            s.triviality_checked = True
            specs.append(triv)

        abls = _make_ablation_probes(decl, idx)
        if abls:
            s.ablation_checked = True
            specs.extend(abls)

        reaches = _make_reachability_probes(decl, idx)
        if reaches:
            s.reachability_checked = True
            specs.extend(reaches)

    if specs:
        batch_code = (
            f"{context_code}\n"
            f"{_PROBE_PREAMBLE}\n"
            "namespace _LeanFaithBatchProbes\n\n"
            + "\n".join(p.code_block for p in specs)
            + "\nend _LeanFaithBatchProbes\n"
        )
        batch_timeout = min(max(timeout_s, 10.0 + 2.5 * len(specs)), 65.0)
        res = run_lean_snippet(
            batch_code, cwd=target.parent, lake_root=lake_root, timeout_s=batch_timeout
        )
        hits = parse_print_axioms_hits(f"{res.stdout}\n{res.stderr}")
        per_decl_ms = res.elapsed_ms // max(len(decls), 1)
        for s in summaries.values():
            s.elapsed_ms = per_decl_ms
            if res.timed_out:
                s.notes.append("batch_probe_timeout")

        by_decl_simple: dict[str, dict[str, bool]] = {d.declName: {} for d in decls}
        by_decl_ablation: dict[str, list[str]] = {d.declName: [] for d in decls}
        by_decl_reach: dict[str, list[str]] = {d.declName: [] for d in decls}

        for spec in specs:
            full_name = f"_LeanFaithBatchProbes.{spec.probe_name}"
            proved = hits.get(full_name, hits.get(spec.probe_name, False))
            if spec.kind == "ablation":
                if proved:
                    by_decl_ablation[spec.decl_name].append(spec.meta_label)
            elif spec.kind == "reachability":
                if proved:
                    by_decl_reach[spec.decl_name].append(spec.meta_label)
            else:
                by_decl_simple[spec.decl_name][spec.kind] = proved

        for decl in decls:
            dname = decl.declName
            s = summaries[dname]
            f_list = findings_map[dname]
            outcomes = by_decl_simple[dname]

            if outcomes.get("vacuity"):
                s.premises_contradictory = True
                f_list.append(
                    Finding(
                        rule_id="LSG201",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.CONSTRAINT,
                        sci_category="C-VacuousPremises",
                        title="Vacuous theorem: hypotheses derive False in Lean kernel",
                        detail=(
                            "Lean 4 automatically proved `False` from the theorem's hypotheses alone "
                            "(using `contradiction`/`omega`/`simp_all`/`grind`). Any conclusion holds "
                            "vacuously under these premises."
                        ),
                        evidence=f"Kernel vacuity probe succeeded in {res.elapsed_ms} ms (batched)",
                        machine_verified=True,
                    )
                )
            elif outcomes.get("falsifiability"):
                s.negation_provable = True
                f_list.append(
                    Finding(
                        rule_id="LSG202",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-ProvablyFalseStatement",
                        title="False statement: negation proved by Lean kernel before proof search",
                        detail=(
                            "Lean 4 proved `¬ (statement)` directly for this `sorry`-stubbed "
                            "declaration. The formalization is mathematically false (missing "
                            "hypothesis, wrong bound, or flipped quantifier)."
                        ),
                        evidence=f"Kernel negation probe succeeded in {res.elapsed_ms} ms (batched)",
                        machine_verified=True,
                    )
                )
            elif outcomes.get("triviality"):
                s.conclusion_trivial_without_hyps = True
                f_list.append(
                    Finding(
                        rule_id="LSG203",
                        layer="L2-probe",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.CONSTRAINT,
                        sci_category="C-TrivialConclusionWithoutHyps",
                        title="Conclusion holds trivially even after stripping all Prop hypotheses",
                        detail=(
                            "After removing every `Prop` hypothesis from the theorem signature, "
                            "Lean 4 proved the conclusion automatically (`rfl`/`simp`/`omega`/"
                            "`decide`). Check for totalisation degeneration or a tautological goal."
                        ),
                        evidence=f"No-hypothesis probe succeeded in {res.elapsed_ms} ms (batched)",
                        machine_verified=True,
                    )
                )
            elif by_decl_ablation[dname]:
                s.redundant_hypotheses = by_decl_ablation[dname]
                f_list.append(
                    Finding(
                        rule_id="LSG205",
                        layer="L2-probe",
                        severity=Severity.WARN,
                        sci_dimension=SCIDimension.CONSTRAINT,
                        sci_category="C-RedundantHypothesis",
                        title="Premise ablation proved one or more hypotheses are mathematically redundant",
                        detail=(
                            "Removing individual `Prop` hypothesis/hypotheses still left the "
                            "conclusion automatically provable by Lean 4. Check for decoy, overly "
                            "strong, or misstated constraints."
                        ),
                        evidence="; ".join(by_decl_ablation[dname]),
                        machine_verified=True,
                    )
                )

            if by_decl_reach[dname] and not s.premises_contradictory:
                s.reachable_traps = by_decl_reach[dname]
                f_list.append(
                    Finding(
                        rule_id="LSG206",
                        layer="L2-probe",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.IMPLEMENTATION,
                        sci_category="I-ReachableTotalisationTrap",
                        title="Lean kernel proved a totalisation trap is reachable under the hypotheses",
                        detail=(
                            "Constructed a machine-checked existential witness satisfying all "
                            "theorem premises where `Nat.sub` truncates (`a < b`) or division "
                            "hits `0` (`denom = 0`)."
                        ),
                        evidence="; ".join(by_decl_reach[dname]),
                        machine_verified=True,
                    )
                )

    # Optional Plausible QuickCheck counterexample pass for unfalsified `sorry` declarations
    plausible_ok = enable_plausible and is_plausible_available(str(lake_root) if lake_root else None)
    if plausible_ok:
        for decl in decls:
            s = summaries[decl.declName]
            if not decl.usesSorry or s.premises_contradictory or s.negation_provable:
                continue
            s.plausible_checked = True
            ce, ce_ms = _run_plausible_probe(
                context_code=context_code,
                decl=decl,
                cwd=target.parent,
                lake_root=lake_root,
                timeout_s=timeout_s,
            )
            s.elapsed_ms += ce_ms
            if ce:
                s.plausible_counterexample = ce
                findings_map[decl.declName].append(
                    Finding(
                        rule_id="LSG204",
                        layer="L2-probe",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-PlausibleCounterexample",
                        title="Plausible found a concrete counterexample before proof search",
                        detail=(
                            "The `plausible` property-testing tactic falsified this `sorry`-stubbed "
                            "declaration and shrank a concrete counterexample."
                        ),
                        evidence=ce,
                        machine_verified=False,
                    )
                )

    return {d.declName: (summaries[d.declName], findings_map[d.declName]) for d in decls}


def run_dynamic_probes(
    file_path: Path,
    decl: DeclIR,
    timeout_s: float = 15.0,
    enable_plausible: bool = True,
) -> tuple[DynamicProbeSummary, list[Finding]]:
    """Run Layer 2 kernel probes for a single declaration (delegates to batched engine)."""
    res = run_dynamic_probes_batch(
        file_path=file_path,
        decls=[decl],
        timeout_s=timeout_s,
        enable_plausible=enable_plausible,
    )
    return res[decl.declName]
