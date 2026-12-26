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
import shutil
import time
from dataclasses import dataclass
from pathlib import Path

from lean_faith.ir import DeclIR, DynamicProbeSummary, Finding, SCIDimension, Severity
from lean_faith.lean_runner import (
    compile_temp_olean,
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
_LEAN_ERROR_LINE_RE = re.compile(
    r"^.*?:(\d+):\d+:\s*error(?:\([^)]*\))?:\s*(.*)$",
    re.MULTILINE,
)


def find_lean_error_lines(output: str) -> dict[int, str]:
    """Extract `{line_number: message}` for all Lean `error` diagnostics in stdout/stderr."""
    errs: dict[int, str] = {}
    for m in _LEAN_ERROR_LINE_RE.finditer(output):
        ln = int(m.group(1))
        msg = m.group(2).strip()
        if ln in errs:
            errs[ln] = f"{errs[ln]}; {msg}"
        else:
            errs[ln] = msg
    return errs


@dataclass
class _ProbeSpec:
    probe_name: str
    decl_name: str
    kind: str  # "vacuity" | "falsifiability" | "triviality" | "ablation" | "reachability" | "nat_sub_guard"
    code_block: str
    meta_label: str = ""
    meta_extra: str = ""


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


_NUMERIC_LITERAL_RE = re.compile(r"(?<![A-Za-z0-9_])(-?\d+)(?![A-Za-z0-9_])")


def _extract_numeric_literals(text: str, max_abs: int = 10**9) -> list[int]:
    """Extract deterministic unique integer literals appearing in premises/conclusion."""
    seen: set[int] = set()
    out: list[int] = []
    for m in _NUMERIC_LITERAL_RE.finditer(text):
        try:
            val = int(m.group(1))
        except ValueError:
            continue
        if abs(val) > max_abs or val in seen:
            continue
        seen.add(val)
        out.append(val)
    return out


def _format_int_literal(val: int) -> str:
    return f"({val})" if val < 0 else str(val)


def _boundary_values_for_type(
    ty: str,
    literals: list[int] | None = None,
    max_values: int = 27,
) -> list[str] | None:
    t = ty.strip()
    if t in ("Nat", "ℕ"):
        vals: list[str] = ["0", "1"]
        seen = set(vals)
        for c in literals or ():
            for cand in (c, c + 1, c - 1):
                if cand < 0:
                    continue
                s = str(cand)
                if s not in seen:
                    seen.add(s)
                    vals.append(s)
        if "2" not in seen:
            vals.append("2")
        return vals[:max_values]
    if t in ("Int", "ℤ"):
        vals = ["0", "1", "(-1)"]
        seen = set(vals)
        for c in literals or ():
            for cand in (c, c + 1, c - 1):
                s = _format_int_literal(cand)
                if s not in seen:
                    seen.add(s)
                    vals.append(s)
        return vals[:max_values]
    if t == "Bool":
        return ["false", "true"]
    return None


def _select_boundary_combos(
    choices: list[list[str]],
    max_combos: int = 27,
) -> list[tuple[str, ...]]:
    """Deterministically select up to `max_combos` boundary tuples, prioritizing 0 and 1 first."""
    if not choices:
        return []
    k = len(choices)
    if k == 1:
        return [(v,) for v in choices[0][:max_combos]]
    per_axis = 6 if k == 2 else 4
    trimmed = [axis[:per_axis] for axis in choices]
    index_tuples = list(itertools.product(*(range(len(axis)) for axis in trimmed)))
    index_tuples.sort(key=lambda idxs: (max(idxs), sum(idxs), idxs))
    return [
        tuple(trimmed[dim][i] for dim, i in enumerate(idxs))
        for idxs in index_tuples[:max_combos]
    ]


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

    literals = _extract_numeric_literals(decl.prettyType)
    slot_kinds: list[str] = []  # "val" | "prop"
    val_choices: list[list[str]] = []
    supported = True
    for b in decl.binders:
        if b.binderKind in ("implicit", "strict_implicit", "inst_implicit") or b.isInstance:
            continue
        if b.isProp:
            slot_kinds.append("prop")
            continue
        vals = _boundary_values_for_type(b.prettyType, literals=literals)
        if vals is None:
            supported = False
            break
        slot_kinds.append("val")
        val_choices.append(vals)

    prop_slots = slot_kinds.count("prop")
    branches: list[str] = []
    if supported and 1 <= len(val_choices) <= 3 and prop_slots <= 4:
        combos = _select_boundary_combos(val_choices, max_combos=27)
        for combo in combos:
            it_val = iter(combo)
            call_args = [next(it_val) if sk == "val" else "?_" for sk in slot_kinds]
            args_str = " ".join(call_args)
            branches.append(
                f"(refine absurd (_lf_h {args_str}) ?_ <;> first | decide | omega | (simp; done))"
            )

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


def _make_nat_sub_guard_probes(decl: DeclIR, idx: int) -> list[_ProbeSpec]:
    """Generate per-site `b ≤ a` guard proof obligations with path-sensitive context."""
    if not decl.astSignals.natSubSites:
        return []

    open_prefix = _extract_module_open_prefix(decl.declName)
    fallback_binders = [b for b in decl.binders if not b.isProp or b.isInstance]
    fallback_conds = [b.prettyType for b in decl.binders if b.isProp and not b.isInstance]
    specs: list[_ProbeSpec] = []

    for s_idx, site in enumerate(decl.astSignals.natSubSites):
        site_binders = site.localBinders if site.localBinders else fallback_binders
        site_conds = site.pathConds if (site.pathConds or site.localBinders) else fallback_conds
        binder_strs = [
            _format_binder(b.name, b.prettyType, b.binderKind)
            for b in site_binders
        ]
        pc_strs = [f"(_lf_pc_{k} : {pc})" for k, pc in enumerate(site_conds)]
        all_binders = " ".join(binder_strs + pc_strs)
        pname = f"_lf_nsub_{idx}_{s_idx}_{_sanitize_ident(decl.declName)}"
        goal = f"({site.rhsPretty}) ≤ ({site.lhsPretty})"
        block = (
            f"{open_prefix}"
            f"theorem {pname} {all_binders} : {goal} := by\n"
            f"  first | omega | assumption | (simp_all; done) | (simp_all; omega) | sorry\n"
            f"#print axioms {pname}\n"
        )
        specs.append(
            _ProbeSpec(
                probe_name=pname,
                decl_name=decl.declName,
                kind="nat_sub_guard",
                code_block=block,
                meta_label=site.exprPretty,
                meta_extra=f"{site.rhsPretty} ≤ {site.lhsPretty}",
            )
        )
    return specs


def _make_reachability_probes(decl: DeclIR, idx: int) -> list[_ProbeSpec]:
    """Prove whether `Nat.sub` truncation (`lhs < rhs`) or `Div` by zero (`denom = 0`) is reachable.

    Tests `∃ x₁ ... xₖ, Premises ∧ PathConds ∧ TrapCondition` via boundary witnesses.
    Proved without `sorryAx` => 0% false positive mathematical proof that the trap fires in domain!
    """
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return []

    prop_hyps = [b.prettyType for b in decl.binders if b.isProp and not b.isInstance]

    def _build_exists_probe(
        probe_name: str,
        quant_binders: list,
        conds: list[str],
        trap_cond: str,
        label: str,
    ) -> _ProbeSpec | None:
        if not (1 <= len(quant_binders) <= 3):
            return None
        if any(
            b.binderKind != "default" or b.name.startswith("✝") or b.name.startswith("_")
            for b in quant_binders
        ):
            return None
        choices: list[list[str]] = []
        for b in quant_binders:
            vals = _boundary_values_for_type(b.prettyType)
            if vals is None:
                return None
            choices.append(vals)
        combos = list(itertools.product(*choices))[:27]
        combos.sort(key=lambda c: (len(set(c)) == 1, c))

        open_prefix = _extract_module_open_prefix(decl.declName)
        quant = " ".join(f"({b.name} : {b.prettyType})" for b in quant_binders)
        conj_parts = [*conds, trap_cond]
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

    non_prop = [b for b in decl.binders if not b.isProp and not b.isInstance]
    specs: list[_ProbeSpec] = []
    for s_idx, site in enumerate(decl.astSignals.natSubSites[:4]):
        if site.fromLocalDef:
            continue
        site_quant = (
            [b for b in site.localBinders if not b.isProp and not b.isInstance]
            if site.localBinders
            else non_prop
        )
        site_conds = list(dict.fromkeys([*prop_hyps, *site.pathConds]))
        trap = f"({site.lhsPretty}) < ({site.rhsPretty})"
        pname = f"_lf_rsub_{idx}_{s_idx}_{_sanitize_ident(decl.declName)}"
        sp = _build_exists_probe(
            pname,
            site_quant,
            site_conds,
            trap,
            f"Nat.sub truncation reachable: {site.lhsPretty} < {site.rhsPretty}",
        )
        if sp is not None:
            specs.append(sp)

    for d_idx, div in enumerate(decl.astSignals.divExprs[:2]):
        if div.isNonzeroLiteral or div.domainType.strip() not in ("Nat", "ℕ", "Int", "ℤ"):
            continue
        trap = f"({div.denomPretty}) = 0"
        pname = f"_lf_rdiv_{idx}_{d_idx}_{_sanitize_ident(decl.declName)}"
        sp = _build_exists_probe(
            pname,
            non_prop,
            prop_hyps,
            trap,
            f"Division by zero reachable: {div.denomPretty} = 0 in `{div.exprPretty}`",
        )
        if sp is not None:
            specs.append(sp)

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
    extra_lean_path: Path | None = None,
) -> tuple[str | None, int, str | None]:
    """Invoke `leanprover-community/plausible` on a `sorry`-stubbed declaration.

    Returns `(counterexample, elapsed_ms, incomplete_reason)`.
    """
    open_prefix = _extract_module_open_prefix(decl.declName)
    probe_name = f"_lf_plausible_{_sanitize_ident(decl.declName)}"
    snippet = (
        f"{_prepend_import(context_code, 'import Plausible')}\n"
        f"{_PROBE_PREAMBLE}\n"
        f"{open_prefix}"
        f"private theorem {probe_name} : {decl.prettyType} := by\n"
        f"  plausible\n"
    )
    res = run_lean_snippet(
        snippet,
        cwd=cwd,
        lake_root=lake_root,
        timeout_s=timeout_s,
        extra_lean_path=extra_lean_path,
    )
    combined = f"{res.stdout}\n{res.stderr}"
    ce = parse_plausible_counterexample(combined)
    incomplete_reason: str | None = None
    if res.timed_out:
        incomplete_reason = "plausible_timeout"
    elif ce is None and res.returncode != 0:
        low = combined.lower()
        if "unknown identifier" in low or "unknown module" in low or "heartbeat" in low:
            incomplete_reason = "plausible_elaboration_or_heartbeat_error"
    return ce, res.elapsed_ms, incomplete_reason


def _probe_display_label(spec: _ProbeSpec) -> str:
    if spec.meta_label:
        return f"{spec.kind}({spec.meta_label})"
    return spec.kind


def _assemble_probe_chunk(
    context_code: str,
    chunk_specs: list[_ProbeSpec],
) -> tuple[str, int, dict[str, tuple[int, int]]]:
    """Build a Lean snippet for `chunk_specs` and return `(code, header_end_line, line_spans)`."""
    header = (
        f"{context_code}\n"
        f"{_PROBE_PREAMBLE}\n"
        "namespace _LeanFaithBatchProbes\n\n"
    )
    header_end_line = header.count("\n")
    cur_line = header_end_line + 1
    parts = [header]
    line_spans: dict[str, tuple[int, int]] = {}
    for spec in chunk_specs:
        block = spec.code_block
        if not block.endswith("\n"):
            block += "\n"
        n_lines = block.count("\n")
        line_spans[spec.probe_name] = (cur_line, cur_line + max(n_lines - 1, 0))
        parts.append(block + "\n")
        cur_line += n_lines + 1
    parts.append("end _LeanFaithBatchProbes\n")
    return "".join(parts), header_end_line, line_spans


def run_dynamic_probes_batch(
    file_path: Path,
    decls: list[DeclIR],
    timeout_s: float = 15.0,
    enable_plausible: bool = True,
    chunk_size: int = 20,
    total_timeout_s: float = 180.0,
) -> dict[str, tuple[DynamicProbeSummary, list[Finding]]]:
    """Run all Layer 2 dynamic probes in declaration chunks with bisection on timeout.

    Core guarantee: a probe is considered COMPLETE only if Lean outputs `#print axioms`
    for it AND no `error` diagnostic (elaboration failure or `maxHeartbeats` exhaustion)
    falls within its line span. Timed-out chunks harvest partial output and bisect
    remaining probes down to singletons within `total_timeout_s`; any unfinished probe
    is marked `probe_status = "incomplete"` and NEVER silently treated as PASS.
    """
    target = file_path.resolve()
    lake_root = find_lake_root(target)
    compiled_mod = resolve_compiled_module_name(target, lake_root)
    used_olean = compiled_mod is not None
    effective_chunk_size = max(1, chunk_size)

    temp_olean_dir: Path | None = None
    if used_olean and compiled_mod is not None:
        context_code = f"import {compiled_mod}\n"
    else:
        if len(decls) > effective_chunk_size:
            compiled = compile_temp_olean(
                target,
                lake_root=lake_root,
                timeout_s=min(60.0, max(15.0, total_timeout_s * 0.35)),
            )
            if compiled is not None:
                temp_olean_dir, temp_mod = compiled
                context_code = f"import {temp_mod}\n"
                used_olean = True
            else:
                context_code = target.read_text(encoding="utf-8", errors="replace").rstrip() + "\n\n"
        else:
            context_code = target.read_text(encoding="utf-8", errors="replace").rstrip() + "\n\n"

    try:
        summaries: dict[str, DynamicProbeSummary] = {}
        findings_map: dict[str, list[Finding]] = {}
        specs_by_decl: dict[str, list[_ProbeSpec]] = {}

        for idx, decl in enumerate(decls):
            s = DynamicProbeSummary(
                ran=True,
                batched=True,
                used_olean_import=used_olean,
                probe_status="complete",
            )
            if decl.conclusionIsFalse or decl.conclusionIsNot:
                s.notes.append("vacuity_skipped_negation_or_false_conclusion")
            summaries[decl.declName] = s
            findings_map[decl.declName] = []
            decl_specs: list[_ProbeSpec] = []

            vac = _make_vacuity_probe(decl, idx)
            if vac is not None:
                s.vacuity_checked = True
                decl_specs.append(vac)

            neg = _make_falsifiability_probe(decl, idx)
            if neg is not None:
                s.falsifiability_checked = True
                decl_specs.append(neg)

            triv = _make_triviality_probe(decl, idx)
            if triv is not None:
                s.triviality_checked = True
                decl_specs.append(triv)

            abls = _make_ablation_probes(decl, idx)
            if abls:
                s.ablation_checked = True
                decl_specs.extend(abls)

            reaches = _make_reachability_probes(decl, idx)
            if reaches:
                s.reachability_checked = True
                decl_specs.extend(reaches)

            nsub_guards = _make_nat_sub_guard_probes(decl, idx)
            if nsub_guards:
                decl_specs.extend(nsub_guards)

            specs_by_decl[decl.declName] = decl_specs

        completed_outcomes: dict[str, bool] = {}
        completed_elapsed_ms: dict[str, int] = {}
        incomplete_probes_by_decl: dict[str, list[str]] = {d.declName: [] for d in decls}
        incomplete_reasons_by_decl: dict[str, list[str]] = {d.declName: [] for d in decls}

        def _mark_incomplete(spec: _ProbeSpec, reason: str) -> None:
            incomplete_probes_by_decl[spec.decl_name].append(_probe_display_label(spec))
            incomplete_reasons_by_decl[spec.decl_name].append(reason)

        deadline = time.monotonic() + max(1.0, total_timeout_s)
        total_exec_ms = 0

        # Group declarations into chunks of `effective_chunk_size`
        initial_chunks: list[list[_ProbeSpec]] = []
        for start_i in range(0, len(decls), effective_chunk_size):
            chunk_decls = decls[start_i : start_i + effective_chunk_size]
            chunk_specs = [sp for d in chunk_decls for sp in specs_by_decl[d.declName]]
            if chunk_specs:
                initial_chunks.append(chunk_specs)

        def _process_chunk(
            initial_specs: list[_ProbeSpec],
        ) -> tuple[
            dict[str, bool],
            dict[str, int],
            list[tuple[str, str, str]],
            set[str],
            int,
        ]:
            local_outcomes: dict[str, bool] = {}
            local_elapsed: dict[str, int] = {}
            local_inc: list[tuple[str, str, str]] = []
            local_timeout_decls: set[str] = set()
            local_ms = 0

            work_queue: list[list[_ProbeSpec]] = [initial_specs]
            while work_queue:
                batch = work_queue.pop(0)
                remaining = deadline - time.monotonic()
                if remaining <= 1.0:
                    for sp in batch:
                        local_inc.append((sp.decl_name, _probe_display_label(sp), "total_timeout_budget_exceeded"))
                    continue

                batch_code, header_end_line, line_spans = _assemble_probe_chunk(context_code, batch)
                desired_timeout = min(max(timeout_s, 10.0 + 1.5 * len(batch)), 65.0)
                run_timeout = min(remaining, desired_timeout)

                run_kwargs: dict[str, object] = {
                    "cwd": target.parent,
                    "lake_root": lake_root,
                    "timeout_s": run_timeout,
                }
                if temp_olean_dir is not None:
                    run_kwargs["extra_lean_path"] = temp_olean_dir
                res = run_lean_snippet(batch_code, **run_kwargs)  # type: ignore[arg-type]
                local_ms += res.elapsed_ms

                combined = f"{res.stdout}\n{res.stderr}"
                hits = parse_print_axioms_hits(combined)
                err_lines = find_lean_error_lines(combined)
                header_errs = {ln: msg for ln, msg in err_lines.items() if ln <= header_end_line}

                if res.timed_out:
                    local_timeout_decls.update(sp.decl_name for sp in batch)

                missing: list[_ProbeSpec] = []
                for sp in batch:
                    full_name = f"_LeanFaithBatchProbes.{sp.probe_name}"
                    has_hit = (full_name in hits) or (sp.probe_name in hits)
                    s_l, e_l = line_spans[sp.probe_name]
                    span_errs = [msg for ln, msg in err_lines.items() if s_l <= ln <= e_l]

                    if span_errs:
                        err_text = " ".join(span_errs).lower()
                        reason = "max_heartbeats" if "heartbeat" in err_text else "elaboration_error"
                        local_inc.append((sp.decl_name, _probe_display_label(sp), reason))
                    elif header_errs:
                        local_inc.append((sp.decl_name, _probe_display_label(sp), "context_elaboration_error"))
                    elif has_hit:
                        local_outcomes[sp.probe_name] = hits.get(
                            full_name, hits.get(sp.probe_name, False)
                        )
                        local_elapsed[sp.probe_name] = res.elapsed_ms
                    else:
                        missing.append(sp)

                if missing:
                    rem_after = deadline - time.monotonic()
                    if res.timed_out:
                        if len(missing) == 1:
                            local_inc.append((missing[0].decl_name, _probe_display_label(missing[0]), "timeout"))
                        elif rem_after <= 2.0:
                            for sp in missing:
                                local_inc.append(
                                    (sp.decl_name, _probe_display_label(sp), "total_timeout_budget_exceeded")
                                )
                        else:
                            mid = len(missing) // 2
                            work_queue = [missing[:mid], missing[mid:], *work_queue]
                    else:
                        if len(missing) < len(batch) and len(missing) >= 1 and rem_after > 2.0:
                            if len(missing) == 1:
                                work_queue = [missing, *work_queue]
                            else:
                                mid = len(missing) // 2
                                work_queue = [missing[:mid], missing[mid:], *work_queue]
                        else:
                            reason = "lean_error_exit" if res.returncode != 0 else "missing_axiom_output"
                            for sp in missing:
                                local_inc.append((sp.decl_name, _probe_display_label(sp), reason))

            return local_outcomes, local_elapsed, local_inc, local_timeout_decls, local_ms

        if len(initial_chunks) <= 1:
            chunk_results = [_process_chunk(ch) for ch in initial_chunks]
        else:
            import os
            from concurrent.futures import ThreadPoolExecutor

            max_w = min(len(initial_chunks), max(2, min(4, os.cpu_count() or 4)))
            with ThreadPoolExecutor(max_workers=max_w) as pool:
                chunk_results = list(pool.map(_process_chunk, initial_chunks))

        for loc_out, loc_el, loc_inc, loc_to, loc_ms in chunk_results:
            completed_outcomes.update(loc_out)
            completed_elapsed_ms.update(loc_el)
            total_exec_ms += loc_ms
            for d_name in loc_to:
                if "batch_probe_timeout" not in summaries[d_name].notes:
                    summaries[d_name].notes.append("batch_probe_timeout")
            for d_name, p_label, reason in loc_inc:
                incomplete_probes_by_decl[d_name].append(p_label)
                incomplete_reasons_by_decl[d_name].append(reason)

        per_decl_ms = total_exec_ms // max(len(decls), 1)
        for s in summaries.values():
            s.elapsed_ms = per_decl_ms

        by_decl_simple: dict[str, dict[str, bool]] = {d.declName: {} for d in decls}
        by_decl_ablation: dict[str, list[str]] = {d.declName: [] for d in decls}
        by_decl_reach: dict[str, list[str]] = {d.declName: [] for d in decls}
        by_decl_unguarded_sub: dict[str, list[tuple[str, str]]] = {d.declName: [] for d in decls}

        for d in decls:
            for spec in specs_by_decl[d.declName]:
                if spec.probe_name not in completed_outcomes:
                    continue
                proved = completed_outcomes[spec.probe_name]
                if spec.kind == "ablation":
                    if proved:
                        by_decl_ablation[spec.decl_name].append(spec.meta_label)
                elif spec.kind == "reachability":
                    if proved:
                        by_decl_reach[spec.decl_name].append(spec.meta_label)
                elif spec.kind == "nat_sub_guard":
                    if not proved:
                        by_decl_unguarded_sub[spec.decl_name].append(
                            (spec.meta_label, spec.meta_extra)
                        )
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
                        evidence=f"Kernel vacuity probe succeeded in {s.elapsed_ms} ms (batched)",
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
                        evidence=f"Kernel negation probe succeeded in {s.elapsed_ms} ms (batched)",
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
                        evidence=f"No-hypothesis probe succeeded in {s.elapsed_ms} ms (batched)",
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

            for expr_str, guard_goal in by_decl_unguarded_sub[dname]:
                f_list.append(
                    Finding(
                        rule_id="LSG001",
                        layer="L2-probe",
                        severity=Severity.WARN,
                        sci_dimension=SCIDimension.IMPLEMENTATION,
                        sci_category="I-NatSubTruncation",
                        title=f"Nat subtraction guard not confirmed at `{expr_str}`",
                        detail=(
                            f"Could not confirm `{guard_goal}` under the local path context using "
                            "`omega`/`assumption`/`simp_all`. This indicates the guard is unconfirmed "
                            "(not necessarily that the theorem is wrong); verify whether `Nat.sub` "
                            "truncation to `0` is intended here."
                        ),
                        evidence=f"{expr_str} (unconfirmed: {guard_goal})",
                        machine_verified=False,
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
        plausible_ok = enable_plausible and is_plausible_available(
            str(lake_root) if lake_root else None
        )
        if plausible_ok:
            for decl in decls:
                s = summaries[decl.declName]
                if not decl.usesSorry or s.premises_contradictory or s.negation_provable:
                    continue
                s.plausible_checked = True
                ce, ce_ms, p_inc = _run_plausible_probe(
                    context_code=context_code,
                    decl=decl,
                    cwd=target.parent,
                    lake_root=lake_root,
                    timeout_s=timeout_s,
                    extra_lean_path=temp_olean_dir,
                )
                s.elapsed_ms += ce_ms
                if p_inc:
                    incomplete_probes_by_decl[decl.declName].append("plausible")
                    incomplete_reasons_by_decl[decl.declName].append(p_inc)
                elif ce:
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

        # Finalize probe_status & incomplete_probes for every declaration
        for decl in decls:
            dname = decl.declName
            s = summaries[dname]
            inc_p = list(dict.fromkeys(incomplete_probes_by_decl[dname]))
            inc_r = list(dict.fromkeys(incomplete_reasons_by_decl[dname]))
            s.incomplete_probes = inc_p
            s.incomplete_reasons = inc_r
            s.probe_status = "incomplete" if inc_p else "complete"

        return {d.declName: (summaries[d.declName], findings_map[d.declName]) for d in decls}
    finally:
        if temp_olean_dir is not None and temp_olean_dir.exists():
            shutil.rmtree(temp_olean_dir, ignore_errors=True)


def run_dynamic_probes(
    file_path: Path,
    decl: DeclIR,
    timeout_s: float = 15.0,
    enable_plausible: bool = True,
    chunk_size: int = 20,
    total_timeout_s: float = 180.0,
) -> tuple[DynamicProbeSummary, list[Finding]]:
    """Run Layer 2 kernel probes for a single declaration (delegates to batched engine)."""
    res = run_dynamic_probes_batch(
        file_path=file_path,
        decls=[decl],
        timeout_s=timeout_s,
        enable_plausible=enable_plausible,
        chunk_size=chunk_size,
        total_timeout_s=total_timeout_s,
    )
    return res[decl.declName]
