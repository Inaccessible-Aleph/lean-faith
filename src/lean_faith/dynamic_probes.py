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
import unicodedata
from dataclasses import dataclass
from pathlib import Path

from lean_faith.arith_witness import find_arith_counterexamples, find_arith_trap_witnesses
from lean_faith.ir import DeclIR, DynamicProbeSummary, Finding, SCIDimension, Severity
from lean_faith.lean_runner import (
    compile_temp_olean,
    find_lake_root,
    is_plausible_available,
    resolve_compiled_module_name,
    run_lean_snippet,
    sanitize_lean_source_for_probe,
    worker_enabled,
)

_PROBE_PREAMBLE = """
set_option maxHeartbeats 50000
set_option maxRecDepth 512
set_option linter.unusedVariables false
set_option autoImplicit true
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
    kind: str  # "roundtrip" | "roundtrip_peeled" | "vacuity" | "falsifiability" | "triviality" | "auto_gate" | "ablation" | "reachability" | "nat_sub_guard" | "div_guard"
    code_block: str
    meta_label: str = ""
    meta_extra: str = ""


def _is_lean_ident_char(ch: str) -> bool:
    if ch.isalnum() or ch in ("_", "'"):
        return True
    return unicodedata.category(ch) in ("No", "Lm", "Mn")


def _is_valid_lean_ident(name: str) -> bool:
    if not name or name == "_" or name.startswith(("✝", "[")) or "✝" in name or "." in name:
        return False
    first = name[0]
    if not (first.isalpha() or first == "_"):
        return False
    return all(_is_lean_ident_char(ch) for ch in name[1:])


def _ident_referenced(name: str, text: str) -> bool:
    """Return True if Lean identifier `name` appears as a standalone token inside `text`."""
    if not _is_valid_lean_ident(name) or not text:
        return False
    start = 0
    n_len = len(name)
    t_len = len(text)
    while True:
        idx = text.find(name, start)
        if idx == -1:
            return False
        left_ok = idx == 0 or not _is_lean_ident_char(text[idx - 1])
        right_idx = idx + n_len
        right_ok = right_idx == t_len or not _is_lean_ident_char(text[right_idx])
        if left_ok and right_ok:
            return True
        start = idx + 1


def _format_binder(name: str, ty: str, kind: str) -> str:
    clean_name = name if _is_valid_lean_ident(name) else "_"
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


def _split_top_level_binop(ty: str, sep: str) -> tuple[str, str] | None:
    """Split `A × B` at top-level `sep` (respecting parentheses)."""
    depth = 0
    s_len = len(sep)
    for i in range(len(ty)):
        ch = ty[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}" and depth > 0:
            depth -= 1
        elif depth == 0 and ty[i : i + s_len] == sep:
            return ty[:i].strip(), ty[i + s_len :].strip()
    return None


def _split_top_level_args(rest: str) -> list[str]:
    """Split Lean type application arguments respecting parentheses."""
    args: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in rest.strip():
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch.isspace() and depth == 0:
            if cur:
                args.append("".join(cur))
                cur = []
        else:
            cur.append(ch)
    if cur:
        args.append("".join(cur))
    return args


def _strip_outer_parens(t: str) -> str:
    s = t.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        ok = True
        for i, ch in enumerate(s[:-1]):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i > 0:
                    ok = False
                    break
        if ok and depth == 1:
            s = s[1:-1].strip()
        else:
            break
    return s


def _boundary_values_for_type(
    ty: str,
    literals: list[int] | None = None,
    max_values: int = 27,
    enum_ctors: list[str] | None = None,
    _depth: int = 0,
) -> list[str] | None:
    t = _strip_outer_parens(ty)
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
    if t in ("Unit", "PUnit"):
        return ["()"]
    if t == "String":
        return ['""', '"a"']
    if t == "Char":
        return ["'a'", "'0'"]
    if t == "UInt8":
        return ["(0 : UInt8)", "(1 : UInt8)", "(255 : UInt8)"]
    if t in ("UInt16", "UInt32", "UInt64", "USize"):
        return [f"(0 : {t})", f"(1 : {t})"]
    if t in ("Int8", "Int16", "Int32", "Int64", "ISize"):
        return [f"(0 : {t})", f"(1 : {t})", f"((-1) : {t})"]
    m_fin = re.match(r"^Fin\s+(?:\(\s*(\d+)\s*:\s*(?:Nat|ℕ)\s*\)|(\d+))$", t)
    if m_fin:
        n_fin = int(m_fin.group(1) or m_fin.group(2))
        if n_fin >= 1:
            pts = [0]
            if n_fin >= 2:
                pts.append(1)
            if n_fin >= 3 and (n_fin - 1) not in pts:
                pts.append(n_fin - 1)
            return [f"⟨{p}, by decide⟩" for p in pts]
    if t.startswith("List "):
        elem = _strip_outer_parens(t[5:])
        if elem in ("Nat", "ℕ"):
            return ["[]", "[0]", "[1]"]
        if elem in ("Int", "ℤ"):
            return ["[]", "[0]", "[(-1)]"]
        if elem == "Bool":
            return ["[]", "[false]", "[true]"]
        return ["[]"]
    if t.startswith("Array "):
        elem = _strip_outer_parens(t[6:])
        if elem in ("Nat", "ℕ"):
            return ["#[]", "#[0]"]
        if elem in ("Int", "ℤ"):
            return ["#[]", "#[0]"]
        return ["#[]"]
    if t.startswith("Option "):
        elem = _strip_outer_parens(t[7:])
        if elem in ("Nat", "ℕ"):
            return ["none", "(some 0)", "(some 1)"]
        if elem in ("Int", "ℤ"):
            return ["none", "(some 0)", "(some (-1))"]
        if elem == "Bool":
            return ["none", "(some false)", "(some true)"]
        return ["none"]
    if _depth < 1:
        prod_split = _split_top_level_binop(t, "×")
        if prod_split is not None:
            a_vals = _boundary_values_for_type(prod_split[0], literals=literals, max_values=3, _depth=_depth + 1)
            b_vals = _boundary_values_for_type(prod_split[1], literals=literals, max_values=3, _depth=_depth + 1)
            if a_vals and b_vals:
                pairs = [f"({a}, {b})" for a in a_vals[:3] for b in b_vals[:3]]
                return pairs[:6]
        sum_split = _split_top_level_binop(t, "⊕")
        if sum_split is not None:
            s_args = [sum_split[0], sum_split[1]]
        elif t.startswith("Sum "):
            s_args = _split_top_level_args(t[4:])
        else:
            s_args = []
        if len(s_args) == 2:
            a_vals = _boundary_values_for_type(s_args[0], literals=literals, max_values=4, _depth=_depth + 1)
            b_vals = _boundary_values_for_type(s_args[1], literals=literals, max_values=4, _depth=_depth + 1)
            out_s: list[str] = []
            if a_vals:
                out_s.extend(f"(Sum.inl {v})" for v in a_vals[:3])
            if b_vals:
                out_s.extend(f"(Sum.inr {v})" for v in b_vals[:4])
            if out_s:
                return out_s[:max_values]
    if enum_ctors:
        return list(enum_ctors[:max_values])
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


def _fin_is_lt_prefix(binders: list) -> str:
    """Emit `have := i.isLt;` / `have := x.property;` hints for `Fin`/`Subtype` binders so `omega` sees type invariants."""
    parts: list[str] = []
    for b in binders:
        if b.isProp or b.isInstance or not _is_valid_lean_ident(b.name):
            continue
        ty = _strip_outer_parens(b.prettyType)
        if ty.startswith("Fin "):
            parts.append(f"have := {b.name}.isLt; ")
        elif (ty.startswith("{") and "//" in ty) or ty.startswith("Subtype "):
            parts.append(f"have := {b.name}.property; ")
    return "".join(parts)


_PRIVATE_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*private\s+(?:(?:noncomputable|unsafe|partial)\s+)*"
    r"(?:def|abbrev|structure|inductive|class|instance|theorem|lemma|axiom|opaque)\b",
    re.MULTILINE,
)


_ARITH_ONLY_RE = re.compile(r"^[A-Za-z0-9_'\s()≤≥<>≠=+*\-%/:ℕℤNatInt∧∨¬]+$")
_NON_OMEGA_TYPE_RE = re.compile(r"\b(?:UInt8|UInt16|UInt32|UInt64|USize|Int8|Int16|Int32|Int64|ISize|BitVec|Fin|Float|Rat|Real)\b")
_TYPED_LIT_RE = re.compile(r"\(\s*(-?\d+)\s*:\s*(?:Nat|ℕ|Int|ℤ)\s*\)")


def _level_params_suffix(decl: DeclIR) -> str:
    if not decl.levelParams:
        return ""
    return ".{" + ", ".join(decl.levelParams) + "}"


def _make_roundtrip_probes(
    decl: DeclIR,
    idx: int,
    has_peeled_probes: bool,
) -> list[_ProbeSpec]:
    """Kernel definitional-equality safety net (`rfl`) verifying probes match the original decl.

    Runs in separate theorems so `_lf_vac`/`_lf_neg` never inherit `sorryAx` from `@declName`.
    If `rfl` fails for ANY reason (numeric type loss, coercion drift, shadowing, match, notation),
    all derived probe verdicts for `decl` are discarded and marked `INCOMPLETE (roundtrip_type_mismatch)`.
    """
    if decl.kind == "example" or decl.isMacroGenerated or not decl.declName or decl.declName.startswith("_"):
        return []
    open_prefix = _extract_module_open_prefix(decl.declName)
    lvl_suf = _level_params_suffix(decl)
    stmt_type = decl.probeType or decl.prettyType
    specs: list[_ProbeSpec] = []

    rt_name = f"_lf_rt_{idx}_{_sanitize_ident(decl.declName)}"
    rt_block = (
        f"{open_prefix}"
        f"theorem {rt_name} : (_lf_typeof @{decl.declName}{lvl_suf}) = ({stmt_type}) := rfl\n"
        f"#print axioms {rt_name}\n"
    )
    specs.append(
        _ProbeSpec(probe_name=rt_name, decl_name=decl.declName, kind="roundtrip", code_block=rt_block)
    )

    if has_peeled_probes and decl.conclusionPretty:
        if decl.binders:
            b_str = " ".join(_format_binder(b.name, b.prettyType, b.binderKind) for b in decl.binders)
            peeled_ty = f"∀ {b_str}, {decl.conclusionPretty}"
        else:
            peeled_ty = decl.conclusionPretty
        rtp_name = f"_lf_rtp_{idx}_{_sanitize_ident(decl.declName)}"
        rtp_block = (
            f"{open_prefix}"
            f"theorem {rtp_name} : (_lf_typeof @{decl.declName}{lvl_suf}) = ({peeled_ty}) := rfl\n"
            f"#print axioms {rtp_name}\n"
        )
        specs.append(
            _ProbeSpec(
                probe_name=rtp_name,
                decl_name=decl.declName,
                kind="roundtrip_peeled",
                code_block=rtp_block,
            )
        )
    return specs


def _local_def_unfold_names(decl: DeclIR) -> list[str]:
    """Return local `def` names safe to pass to `simp only [...] at *`."""
    names: list[str] = []
    seen: set[str] = set()
    for ld in decl.localDefs:
        if ld.kind != "def":
            continue
        nm = ld.name.strip()
        if nm and nm not in seen and all(_is_valid_lean_ident(p) for p in nm.split(".")):
            seen.add(nm)
            names.append(nm)
    return names[:16]


def _local_struct_map(decl: DeclIR) -> dict[str, list[str]]:
    """Map both full and short structure names to their flattened field lists."""
    smap: dict[str, list[str]] = {}
    for ld in decl.localDefs:
        if ld.kind == "structure":
            fields = [f for f in ld.structureFields if _is_valid_lean_ident(f)]
            smap[ld.name] = fields
            short = ld.name.split(".")[-1]
            if short not in smap:
                smap[short] = fields
    return smap


def _binder_head_name(pretty_type: str) -> str:
    t = _strip_outer_parens(pretty_type)
    if not t:
        return ""
    tok = t.split()[0].lstrip("@")
    return tok


def _is_potentially_uninhabited_binder(b, struct_map: dict[str, list[str]], local_names: set[str]) -> bool:
    ty = _strip_outer_parens(b.prettyType)
    if not ty:
        return False
    head = _binder_head_name(ty)
    if head in struct_map or head in local_names:
        return True
    if head in ("Empty", "PEmpty", "False", "Fin", "Subtype"):
        return True
    return bool(ty.startswith("{") and "//" in ty)


def _build_vacuity_local_branches(decl: DeclIR) -> tuple[list[str], bool]:
    """Build multi-stage Lean core tactic branches to catch vacuity behind local `def`/structures.

    Stage 1 (pure unfold): unfolds local `def`s without running `cases` on `Prop` hypotheses
      (avoiding splitting `Nat.le` into 2 subgoals or failing after 0-goal `Eq` elimination).
    Stage 2 (unfold + `<;>` destructuring): exposes `structure` (up to 2 levels), `Subtype`,
      `Fin`, `Empty`, type-alias `def` binders (`def BadType := { n : Nat // ... }`), `∃`, `Or`,
      and local inductive Props, chaining via `<;>` so both 0-goal closures and multi-subgoal
      splits succeed cleanly!
    Stage 3 (pattern-matching / recursive `def` case split): when local `def`s exist and a
      `Nat`/`Bool`/`Option`/`List` value binder is present, splits on the first such binder to
      expose recursive/match definitions (e.g. `alwaysPos n = 0`).
    """
    unfold_names = _local_def_unfold_names(decl)
    struct_map = _local_struct_map(decl)
    local_type_names = {
        nm
        for ld in decl.localDefs
        if ld.kind in ("structure", "inductive", "def")
        for nm in (ld.name, ld.name.split(".")[-1])
    }
    ulist = ", ".join(unfold_names)
    close_core = "(first | done | contradiction | omega | (simp_all; done) | grind)"

    branches: list[str] = []
    if unfold_names:
        # Stage 1: pure unfold without destructive `cases` (catches `two_defs`, `val_fn_eq`, `def_with_or`, etc.)
        branches.append(
            f"(exfalso; (try dsimp only [{ulist}] at *); (try simp only [{ulist}] at *); {close_core}; done)"
        )

    # Map field name -> nested structure fields (for 2-level nested structure projections like `o.inner.h1`)
    struct_field_types: dict[tuple[str, str], str] = {}
    for ld in decl.localDefs:
        if ld.kind == "structure" and ld.prettyBody.startswith("structure {"):
            inner = ld.prettyBody[len("structure {") :].rstrip(" }")
            for seg in inner.split(";"):
                if ":" not in seg:
                    continue
                fname, fty = seg.split(":", 1)
                fname = fname.strip()
                parts = fty.split("→")
                ret_ty = parts[-1].strip() if parts else fty.strip()
                ret_head = _binder_head_name(ret_ty)
                if ret_head in struct_map:
                    struct_field_types[(ld.name, fname)] = ret_head
                    struct_field_types[(ld.name.split(".")[-1], fname)] = ret_head

    destruct_steps: list[str] = []
    destructured_any = bool(unfold_names)
    if unfold_names:
        destruct_steps.append(f"(try dsimp only [{ulist}] at *)")
        destruct_steps.append(f"(try simp only [{ulist}] at *)")

    val_case_binders: list[str] = []
    prop_case_binders: list[str] = []
    split_candidate_var: str | None = None

    def _emit_struct_projs(expr_prefix: str, sname: str, depth: int, budget: list[int]) -> None:
        if depth <= 0 or budget[0] <= 0 or sname not in struct_map:
            return
        for f in struct_map[sname][:12]:
            if budget[0] <= 0:
                return
            proj_expr = f"{expr_prefix}.{f}"
            destruct_steps.append(f"(try have := {proj_expr})")
            budget[0] -= 1
            nested_s = struct_field_types.get((sname, f))
            if nested_s and nested_s in struct_map:
                _emit_struct_projs(proj_expr, nested_s, depth - 1, budget)

    for b in decl.binders:
        if b.isInstance or not _is_valid_lean_ident(b.name):
            continue
        ty = _strip_outer_parens(b.prettyType)
        head = _binder_head_name(ty)
        if not b.isProp:
            if head in struct_map:
                destructured_any = True
                _emit_struct_projs(b.name, head, depth=5, budget=[24])
                val_case_binders.append(b.name)
            elif head in ("Empty", "PEmpty"):
                destructured_any = True
                val_case_binders.append(b.name)
            elif head == "Fin":
                destructured_any = True
                destruct_steps.append(f"(try have := {b.name}.isLt)")
                val_case_binders.append(b.name)
            elif head == "Subtype" or (ty.startswith("{") and "//" in ty):
                destructured_any = True
                destruct_steps.append(f"(try have := {b.name}.property)")
                val_case_binders.append(b.name)
            elif head in local_type_names:
                # Type-alias `def` (e.g. `def BadType := { n : Nat // ... }`, `def BadFin := Fin 0`, `def BoxAlias := Box`)
                destructured_any = True
                val_case_binders.append(b.name)
            elif split_candidate_var is None and head in ("Nat", "ℕ", "Bool", "Option", "List"):
                split_candidate_var = b.name
        else:
            if ty.startswith("∃") or head == "Exists":
                destructured_any = True
                destruct_steps.append(
                    f"(try (cases {b.name} with | intro _lf_w _lf_hw => (try cases _lf_w)))"
                )
            elif head in local_type_names or "∨" in ty:
                destructured_any = True
                prop_case_binders.append(b.name)

    if val_case_binders or prop_case_binders or len(destruct_steps) > (2 if unfold_names else 0):
        # Stage 2: unfold + destructure with `<;>` so 0-goal closures and multi-branch splits BOTH succeed!
        chain_parts: list[str] = list(destruct_steps)
        for vb in val_case_binders[:4]:
            chain_parts.append(f"(try cases {vb})")
        for pb in prop_case_binders[:3]:
            chain_parts.append(f"(try cases {pb})")
        if unfold_names:
            chain_parts.append(f"(try simp only [{ulist}] at *)")
        chain_parts.append(close_core)
        branches.append(f"(exfalso; {' <;> '.join(chain_parts)}; done)")

    if unfold_names and split_candidate_var is not None:
        # Stage 3: case-split on first Nat/Bool/Option/List binder to unfold pattern-matching / recursive `def`s
        branches.append(
            f"(exfalso; cases {split_candidate_var} <;> (try simp only [{ulist}] at *) <;> {close_core}; done)"
        )

    return branches, destructured_any


def _make_vacuity_probe(decl: DeclIR, idx: int) -> _ProbeSpec | None:
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return None
    prop_binders = [b for b in decl.binders if b.isProp and not b.isInstance]
    struct_map = _local_struct_map(decl)
    local_names = {
        nm
        for ld in decl.localDefs
        if ld.kind in ("structure", "inductive", "def")
        for nm in (ld.name, ld.name.split(".")[-1])
    }
    has_uninhabitable_val = any(
        not b.isProp and not b.isInstance and _is_potentially_uninhabited_binder(b, struct_map, local_names)
        for b in decl.binders
    )
    if not prop_binders and not has_uninhabitable_val:
        return None
    binders_str = " ".join(_format_binder(b.name, b.prettyType, b.binderKind) for b in decl.binders)
    probe_name = f"_lf_vac_{idx}_{_sanitize_ident(decl.declName)}"
    open_prefix = _extract_module_open_prefix(decl.declName)
    has_open_val = any(not b.isProp and not b.isInstance for b in decl.binders)
    local_branches, has_local = _build_vacuity_local_branches(decl)
    arith_only = (
        bool(prop_binders)
        and not has_local
        and not has_uninhabitable_val
        and all(
            _ARITH_ONLY_RE.match(b.prettyType) and not _NON_OMEGA_TYPE_RE.search(b.prettyType)
            for b in prop_binders
        )
    )
    if not has_open_val:
        named_props = [b.name for b in prop_binders if _is_valid_lean_ident(b.name)]
        dec_branch = f"(exfalso; revert {' '.join(named_props)}; decide)" if named_props else "(exfalso; decide)"
        parts = ["contradiction", "(exfalso; omega)", dec_branch, "(exfalso; simp_all; done)"]
        if local_branches:
            parts.extend(local_branches)
        else:
            parts.append("grind")
        parts.append("sorry")
        tactic = "first | " + " | ".join(parts)
    elif arith_only:
        tactic = "first | contradiction | (exfalso; omega) | (exfalso; simp_all; done) | sorry"
    else:
        parts = ["contradiction", "(exfalso; omega)", "(exfalso; simp_all; done)"]
        if local_branches:
            parts.extend(local_branches)
        else:
            parts.append("grind")
        parts.append("sorry")
        tactic = "first | " + " | ".join(parts)
    block = (
        f"{open_prefix}"
        f"theorem {probe_name} {binders_str} : False := by\n"
        f"  {tactic}\n"
        f"#print axioms {probe_name}\n"
    )
    return _ProbeSpec(probe_name=probe_name, decl_name=decl.declName, kind="vacuity", code_block=block)


def _synthesize_bound_witnesses(
    decl: DeclIR,
    val_binders: list,
    literals: list[int],
    max_witnesses: int = 12,
) -> list[tuple[str, ...]]:
    """Synthesize targeted multi-variable counterexample tuples via bound propagation.

    Handles 1..6 numeric (`Nat`/`Int`), `Bool`, or finite enum binders (including Unicode names
    like `α'`, `β₁`) with lower/upper/conjunctive/relational premises. Every candidate is still
    verified by the Lean 4 kernel before `LSG202` is emitted (0% false positives).
    """
    if not val_binders:
        return []
    var_names = [b.name for b in val_binders]
    var_types = [b.prettyType.strip() for b in val_binders]
    num_indices = [i for i, t in enumerate(var_types) if t in ("Nat", "ℕ", "Int", "ℤ")]
    if not num_indices:
        return []
    is_nat_idx = {i: (var_types[i] in ("Nat", "ℕ")) for i in num_indices}

    num_names = [var_names[i] for i in num_indices]
    num_name_set = set(num_names)
    all_name_set = set(var_names)

    lb: dict[str, int] = {var_names[i]: 0 for i in num_indices if is_nat_idx[i]}
    ub: dict[str, int] = {}
    eq_val: dict[str, int] = {}
    bool_eq: dict[str, str] = {}
    rel_edges: list[tuple[str, str, bool]] = []

    prop_texts = [b.prettyType for b in decl.binders if b.isProp and not b.isInstance]
    ident_pat = r"[^\s()≤≥<>≠=+\-*/%:∧∨¬,]+"

    for raw_prop in prop_texts:
        for chunk in raw_prop.split("∧"):
            p = _TYPED_LIT_RE.sub(r"\1", re.sub(r"\s+", " ", chunk.strip()))
            while p.startswith("(") and p.endswith(")"):
                p = p[1:-1].strip()
            # Bool equality `b = true` / `b = false`
            mb = re.match(rf"^({ident_pat})\s*=\s*(true|false)$", p)
            if mb and mb.group(1) in all_name_set:
                bool_eq[mb.group(1)] = mb.group(2)
                continue
            mb2 = re.match(rf"^(true|false)\s*=\s*({ident_pat})$", p)
            if mb2 and mb2.group(2) in all_name_set:
                bool_eq[mb2.group(2)] = mb2.group(1)
                continue
            # `v op c`
            m1 = re.match(rf"^({ident_pat})\s*(≤|<=|<|≥|>=|>|=)\s*\(?(-?\d+)\)?$", p)
            if m1 and m1.group(1) in num_name_set:
                v, op, c = m1.group(1), m1.group(2), int(m1.group(3))
                if op == ">":
                    lb[v] = max(lb.get(v, c + 1), c + 1)
                elif op in ("≥", ">="):
                    lb[v] = max(lb.get(v, c), c)
                elif op == "<":
                    ub[v] = min(ub.get(v, c - 1), c - 1)
                elif op in ("≤", "<="):
                    ub[v] = min(ub.get(v, c), c)
                elif op == "=":
                    eq_val[v] = c
                continue
            # `c op v`
            m2 = re.match(rf"^\(?(-?\d+)\)?\s*(≤|<=|<|≥|>=|>|=)\s*({ident_pat})$", p)
            if m2 and m2.group(3) in num_name_set:
                c, op, v = int(m2.group(1)), m2.group(2), m2.group(3)
                if op == "<":
                    lb[v] = max(lb.get(v, c + 1), c + 1)
                elif op in ("≤", "<="):
                    lb[v] = max(lb.get(v, c), c)
                elif op == ">":
                    ub[v] = min(ub.get(v, c - 1), c - 1)
                elif op in ("≥", ">="):
                    ub[v] = min(ub.get(v, c), c)
                elif op == "=":
                    eq_val[v] = c
                continue
            # `v1 op v2`
            m3 = re.match(rf"^({ident_pat})\s*(≤|<=|<|≥|>=|>)\s*({ident_pat})$", p)
            if m3 and m3.group(1) in num_name_set and m3.group(3) in num_name_set:
                v1, op, v2 = m3.group(1), m3.group(2), m3.group(3)
                if op in ("≤", "<="):
                    rel_edges.append((v1, v2, False))
                elif op == "<":
                    rel_edges.append((v1, v2, True))
                elif op in ("≥", ">="):
                    rel_edges.append((v2, v1, False))
                elif op == ">":
                    rel_edges.append((v2, v1, True))

    for _ in range(3):
        for lo_v, hi_v, strict in rel_edges:
            delta = 1 if strict else 0
            if lo_v in lb:
                lb[hi_v] = max(lb.get(hi_v, lb[lo_v] + delta), lb[lo_v] + delta)
            if hi_v in ub:
                ub[lo_v] = min(ub.get(lo_v, ub[hi_v] - delta), ub[hi_v] - delta)

    base_num: dict[str, int] = {}
    for i in num_indices:
        v = var_names[i]
        nat_flag = is_nat_idx[i]
        if v in eq_val:
            val = eq_val[v]
        elif v in lb:
            val = lb[v]
        elif v in ub:
            val = ub[v] if not nat_flag else max(0, ub[v])
        else:
            val = 0
        if nat_flag and val < 0:
            val = 0
        base_num[v] = val

    for _ in range(3):
        for lo_v, hi_v, strict in rel_edges:
            need = base_num[lo_v] + (1 if strict else 0)
            if base_num[hi_v] < need:
                base_num[hi_v] = need

    mag = max([abs(c) for c in literals] or [10]) + 1

    # Non-numeric defaults (Bool / finite enum)
    non_num_vals: dict[int, str] = {}
    for i, b in enumerate(val_binders):
        if i in is_nat_idx:
            continue
        t = var_types[i]
        if t == "Bool":
            non_num_vals[i] = bool_eq.get(b.name, "true")
        elif b.enumConstructors:
            non_num_vals[i] = b.enumConstructors[0]
        else:
            return []

    def _build_full(num_assign: dict[str, int]) -> tuple[str, ...]:
        out: list[str] = []
        for i, v in enumerate(var_names):
            if i in is_nat_idx:
                x = num_assign[v]
                out.append(str(max(0, x)) if is_nat_idx[i] else _format_int_literal(x))
            else:
                out.append(non_num_vals[i])
        return tuple(out)

    cands: list[tuple[str, ...]] = []
    seen: set[tuple[str, ...]] = set()

    def _add(num_assign: dict[str, int]) -> None:
        t = _build_full(num_assign)
        if t not in seen:
            seen.add(t)
            cands.append(t)

    _add(base_num)

    for i in num_indices:
        v = var_names[i]
        if v in eq_val or v in ub:
            continue
        bumped = dict(base_num)
        bumped[v] = max(bumped[v], mag)
        for lo_v, hi_v, strict in rel_edges:
            need = bumped[lo_v] + (1 if strict else 0)
            if bumped[hi_v] < need:
                bumped[hi_v] = need
        _add(bumped)

    all_up = dict(base_num)
    for i in num_indices:
        v = var_names[i]
        if v not in eq_val and v not in ub:
            all_up[v] = max(all_up[v], mag)
    _add(all_up)

    if ub:
        all_ub = dict(base_num)
        for i in num_indices:
            v = var_names[i]
            if v not in eq_val and v in ub:
                all_ub[v] = max(all_ub[v], ub[v])
        _add(all_ub)

    for i in num_indices:
        v = var_names[i]
        if is_nat_idx[i] or v in eq_val or v in lb:
            continue
        down = dict(base_num)
        down[v] = min(down[v], -mag)
        for lo_v, hi_v, strict in rel_edges:
            need = down[hi_v] - (1 if strict else 0)
            if down[lo_v] > need:
                down[lo_v] = need
        _add(down)

    for lo_v, hi_v, strict in rel_edges:
        if strict or lo_v in eq_val or hi_v in eq_val or hi_v in ub or lo_v in ub:
            continue
        rel_bump = dict(base_num)
        target_v = max(rel_bump[hi_v], rel_bump[lo_v]) + 1
        rel_bump[hi_v] = target_v
        rel_bump[lo_v] = target_v
        _add(rel_bump)

    return cands[:max_witnesses]


def _make_falsifiability_probe(decl: DeclIR, idx: int) -> _ProbeSpec | None:
    if not decl.usesSorry:
        return None
    probe_name = f"_lf_neg_{idx}_{_sanitize_ident(decl.declName)}"
    open_prefix = _extract_module_open_prefix(decl.declName)
    stmt_type = decl.probeType or decl.prettyType

    literals = _extract_numeric_literals(stmt_type)
    slot_kinds: list[str] = []  # "val" | "prop"
    val_binders: list = []
    val_choices: list[list[str]] = []
    implicit_type_args: list[str] = []
    supported = True
    for b in decl.binders:
        if b.binderKind in ("implicit", "strict_implicit", "inst_implicit") or b.isInstance:
            if (
                b.binderKind == "implicit"
                and not b.isProp
                and not b.isInstance
                and b.prettyType.strip() in ("Type", "Type 0")
                and _is_valid_lean_ident(b.name)
            ):
                implicit_type_args.append(f"({b.name} := Nat)")
            continue
        if b.isProp:
            slot_kinds.append("prop")
            continue
        vals = _boundary_values_for_type(
            b.prettyType,
            literals=literals,
            enum_ctors=b.enumConstructors,
        )
        if vals is None:
            supported = False
            break
        slot_kinds.append("val")
        val_binders.append(b)
        val_choices.append(vals)

    prop_slots = slot_kinds.count("prop")
    branches: list[str] = []
    if supported and 1 <= len(val_choices) <= 6 and prop_slots <= 6:
        # Fast (< 1ms) exact Lean-semantics arithmetic pre-evaluator for Nat/Int/Bool statements:
        #   - Finds exact counterexamples (including nonlinear/sum/diff/mod traps) in 1 branch!
        #   - When fully parsed with ZERO counterexamples in our 250-point superset pool, avoids
        #     burning Lean heartbeats on 15-27 futile `refine` branches!
        var_names = [b.name for b in val_binders]
        var_types = [b.prettyType.strip() for b in val_binders]
        prop_texts = [b.prettyType for b in decl.binders if b.isProp and not b.isInstance]
        arith_res = find_arith_counterexamples(
            var_names=var_names,
            var_types=var_types,
            prop_texts=prop_texts,
            conclusion_text=decl.conclusionPretty,
            literals=literals,
            max_witnesses=3,
        )
        if arith_res.parsed_ok:
            if not arith_res.witnesses:
                # 250+ exact Lean-semantics arithmetic candidates all satisfied this quantified
                # statement; `omega`/`decide`/`simp_all` on `intro _lf_h` cannot construct a
                # counterexample either, so skip spawning a guaranteed-sorry Lean probe.
                return None
            merged = list(arith_res.witnesses)
        else:
            targeted = _synthesize_bound_witnesses(decl, val_binders, literals, max_witnesses=10)
            grid = _select_boundary_combos(val_choices, max_combos=27) if len(val_choices) <= 3 else []
            merged = []
            seen_c: set[tuple[str, ...]] = set()
            for c in [*grid[:4], *targeted, *grid[4:]]:
                if c not in seen_c:
                    seen_c.add(c)
                    merged.append(c)
                if len(merged) >= 27:
                    break
        unfold_names_ref = _local_def_unfold_names(decl)
        unfold_ref_branch = (
            f" | ((try simp only [{', '.join(unfold_names_ref)}] at *); (first | decide | omega | (simp; done)); done)"
            if unfold_names_ref
            else ""
        )
        for combo in merged:
            it_val = iter(combo)
            call_args = [*implicit_type_args, *(next(it_val) if sk == "val" else "?_" for sk in slot_kinds)]
            args_str = " ".join(call_args)
            branches.append(
                f"(refine absurd (_lf_h {args_str}) ?_ <;> first | decide | omega | (simp; done){unfold_ref_branch})"
            )

    unfold_names = _local_def_unfold_names(decl)
    unfold_prefix = f"(try simp only [{', '.join(unfold_names)}] at *); " if unfold_names else ""
    if len(val_choices) == 0:
        branches.extend([
            "omega",
            "(revert _lf_h; decide)",
            "(simp_all; done)",
            *([f"({unfold_prefix}(first | omega | (revert _lf_h; decide) | (simp_all; done) | grind); done)"] if unfold_prefix else []),
            "grind",
            "sorry",
        ])
    else:
        branches.extend([
            "omega",
            "(revert _lf_h; decide)",
            "(simp_all; done)",
            *([f"({unfold_prefix}(first | omega | (simp_all; done) | grind); done)"] if unfold_prefix else []),
            "sorry",
        ])
    first_chain = "\n    | ".join(branches)
    block = (
        f"{open_prefix}"
        f"theorem {probe_name} : ¬ ({stmt_type}) := by\n"
        f"  intro _lf_h\n"
        f"  first\n"
        f"    | {first_chain}\n"
        f"#print axioms {probe_name}\n"
    )
    return _ProbeSpec(probe_name=probe_name, decl_name=decl.declName, kind="falsifiability", code_block=block)


def _prop_referenced_later(decl: DeclIR, prop_idx: int) -> bool:
    """Return True if Prop binder at `prop_idx` is referenced by a later binder's type or conclusion."""
    pname = decl.binders[prop_idx].name
    if not _is_valid_lean_ident(pname):
        return False
    for later in decl.binders[prop_idx + 1 :]:
        if _ident_referenced(pname, later.prettyType):
            return True
    return _ident_referenced(pname, decl.conclusionPretty)


def _make_triviality_probe(decl: DeclIR, idx: int) -> _ProbeSpec | None:
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return None
    droppable_indices = {
        i
        for i, b in enumerate(decl.binders)
        if b.isProp and not b.isInstance and not _prop_referenced_later(decl, i)
    }
    if not droppable_indices:
        return None
    kept_binders = [b for i, b in enumerate(decl.binders) if i not in droppable_indices]
    binders_str = " ".join(_format_binder(b.name, b.prettyType, b.binderKind) for b in kept_binders)
    has_open_val = any(not b.isProp and not b.isInstance for b in kept_binders)
    triv_tac = (
        "first | rfl | trivial | omega | (simp; done) | sorry"
        if has_open_val
        else "first | rfl | trivial | omega | decide | (simp; done) | sorry"
    )
    probe_name = f"_lf_triv_{idx}_{_sanitize_ident(decl.declName)}"
    open_prefix = _extract_module_open_prefix(decl.declName)
    block = (
        f"{open_prefix}"
        f"theorem {probe_name} {binders_str} : {decl.conclusionPretty} := by\n"
        f"  {triv_tac}\n"
        f"#print axioms {probe_name}\n"
    )
    return _ProbeSpec(probe_name=probe_name, decl_name=decl.declName, kind="triviality", code_block=block)


def _make_ablation_auto_gate(decl: DeclIR, idx: int) -> _ProbeSpec | None:
    """Monotonicity gate for leave-one-out ablation: tests whether ALL hypotheses suffice under T.

    Because `rfl | trivial | assumption | omega | (simp; done)` is monotone in the hypothesis set,
    if all hypotheses together cannot prove the conclusion under T, NO single-hypothesis ablation
    can succeed either — avoiding O(k) wasted Lean probes per hard theorem on large files.
    """
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return None
    prop_indices = [
        i
        for i, b in enumerate(decl.binders)
        if b.isProp
        and not b.isInstance
        and not b.name.startswith("_")
        and not _prop_referenced_later(decl, i)
    ]
    if not (2 <= len(prop_indices) <= 6):
        return None
    has_open_val = any(not b.isProp and not b.isInstance for b in decl.binders)
    abl_tac = (
        "first | rfl | trivial | assumption | omega | (simp; done) | sorry"
        if has_open_val
        else "first | rfl | trivial | assumption | omega | decide | (simp; done) | sorry"
    )
    binders_str = " ".join(_format_binder(b.name, b.prettyType, b.binderKind) for b in decl.binders)
    open_prefix = _extract_module_open_prefix(decl.declName)
    probe_name = f"_lf_ag_{idx}_{_sanitize_ident(decl.declName)}"
    block = (
        f"{open_prefix}"
        f"theorem {probe_name} {binders_str} : {decl.conclusionPretty} := by\n"
        f"  {abl_tac}\n"
        f"#print axioms {probe_name}\n"
    )
    return _ProbeSpec(probe_name=probe_name, decl_name=decl.declName, kind="auto_gate", code_block=block)


def _make_ablation_probes(decl: DeclIR, idx: int) -> list[_ProbeSpec]:
    """Leave-one-out premise minimality probes for declarations with 2..6 explicit Prop hypotheses."""
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return []
    prop_indices = [
        i
        for i, b in enumerate(decl.binders)
        if b.isProp
        and not b.isInstance
        and not b.name.startswith("_")
        and not _prop_referenced_later(decl, i)
    ]
    if not (2 <= len(prop_indices) <= 6):
        return []

    has_open_val = any(not b.isProp and not b.isInstance for b in decl.binders)
    abl_tac = (
        "first | rfl | trivial | assumption | omega | (simp; done) | sorry"
        if has_open_val
        else "first | rfl | trivial | assumption | omega | decide | (simp; done) | sorry"
    )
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
            f"  {abl_tac}\n"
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
    fallback_binders = list(decl.binders)
    specs: list[_ProbeSpec] = []

    for s_idx, site in enumerate(decl.astSignals.natSubSites):
        # Skip syntactically unconditional `x - 0` and `x - x` without spawning a Lean probe
        lhs_s = site.lhsPretty.strip()
        rhs_s = site.rhsPretty.strip()
        if rhs_s in ("0", "(0 : Nat)", "(0 : ℕ)") or lhs_s == rhs_s:
            continue
        site_binders = site.localBinders if site.localBinders else fallback_binders
        binder_strs = [
            _format_binder(b.name, b.prettyType, b.binderKind)
            for b in site_binders
        ]
        # Avoid duplicating Prop hypotheses already bound in-order in `site_binders`
        bound_prop_types = {
            re.sub(r"\s+", " ", b.prettyType.strip())
            for b in site_binders
            if b.isProp and not b.isInstance
        }
        extra_conds = [
            pc
            for pc in site.pathConds
            if re.sub(r"\s+", " ", pc.strip()) not in bound_prop_types
        ]
        pc_strs = [f"(_lf_pc_{k} : {pc})" for k, pc in enumerate(extra_conds)]
        all_binders = " ".join(binder_strs + pc_strs)
        pname = f"_lf_nsub_{idx}_{s_idx}_{_sanitize_ident(decl.declName)}"
        goal = f"({site.rhsPretty}) ≤ ({site.lhsPretty})"
        fin_pre = _fin_is_lt_prefix(site_binders)
        has_matcher = ".match_" in goal or any(".match_" in pc for pc in extra_conds)
        guard_tac = (
            f"{fin_pre}first | omega | assumption | (simp_all; done) | (simp_all; omega) | grind | sorry"
            if has_matcher
            else f"{fin_pre}first | omega | assumption | (simp_all; done) | (simp_all; omega) | sorry"
        )
        block = (
            f"{open_prefix}"
            f"theorem {pname} {all_binders} : {goal} := by\n"
            f"  {guard_tac}\n"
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


def _make_div_guard_probes(decl: DeclIR, idx: int) -> list[_ProbeSpec]:
    """Generate per-site `denom ≠ 0` guard proof obligations for Nat/Int division with path context."""
    if not decl.astSignals.divExprs:
        return []

    open_prefix = _extract_module_open_prefix(decl.declName)
    fallback_binders = list(decl.binders)
    specs: list[_ProbeSpec] = []

    for d_idx, div in enumerate(decl.astSignals.divExprs):
        if div.isNonzeroLiteral or div.domainType.strip() not in ("Nat", "ℕ", "Int", "ℤ"):
            continue
        site_binders = div.localBinders if div.localBinders else fallback_binders
        binder_strs = [
            _format_binder(b.name, b.prettyType, b.binderKind)
            for b in site_binders
        ]
        bound_prop_types = {
            re.sub(r"\s+", " ", b.prettyType.strip())
            for b in site_binders
            if b.isProp and not b.isInstance
        }
        extra_conds = [
            pc
            for pc in div.pathConds
            if re.sub(r"\s+", " ", pc.strip()) not in bound_prop_types
        ]
        pc_strs = [f"(_lf_dpc_{k} : {pc})" for k, pc in enumerate(extra_conds)]
        all_binders = " ".join(binder_strs + pc_strs)
        pname = f"_lf_div_{idx}_{d_idx}_{_sanitize_ident(decl.declName)}"
        zero_ty = "Int" if div.domainType.strip() in ("Int", "ℤ") else "Nat"
        goal = f"({div.denomPretty}) ≠ (0 : {zero_ty})"
        fin_pre = _fin_is_lt_prefix(site_binders)
        has_matcher = ".match_" in goal or any(".match_" in pc for pc in extra_conds)
        guard_tac = (
            f"{fin_pre}first | omega | assumption | (simp_all; done) | (simp_all; omega) | grind | sorry"
            if has_matcher
            else f"{fin_pre}first | omega | assumption | (simp_all; done) | (simp_all; omega) | sorry"
        )
        block = (
            f"{open_prefix}"
            f"theorem {pname} {all_binders} : {goal} := by\n"
            f"  {guard_tac}\n"
            f"#print axioms {pname}\n"
        )
        specs.append(
            _ProbeSpec(
                probe_name=pname,
                decl_name=decl.declName,
                kind="div_guard",
                code_block=block,
                meta_label=f"`{div.exprPretty}` (domain `{div.domainType}`)",
                meta_extra=f"{div.denomPretty} ≠ 0",
            )
        )
    return specs


def _make_reachability_probes(decl: DeclIR, idx: int) -> list[_ProbeSpec]:
    """Prove whether `Nat.sub` truncation (`lhs < rhs`) or `Div` by zero (`denom = 0`) is reachable.

    Tests `∃ x₁ ... xₖ, PathConds ∧ TrapCondition` via arithmetic witness search + boundary grid.
    Proved without `sorryAx` => 0% false positive mathematical proof that the trap fires in domain!
    """
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return []

    prop_hyps = [b.prettyType for b in decl.binders if b.isProp and not b.isInstance]
    stmt_lits = _extract_numeric_literals(decl.probeType or decl.prettyType)

    def _build_exists_probe(
        probe_name: str,
        all_site_binders: list,
        conds: list[str],
        trap_cond: str,
        label: str,
    ) -> _ProbeSpec | None:
        quant_binders = [b for b in all_site_binders if not b.isProp and not b.isInstance]
        if not (1 <= len(quant_binders) <= 6):
            return None
        if any(
            b.binderKind != "default" or not _is_valid_lean_ident(b.name)
            for b in quant_binders
        ):
            return None
        # Keep any named Prop binder referenced inside the trap or later conds (e.g. dependent `match_1 ... h`)
        combined_target = "\n".join([*conds, trap_cond])
        dep_prop_binders = [
            b
            for b in all_site_binders
            if b.isProp
            and not b.isInstance
            and _is_valid_lean_ident(b.name)
            and _ident_referenced(b.name, combined_target)
        ]
        var_names = [b.name for b in quant_binders]
        var_types = [b.prettyType.strip() for b in quant_binders]
        arith_res = find_arith_trap_witnesses(
            var_names=var_names,
            var_types=var_types,
            cond_texts=conds,
            trap_text=trap_cond,
            literals=stmt_lits,
            max_witnesses=3,
        )
        if arith_res.parsed_ok:
            combos = list(arith_res.witnesses)
            if not combos:
                return None
        else:
            if len(quant_binders) > 3:
                return None
            choices: list[list[str]] = []
            for b in quant_binders:
                vals = _boundary_values_for_type(b.prettyType, literals=stmt_lits, enum_ctors=b.enumConstructors)
                if vals is None:
                    return None
                choices.append(vals)
            combos = _select_boundary_combos(choices, max_combos=27)
            combos.sort(key=lambda c: (len(set(c)) == 1, c))

        open_prefix = _extract_module_open_prefix(decl.declName)
        if dep_prop_binders:
            # Preserve exact binder order so dependent Prop terms (`h : n ≥ 2`) are in scope for `trap_cond`
            dep_prop_names = {b.name for b in dep_prop_binders}
            dep_prop_types = {re.sub(r"\s+", " ", b.prettyType.strip()) for b in dep_prop_binders}
            ordered_exists = [
                b for b in all_site_binders
                if (not b.isProp and not b.isInstance) or b.name in dep_prop_names
            ]
            extra_conds = [
                c for c in conds if re.sub(r"\s+", " ", c.strip()) not in dep_prop_types
            ]
            quant = " ".join(f"({b.name} : {b.prettyType})" for b in ordered_exists)
            conj_parts = [*extra_conds, trap_cond]
            body_prop = " ∧ ".join(f"({p})" for p in conj_parts)
            branches = []
            for combo in combos:
                it_v = iter(combo)
                slots = [
                    next(it_v) if (not b.isProp and not b.isInstance) else "?_"
                    for b in ordered_exists
                ]
                witness_tuple = ", ".join([*slots, "?_"])
                branches.append(
                    f"(refine ⟨{witness_tuple}⟩ <;> first | omega | decide | (simp; done))"
                )
        else:
            quant = " ".join(f"({b.name} : {b.prettyType})" for b in quant_binders)
            conj_parts = [*conds, trap_cond]
            body_prop = " ∧ ".join(f"({p})" for p in conj_parts)
            branches = []
            for combo in combos:
                witness_tuple = ", ".join(combo)
                branches.append(
                    f"(refine ⟨{witness_tuple}, ?_⟩; first | omega | decide | (simp; done))"
                )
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
    for s_idx, site in enumerate(decl.astSignals.natSubSites[:4]):
        if site.fromLocalDef:
            continue
        if site.localBinders:
            site_binders = list(site.localBinders)
            site_conds = list(dict.fromkeys(site.pathConds))
        else:
            site_binders = list(decl.binders)
            site_conds = list(dict.fromkeys([*prop_hyps, *site.pathConds]))
        trap = f"({site.lhsPretty}) < ({site.rhsPretty})"
        pname = f"_lf_rsub_{idx}_{s_idx}_{_sanitize_ident(decl.declName)}"
        sp = _build_exists_probe(
            pname,
            site_binders,
            site_conds,
            trap,
            f"Nat.sub truncation reachable: {site.lhsPretty} < {site.rhsPretty}",
        )
        if sp is not None:
            specs.append(sp)

    for d_idx, div in enumerate(decl.astSignals.divExprs[:4]):
        if div.fromLocalDef or div.isNonzeroLiteral or div.domainType.strip() not in ("Nat", "ℕ", "Int", "ℤ"):
            continue
        if div.localBinders:
            div_binders = list(div.localBinders)
            div_conds = list(dict.fromkeys(div.pathConds))
        else:
            div_binders = list(decl.binders)
            div_conds = list(dict.fromkeys([*prop_hyps, *div.pathConds]))
        zero_ty = "Int" if div.domainType.strip() in ("Int", "ℤ") else "Nat"
        trap = f"({div.denomPretty}) = (0 : {zero_ty})"
        pname = f"_lf_rdiv_{idx}_{d_idx}_{_sanitize_ident(decl.declName)}"
        sp = _build_exists_probe(
            pname,
            div_binders,
            div_conds,
            trap,
            f"Division by zero reachable: {div.denomPretty} = 0 in `{div.exprPretty}`",
        )
        if sp is not None:
            specs.append(sp)

    return specs


_PRIVATE_AXIOM_PREFIX_RE = re.compile(r"^_private\.(?:[^.]+\.)*\d+\.")


def parse_print_axioms_hits(output: str) -> dict[str, bool]:
    """Parse `#print axioms` output into `{probe_name: proved_without_sorry}`.

    Also records normalized names with Lean 4's `_private.<Module>.<idx>.` prefix stripped so
    probes elaborated inside Lean 4 `module` files (where declarations outside `public section`
    become automatically private) match cleanly.
    """
    results: dict[str, bool] = {}

    def _record(raw_name: str, proved: bool) -> None:
        results[raw_name] = proved
        stripped = _PRIVATE_AXIOM_PREFIX_RE.sub("", raw_name)
        if stripped and stripped != raw_name:
            results[stripped] = proved

    for m in _AXIOM_NONE_RE.finditer(output):
        _record(m.group(1), True)
    for m in _AXIOM_LIST_RE.finditer(output):
        name = m.group(1)
        axioms = [tok.strip() for tok in m.group(2).split(",") if tok.strip()]
        _record(name, "sorryAx" not in axioms)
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


def _parse_plausible_batch_output(
    combined: str,
    line_spans: dict[str, tuple[int, int]],
) -> dict[str, str]:
    """Map `Found a counter-example!` diagnostics back to their owning declaration via line spans."""
    results: dict[str, str] = {}
    if "Found a counter-example!" not in combined:
        return results

    diag_re = re.compile(r"^.*?:(\d+):(\d+):\s*(?:error|warning|info):\s*(.*)$")
    lines = combined.splitlines()
    cur_decl: str | None = None
    i = 0
    while i < len(lines):
        m = diag_re.match(lines[i])
        if m:
            ln = int(m.group(1))
            cur_decl = None
            for dname, (s_l, e_l) in line_spans.items():
                if s_l <= ln <= e_l:
                    cur_decl = dname
                    break
        if "Found a counter-example!" in lines[i]:
            snippet = "\n".join(lines[i : i + 12])
            ce = parse_plausible_counterexample(snippet)
            if ce:
                target_decl = cur_decl
                if target_decl is None and len(line_spans) == 1:
                    target_decl = next(iter(line_spans))
                if target_decl is not None and target_decl not in results:
                    results[target_decl] = ce
        i += 1
    return results


def _run_plausible_batch(
    context_code: str,
    decls: list[DeclIR],
    cwd: Path,
    lake_root: Path | None,
    timeout_s: float,
    extra_lean_path: Path | None = None,
    allow_meta_exec: bool = False,
) -> tuple[dict[str, str], int, str | None]:
    """Run `leanprover-community/plausible` for multiple `sorry` decls in ONE batched invocation.

    Returns `(counterexamples_by_decl, elapsed_ms, note_if_not_clean)`.
    Timeouts and elaboration errors are returned as advisory notes rather than blocking INCOMPLETE.
    """
    if not decls:
        return {}, 0, None
    header = (
        f"{_prepend_import(context_code, 'import Plausible')}\n"
        f"{_PROBE_PREAMBLE}\n"
        "namespace _LeanFaithPlausibleBatch\n\n"
    )
    cur_line = header.count("\n") + 1
    parts = [header]
    line_spans: dict[str, tuple[int, int]] = {}
    for idx, decl in enumerate(decls):
        open_prefix = _extract_module_open_prefix(decl.declName)
        probe_name = f"_lf_plausible_{idx}_{_sanitize_ident(decl.declName)}"
        block = (
            f"{open_prefix}"
            f"private theorem {probe_name} : {decl.prettyType} := by\n"
            f"  plausible\n"
        )
        n_lines = block.count("\n")
        line_spans[decl.declName] = (cur_line, cur_line + max(n_lines - 1, 0))
        parts.append(block + "\n")
        cur_line += n_lines + 1
    parts.append("end _LeanFaithPlausibleBatch\n")
    snippet = "".join(parts)

    res = run_lean_snippet(
        snippet,
        cwd=cwd,
        lake_root=lake_root,
        timeout_s=timeout_s,
        extra_lean_path=extra_lean_path,
        allow_meta_exec=allow_meta_exec,
    )
    combined = f"{res.stdout}\n{res.stderr}"
    ces = _parse_plausible_batch_output(combined, line_spans)
    note: str | None = None
    if res.timed_out:
        note = "plausible_timeout"
    elif not ces and res.returncode != 0:
        low = combined.lower()
        if "unknown identifier" in low or "unknown module" in low or "heartbeat" in low:
            note = "plausible_elaboration_or_heartbeat_error"
    return ces, res.elapsed_ms, note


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
        "private abbrev _lf_typeof.{_lf_u} {α : Sort _lf_u} (_ : α) : Sort _lf_u := α\n\n"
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
    chunk_size: int = 50,
    total_timeout_s: float = 180.0,
    allow_meta_exec: bool = False,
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
    source_text = target.read_text(encoding="utf-8", errors="replace")
    sanitized_source = sanitize_lean_source_for_probe(source_text, allow_meta_exec=allow_meta_exec)
    has_private_decls = bool(_PRIVATE_DECL_RE.search(source_text)) or any(d.isPrivate for d in decls)
    compiled_mod = None if has_private_decls else resolve_compiled_module_name(target, lake_root)
    used_olean = compiled_mod is not None
    effective_chunk_size = max(1, chunk_size)

    use_worker_env = worker_enabled() and not used_olean
    temp_olean_dir: Path | None = None
    if used_olean and compiled_mod is not None:
        context_code = f"import {compiled_mod}\n"
    elif use_worker_env:
        # Persistent worker already has `target`'s elaborated `Environment` in RAM (`fileEnvCache`);
        # no need to re-inline `source_text` or compile a temp `.olean`!
        context_code = ""
    elif not has_private_decls and len(decls) > effective_chunk_size:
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
            context_code = sanitized_source.rstrip() + "\n\n"
    else:
        context_code = sanitized_source.rstrip() + "\n\n"

    try:
        summaries: dict[str, DynamicProbeSummary] = {}
        findings_map: dict[str, list[Finding]] = {}
        specs_by_decl: dict[str, list[_ProbeSpec]] = {}

        use_monotonic_ablation_gate = len(decls) > 15
        deferred_ablation_decls: list[tuple[int, DeclIR]] = []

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

            # Standalone `Prop`-typed `axiom` declarations have no proof body and are already
            # flagged as CRITICAL LSG009 in Layer 1; skip theorem-signature probes cleanly.
            if decl.kind == "axiom":
                s.notes.append("axiom_decl_probes_skipped")
                specs_by_decl[decl.declName] = []
                continue

            # Native kernel MetaM vacuity verdict (handles hygienic macro-generated local defs
            # that cannot be named from external probe source strings without round-trip loss)
            if decl.nativeVacuityProved:
                s.vacuity_checked = True
                s.premises_contradictory = True
                findings_map[decl.declName].append(
                    Finding(
                        rule_id="LSG201",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.CONSTRAINT,
                        sci_category="C-VacuousPremises",
                        title="Vacuous theorem: hypotheses derive False in Lean kernel",
                        detail=(
                            "Lean 4 automatically proved `False` directly on the kernel `Expr` "
                            "(native MetaM delta-expansion + kernel `Meta.check`). Any conclusion "
                            "holds vacuously under these premises."
                        ),
                        evidence="Native kernel MetaM vacuity probe succeeded (zero string round-trip)",
                        machine_verified=True,
                    )
                )
            if decl.hasHygienicLocalDef:
                s.vacuity_checked = True
                s.notes.append("native_metam_probe_used_for_hygienic_local_def")
                specs_by_decl[decl.declName] = []
                continue

            vac = None if decl.nativeVacuityProved else _make_vacuity_probe(decl, idx)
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

            if use_monotonic_ablation_gate:
                ag = _make_ablation_auto_gate(decl, idx)
                if ag is not None:
                    s.ablation_checked = True
                    decl_specs.append(ag)
                    deferred_ablation_decls.append((idx, decl))
            else:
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

            div_guards = _make_div_guard_probes(decl, idx)
            if div_guards:
                decl_specs.extend(div_guards)

            # Layer B General Safety Net: prepend kernel `rfl` round-trip definitional-equality checks
            # BEFORE any whole-statement probes so type/coercion/shadowing drift is caught immediately!
            has_stmt_probes = any(
                sp.kind in ("vacuity", "falsifiability", "triviality", "ablation", "auto_gate")
                for sp in decl_specs
            )
            has_peeled_probes = any(
                sp.kind in ("vacuity", "triviality", "ablation", "auto_gate")
                for sp in decl_specs
            )
            if has_stmt_probes:
                rt_specs = _make_roundtrip_probes(decl, idx, has_peeled_probes=has_peeled_probes)
                decl_specs = [*rt_specs, *decl_specs]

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

        # Group declarations into evenly balanced chunks so parallel waves finish in 1 pass
        # and 1-core CPUs don't pay redundant Lean startup overhead on tiny tail chunks.
        import math
        import os

        cpu_n = max(1, os.cpu_count() or 1)
        max_w = min(4, cpu_n)
        if len(decls) > effective_chunk_size and effective_chunk_size >= 40:
            # Keep chunks <= 85 decls so each chunk finishes well below the 65s per-chunk timeout
            # while evenly balancing across multi-core workers (1 parallel wave for 300 decls).
            num_chunks = max(max_w, math.ceil(len(decls) / 85))
            balanced_chunk_size = math.ceil(len(decls) / num_chunks)
        else:
            balanced_chunk_size = effective_chunk_size

        initial_chunks: list[list[_ProbeSpec]] = []
        for start_i in range(0, len(decls), balanced_chunk_size):
            chunk_decls = decls[start_i : start_i + balanced_chunk_size]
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
                elif use_worker_env:
                    run_kwargs["probe_file"] = target
                if allow_meta_exec:
                    run_kwargs["allow_meta_exec"] = True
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
                        if sp.kind in ("roundtrip", "roundtrip_peeled"):
                            reason = "roundtrip_type_mismatch"
                        elif "heartbeat" in err_text:
                            reason = "max_heartbeats"
                        else:
                            reason = "elaboration_error"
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

        if len(initial_chunks) <= 1 or max_w <= 1:
            chunk_results = [_process_chunk(ch) for ch in initial_chunks]
        else:
            from concurrent.futures import ThreadPoolExecutor

            eff_w = min(len(initial_chunks), max_w)
            with ThreadPoolExecutor(max_workers=eff_w) as pool:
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

        # Pass 2 (only for large files): run leave-one-out ablation ONLY on declarations whose
        # monotonicity `auto_gate` succeeded (and neither vacuity nor triviality already fired).
        if deferred_ablation_decls:
            pass2_specs: list[_ProbeSpec] = []
            for idx, decl in deferred_ablation_decls:
                dname = decl.declName
                ag_spec = next((sp for sp in specs_by_decl[dname] if sp.kind == "auto_gate"), None)
                vac_spec = next((sp for sp in specs_by_decl[dname] if sp.kind == "vacuity"), None)
                triv_spec = next((sp for sp in specs_by_decl[dname] if sp.kind == "triviality"), None)
                if ag_spec is None or not completed_outcomes.get(ag_spec.probe_name, False):
                    continue
                if vac_spec is not None and completed_outcomes.get(vac_spec.probe_name, False):
                    continue
                if triv_spec is not None and completed_outcomes.get(triv_spec.probe_name, False):
                    continue
                abls = _make_ablation_probes(decl, idx)
                if abls:
                    specs_by_decl[dname].extend(abls)
                    pass2_specs.extend(abls)

            if pass2_specs:
                p2_chunks = [
                    pass2_specs[i : i + max(1, balanced_chunk_size * 3)]
                    for i in range(0, len(pass2_specs), max(1, balanced_chunk_size * 3))
                ]
                if len(p2_chunks) <= 1 or max_w <= 1:
                    p2_results = [_process_chunk(ch) for ch in p2_chunks]
                else:
                    from concurrent.futures import ThreadPoolExecutor

                    eff_w2 = min(len(p2_chunks), max_w)
                    with ThreadPoolExecutor(max_workers=eff_w2) as pool:
                        p2_results = list(pool.map(_process_chunk, p2_chunks))
                for loc_out, loc_el, loc_inc, loc_to, loc_ms in p2_results:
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
        by_decl_unguarded_div: dict[str, list[tuple[str, str]]] = {d.declName: [] for d in decls}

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
                elif spec.kind == "div_guard":
                    if not proved:
                        by_decl_unguarded_div[spec.decl_name].append(
                            (spec.meta_label, spec.meta_extra)
                        )
                else:
                    by_decl_simple[spec.decl_name][spec.kind] = proved

        roundtrip_failed_decls: set[str] = {
            d.declName for d in decls if not d.probeTypeVerified and not d.hasHygienicLocalDef
        }
        for d_name, reasons in incomplete_reasons_by_decl.items():
            if "roundtrip_type_mismatch" in reasons:
                roundtrip_failed_decls.add(d_name)
        for d_name in roundtrip_failed_decls:
            if "roundtrip_type_mismatch" not in incomplete_reasons_by_decl[d_name]:
                incomplete_reasons_by_decl[d_name].append("roundtrip_type_mismatch")
            if not any("roundtrip" in p for p in incomplete_probes_by_decl[d_name]):
                incomplete_probes_by_decl[d_name].append("roundtrip")

        for decl in decls:
            dname = decl.declName
            s = summaries[dname]
            f_list = findings_map[dname]
            # Total Safety Net: if the kernel `rfl` round-trip check failed (or Extract.lean could
            # not verify round-trip `isDefEq`), NEVER emit whole-statement `[KERNEL]` findings from
            # potentially drifted re-elaborations — leave the declaration marked `INCOMPLETE`!
            outcomes = {} if dname in roundtrip_failed_decls else by_decl_simple[dname]
            decl_ablation = [] if dname in roundtrip_failed_decls else by_decl_ablation[dname]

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
            elif decl_ablation:
                s.redundant_hypotheses = decl_ablation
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
                        evidence="; ".join(decl_ablation),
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

            if by_decl_unguarded_div[dname]:
                examples = [lbl for lbl, _ in by_decl_unguarded_div[dname][:3]]
                f_list.append(
                    Finding(
                        rule_id="LSG002",
                        layer="L2-probe",
                        severity=Severity.WARN,
                        sci_dimension=SCIDimension.IMPLEMENTATION,
                        sci_category="I-TotalisedDivision",
                        title="Division without confirmed nonzero denominator guard",
                        detail=(
                            "In Lean 4, division by zero evaluates to `0` (totalisation). Could "
                            "not confirm `denom ≠ 0` under the local path context using "
                            "`omega`/`assumption`/`simp_all`; check whether the `denom = 0` "
                            "boundary silently shifts semantics."
                        ),
                        evidence="; ".join(examples),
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
        # Batched into a single deadline-bounded Lean call so best-effort QuickCheck never blows
        # past `total_timeout_s` or turns completed kernel probes into blocking `INCOMPLETE`.
        plausible_ok = enable_plausible and is_plausible_available(
            str(lake_root) if lake_root else None
        )
        if plausible_ok:
            eligible_plausible = [
                decl
                for decl in decls
                if decl.usesSorry
                and decl.kind != "axiom"
                and not summaries[decl.declName].premises_contradictory
                and not summaries[decl.declName].negation_provable
            ]
            if eligible_plausible:
                max_plausible_per_file = 12
                batch_decls = eligible_plausible[:max_plausible_per_file]
                for skipped_decl in eligible_plausible[max_plausible_per_file:]:
                    summaries[skipped_decl.declName].notes.append("plausible_capped")
                rem_budget = deadline - time.monotonic()
                if rem_budget <= 2.0:
                    for decl in batch_decls:
                        summaries[decl.declName].notes.append("plausible_skipped_budget")
                else:
                    plausible_timeout = min(rem_budget, max(timeout_s, 30.0))
                    ces, ce_ms, p_note = _run_plausible_batch(
                        context_code=sanitized_source.rstrip() + "\n\n" if use_worker_env else context_code,
                        decls=batch_decls,
                        cwd=target.parent,
                        lake_root=lake_root,
                        timeout_s=plausible_timeout,
                        extra_lean_path=temp_olean_dir,
                        allow_meta_exec=allow_meta_exec,
                    )
                    per_decl_ms = ce_ms // max(1, len(batch_decls))
                    for decl in batch_decls:
                        s = summaries[decl.declName]
                        s.plausible_checked = True
                        s.elapsed_ms += per_decl_ms
                        ce = ces.get(decl.declName)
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
                        elif p_note:
                            s.notes.append(p_note)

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
    chunk_size: int = 50,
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
