"""Pure Lean 4 Layer 2 dynamic-probe synthesis and boundary witness builders.

Extracted from `dynamic_probes.py` to separate pure probe-code generation from Lean
execution, Plausible batching, axiom-output parsing, and finding classification.
"""

from __future__ import annotations

import itertools
import re
import unicodedata
from dataclasses import dataclass

from lean_faith.arith_witness import find_arith_counterexamples, find_arith_trap_witnesses
from lean_faith.ir import DeclIR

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


def _extract_module_open_prefix(decl_or_name: DeclIR | str) -> str:
    if isinstance(decl_or_name, DeclIR):
        if decl_or_name.openNamespace is not None:
            ns = decl_or_name.openNamespace.strip()
            return f"open {ns} in\n" if ns else ""
        decl_name = decl_or_name.declName
    else:
        decl_name = decl_or_name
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
    open_prefix = _extract_module_open_prefix(decl)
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
    open_prefix = _extract_module_open_prefix(decl)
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
    open_prefix = _extract_module_open_prefix(decl)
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


def _probe_without_hypotheses(decl: DeclIR, removed: set[int], tactics: str) -> tuple[str, str]:
    """Elaborate implicit dependencies before asking Lean to remove premises.

    For example, the printed target `xs[i]` silently uses a bound proof. If
    `clear` fails, no tactic may try to prove the goal with that proof in scope.
    The usual sorryAx sentinel then records an unsuccessful proof attempt.
    """
    binders = []
    names = []
    for i, b in enumerate(decl.binders):
        if i in removed:
            if not _is_valid_lean_ident(b.name):
                # Anonymous, non-dependent arrows have no name to clear.
                continue
            names.append(b.name)
        binders.append(_format_binder(b.name, b.prettyType, b.binderKind))
    if names:
        tactics = f"first | (clear {' '.join(reversed(names))}; ({tactics}))"
    return " ".join(binders), f"{tactics} | sorry"


def _make_triviality_probe(decl: DeclIR, idx: int) -> _ProbeSpec | None:
    if decl.conclusionIsFalse or decl.conclusionIsNot:
        return None
    prop_indices = {i for i, b in enumerate(decl.binders) if b.isProp and not b.isInstance}
    if not prop_indices:
        return None
    has_open_val = any(not b.isProp and not b.isInstance for b in decl.binders)
    binders_str, triv_tac = _probe_without_hypotheses(
        decl,
        prop_indices,
        "first | rfl | trivial | omega | (simp; done)"
        if has_open_val
        else "first | rfl | trivial | omega | decide | (simp; done)",
    )
    probe_name = f"_lf_triv_{idx}_{_sanitize_ident(decl.declName)}"
    open_prefix = _extract_module_open_prefix(decl)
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
    open_prefix = _extract_module_open_prefix(decl)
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
    tactics = (
        "first | rfl | trivial | assumption | omega | (simp; done)"
        if has_open_val
        else "first | rfl | trivial | assumption | omega | decide | (simp; done)"
    )
    open_prefix = _extract_module_open_prefix(decl)
    specs: list[_ProbeSpec] = []
    for drop_pos, drop_i in enumerate(prop_indices):
        dropped = decl.binders[drop_i]
        binders_str, abl_tac = _probe_without_hypotheses(decl, {drop_i}, tactics)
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

    open_prefix = _extract_module_open_prefix(decl)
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

    open_prefix = _extract_module_open_prefix(decl)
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

        open_prefix = _extract_module_open_prefix(decl)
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


