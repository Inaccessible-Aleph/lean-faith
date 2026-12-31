"""Static Transitive Dependency-Closure Slicer for multi-file Lean 4 projects.

Instead of naively sorting `dep/**/*.lean` by path length (which can fill token budgets with
unrelated files and drop the actual target declaration or its helper `def`s), this module:
  1. Records each file's Lean module name and explicit `import` list for import-graph precision.
  2. Compacts each `.lean` file (`compact_lean_for_llm`, collapsing imports & helper proof bodies).
  3. Parses declaration blocks (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`,
     `class`, `axiom`, `opaque`) with full Lean 4 Unicode/subscript/prime identifiers, multiline
     `variable`/`open`/`universe`/`local notation` continuations, and clean docstring attachment.
  4. Performs locality- and import-aware BFS from the target declaration(s), pre-reserving root
     budget first and following deep definition chains into a compact, high-signal context window.
"""

from __future__ import annotations

import re
from collections import deque
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path

from lean_faith.audit_result import TargetRef, TargetResolutionStatus
from lean_faith.ir import DeclIR, ReviewConeDef, ReviewConeSummary, compact_lean_for_llm
from lean_faith.target_resolution import (
    TargetIndex,
    build_target_index_from_blocks,
    resolve_targets,
)

# Full Lean 4 identifier character classes: Unicode letters, subscripts/superscripts, primes.
_ID_CONT = r"[\w'\u2070-\u209f\u00b2\u00b3\u00b9]"
_ID_SEG = rf"[^\W\d]{_ID_CONT}*"
_QUAL_ID = rf"{_ID_SEG}(?:\.{_ID_SEG})*"

_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped|meta)\s+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|axiom|opaque)\s+"
    rf"(?P<name>{_QUAL_ID})"
)
_NS_RE = re.compile(rf"^namespace\s+({_QUAL_ID})")
_SEC_RE = re.compile(rf"^(?:noncomputable\s+)?section(?:\s+({_QUAL_ID}))?\s*$")
_END_RE = re.compile(rf"^end(?:\s+({_QUAL_ID}))?\s*$")
_IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)")
_IDENT_RE = re.compile(rf"(?<!{_ID_CONT}){_QUAL_ID}(?!{_ID_CONT})")
# Strip Lean named-argument LHS tokens like `(init := pure ∅)` so `init` is not treated as a def ref
_NAMED_ARG_RE = re.compile(rf"(?<!{_ID_CONT})({_ID_SEG})\s*:=(?!=)")

_DEF_KINDS = frozenset({"def", "abbrev", "structure", "inductive", "class", "axiom", "opaque"})
_THM_KINDS = frozenset({"theorem", "lemma"})
_STANDARD_MATH_NAMES = frozenset(
    {
        "Continuous", "IsContinuous", "Prime", "IsPrime", "Monotone", "StrictMono",
        "Antitone", "StrictAnti", "Convex", "IsCompact", "Compact", "Bounded",
        "BddAbove", "BddBelow", "Converges", "Tendsto", "Limit", "Injective",
        "Surjective", "Bijective", "Differentiable", "Integrable", "Measurable",
        "IsLinear", "LinearMap", "Subgroup", "Ideal", "Connected", "IsOpen",
        "IsClosed", "Even", "Odd", "Coprime", "Symmetric", "Reflexive", "Transitive",
    }
)
_CTX_PREFIXES = ("open ", "variable ", "universe ", "local notation", "scoped notation", "notation ")
_UPPER_SINGLE_VARS = frozenset("ABCDEFGHKLMNOPQRSTUVWXYZ")
_STDLIB_SHORT_NAMES = frozenset(
    {
        "init",
        "pure",
        "bind",
        "map",
        "run",
        "some",
        "none",
        "true",
        "false",
        "val",
        "mk",
        "id",
        "left",
        "right",
        "fst",
        "snd",
        "eval",
        "coeff",
        "getD",
        "toFun",
        "comp",
        "ofFn",
        "zero",
        "one",
        "add",
        "mul",
        "sub",
        "div",
        "neg",
        "inv",
        "pow",
        "mem",
        "ext",
        "eq",
        "le",
        "lt",
        "fun",
        "let",
        "letI",
        "have",
        "show",
        "where",
        "with",
        "match",
        "if",
        "then",
        "else",
        "do",
        "return",
        "by",
        "sorry",
        "Type",
        "Prop",
        "Sort",
        "Set",
        "Fin",
        "Nat",
        "Int",
        "Real",
        "Complex",
        "Bool",
        "Unit",
        "Option",
        "List",
        "Vector",
        "Finset",
        "ZMod",
        "Group",
        "Ring",
        "Field",
        "Module",
        "Additive",
        "Function",
        "Fintype",
        "Finite",
        "DecidableEq",
        "TopologicalSpace",
        "Continuous",
        "Measurable",
        "Integrable",
        "SchwartzMap",
        "EuclideanSpace",
    }
)


@dataclass
class DeclBlock:
    full_name: str
    short_name: str
    kind: str
    file_rel: str
    module_name: str
    context_header: str
    code: str
    namespaces: tuple[str, ...] = ()
    opened_namespaces: tuple[str, ...] = ()
    file_imports: frozenset[str] = field(default_factory=frozenset)


def _extract_imports(raw_text: str) -> frozenset[str]:
    mods: set[str] = set()
    for line in raw_text.splitlines():
        m = _IMPORT_RE.match(line.strip())
        if m:
            mods.add(m.group(1))
    return frozenset(mods)


def _file_rel_to_module(file_rel: str) -> str:
    """Convert `formal/dep/ArkLib/KZG/Basic.lean` -> `ArkLib.KZG.Basic`."""
    p = file_rel.replace("\\", "/")
    if p.endswith(".lean"):
        p = p[:-5]
    for prefix in ("formal/dep/", "formal/", "dep/"):
        if p.startswith(prefix):
            p = p[len(prefix) :]
            break
    return p.replace("/", ".")


def _extract_opened_namespaces(ctx_lines: list[str]) -> tuple[str, ...]:
    opened: list[str] = []
    for entry in ctx_lines:
        flat = " ".join(entry.split())
        if flat.startswith("open scoped "):
            rest = flat[len("open scoped ") :]
        elif flat.startswith("open "):
            rest = flat[len("open ") :]
        else:
            continue
        if " hiding " in rest:
            rest = rest.split(" hiding ", 1)[0]
        if " in " in rest:
            rest = rest.split(" in ", 1)[0]
        for tok in rest.split():
            if tok and tok not in opened:
                opened.append(tok)
    return tuple(opened)


def _parse_file_blocks(
    compacted_text: str,
    file_rel: str,
    module_name: str = "",
    file_imports: frozenset[str] = frozenset(),
) -> list[DeclBlock]:
    """Parse compacted Lean 4 source into declaration blocks with section/namespace-scoped context."""
    lines = compacted_text.splitlines()
    ns_stack: list[str] = []
    # Scope stack of `(kind, name, ctx_lines)` so closed `section` variables never leak and
    # earlier top-level `variable` declarations are never evicted by inner sections.
    scope_stack: list[tuple[str, str, list[str]]] = [("root", "", [])]
    blocks: list[DeclBlock] = []

    cur_kind: str | None = None
    cur_name: str | None = None
    cur_full: str | None = None
    cur_ctx: str = ""
    cur_ns: tuple[str, ...] = ()
    cur_opened: tuple[str, ...] = ()
    cur_buf: list[str] = []
    pending_attrs: list[str] = []
    in_ctx_directive = False
    in_pending_doc = False

    def _active_ctx_lines() -> list[str]:
        merged: list[str] = []
        for _, _, frame_lines in scope_stack:
            merged.extend(frame_lines)
        return merged

    def _flush() -> None:
        nonlocal cur_kind, cur_name, cur_full, cur_ctx, cur_ns, cur_opened, cur_buf
        if cur_kind and cur_name and cur_full and cur_buf:
            code = "\n".join(cur_buf).strip()
            if code:
                blocks.append(
                    DeclBlock(
                        full_name=cur_full,
                        short_name=cur_name.split(".")[-1],
                        kind=cur_kind,
                        file_rel=file_rel,
                        module_name=module_name,
                        context_header=cur_ctx,
                        code=code,
                        namespaces=cur_ns,
                        opened_namespaces=cur_opened,
                        file_imports=file_imports,
                    )
                )
        cur_kind = None
        cur_name = None
        cur_full = None
        cur_ctx = ""
        cur_ns = ()
        cur_opened = ()
        cur_buf = []

    for line in lines:
        stripped = line.strip()
        is_top_level = not line.startswith((" ", "\t"))

        # Multi-line top-level docstring `/-- ... -/` waiting for upcoming declaration
        if in_pending_doc:
            pending_attrs.append(line)
            if "-/" in stripped:
                in_pending_doc = False
            continue

        # Multi-line indented continuation of `variable` / `open` / `universe` / `notation`
        if not is_top_level and in_ctx_directive and cur_kind is None:
            cur_frame = scope_stack[-1][2]
            if stripped and cur_frame:
                cur_frame[-1] = cur_frame[-1] + "\n" + line
            continue

        if is_top_level:
            if not stripped:
                in_ctx_directive = False
                if cur_kind is not None:
                    cur_buf.append(line)
                continue

            m_ns = _NS_RE.match(stripped)
            if m_ns:
                _flush()
                in_ctx_directive = False
                pending_attrs.clear()
                ns_name = m_ns.group(1)
                ns_stack.extend(ns_name.split("."))
                scope_stack.append(("namespace", ns_name, []))
                continue

            m_sec = _SEC_RE.match(stripped)
            if m_sec:
                _flush()
                in_ctx_directive = False
                pending_attrs.clear()
                sec_name = m_sec.group(1) or ""
                scope_stack.append(("section", sec_name, []))
                continue

            if stripped == "mutual":
                _flush()
                in_ctx_directive = False
                pending_attrs.clear()
                scope_stack.append(("mutual", "", []))
                continue

            m_end = _END_RE.match(stripped)
            if m_end:
                _flush()
                in_ctx_directive = False
                pending_attrs.clear()
                end_name = m_end.group(1) or ""
                if end_name:
                    parts = end_name.split(".")
                    if ns_stack and ns_stack[-len(parts) :] == parts:
                        del ns_stack[-len(parts) :]
                    # Pop matching named scope frame (or innermost frame matching suffix)
                    for idx in range(len(scope_stack) - 1, 0, -1):
                        _, fname, _ = scope_stack[idx]
                        if fname == end_name or fname.endswith("." + end_name):
                            del scope_stack[idx:]
                            break
                elif len(scope_stack) > 1:
                    scope_stack.pop()
                continue

            if stripped.startswith(_CTX_PREFIXES) or (
                re.match(r"^(?:include|omit)\s+", stripped)
                and not re.search(r"\bin\s*$", stripped)
            ):
                _flush()
                pending_attrs.clear()
                cur_frame = scope_stack[-1][2]
                cur_frame.append(line.rstrip())
                if len(cur_frame) > 24:
                    del cur_frame[:-24]
                in_ctx_directive = True
                continue

            in_ctx_directive = False

            if stripped.startswith(("public section", "@[expose] public section", "module")):
                _flush()
                pending_attrs.clear()
                continue

            # Top-level docstring `/-- ... -/` belongs to the NEXT declaration
            if stripped.startswith("/--"):
                _flush()
                pending_attrs.append(line)
                if "-/" not in stripped[3:]:
                    in_pending_doc = True
                continue

            # Top-level attributes or `include`/`omit ... in` modifiers precede the next decl
            if (
                (stripped.startswith("@[") and not _DECL_START_RE.match(stripped))
                or re.match(r"^(?:include|omit)\b.*\bin\s*$", stripped)
            ):
                _flush()
                pending_attrs.append(line)
                continue

            m_decl = _DECL_START_RE.match(stripped)
            if m_decl:
                _flush()
                cur_kind = m_decl.group("kind")
                cur_name = m_decl.group("name")
                cur_full = ".".join([*ns_stack, cur_name]) if ns_stack else cur_name
                ns_line = f"namespace {'.'.join(ns_stack)}" if ns_stack else ""
                active_ctx = _active_ctx_lines()[-20:]
                ctx_parts = [p for p in [ns_line, *active_ctx] if p]
                cur_ctx = "\n".join(ctx_parts)
                cur_ns = tuple(ns_stack)
                cur_opened = _extract_opened_namespaces(active_ctx)
                cur_buf = [*pending_attrs, line]
                pending_attrs.clear()
                continue

        if cur_kind is not None:
            cur_buf.append(line)

    _flush()
    return blocks


def _match_root_blocks(
    all_blocks: list[DeclBlock],
    root_decl: str,
    *,
    resolved_target_ids: Sequence[str] | None = None,
    resolved_targets: Sequence[TargetRef] | None = None,
    target_index: TargetIndex | None = None,
) -> list[DeclBlock]:
    """Select explicit root block(s) strictly by resolved ID or strict target resolution.

    Qualified names require exact ``full_name`` match; short names require uniqueness across
    ``all_blocks``. Missing or ambiguous targets never fall back to suffix or first-match guesses.
    """
    matched: list[DeclBlock] = []
    seen_keys: set[tuple[str, str]] = set()

    def _add_block(blk: DeclBlock) -> None:
        key = (blk.file_rel, blk.full_name)
        if key not in seen_keys:
            seen_keys.add(key)
            matched.append(blk)

    idx = target_index or build_target_index_from_blocks(all_blocks)

    if resolved_target_ids is not None:
        for tid in resolved_target_ids:
            entry = idx.entry_for_id(tid)
            if entry is not None and isinstance(entry.decl, DeclBlock):
                _add_block(entry.decl)
        return matched

    if resolved_targets is not None:
        for tref in resolved_targets:
            if tref.path is not None and tref.full_name is not None:
                hits = [
                    b
                    for b in all_blocks
                    if b.file_rel.replace("\\", "/") == tref.path
                    and b.full_name == tref.full_name
                ]
                if len(hits) == 1:
                    _add_block(hits[0])
                    continue
                if len(hits) > 1:
                    continue
            if tref.full_name is not None:
                resolutions, refs = resolve_targets([tref.full_name], idx)
                if resolutions and resolutions[0].status == TargetResolutionStatus.RESOLVED and refs:
                    entry = idx.entry_for_id(refs[0].target_id)
                    if entry is not None and isinstance(entry.decl, DeclBlock):
                        _add_block(entry.decl)
        return matched

    targets = [t.strip() for t in root_decl.split(";") if t.strip()]
    if not targets:
        return []
    resolutions, _ = resolve_targets(targets, idx)
    for res in resolutions:
        if res.status != TargetResolutionStatus.RESOLVED:
            continue
        for tid in res.matched_ids:
            entry = idx.entry_for_id(tid)
            if entry is not None and isinstance(entry.decl, DeclBlock):
                _add_block(entry.decl)
    return matched


def _common_dir_depth(path_a: str, path_b: str) -> int:
    parts_a = path_a.split("/")[:-1]
    parts_b = path_b.split("/")[:-1]
    depth = 0
    for a, b in zip(parts_a, parts_b, strict=False):
        if a == b:
            depth += 1
        else:
            break
    return depth


def _build_transitive_imports(all_blocks: list[DeclBlock]) -> dict[str, set[str]]:
    """Build transitive project-local import closure per file_rel."""
    mod_to_imports: dict[str, frozenset[str]] = {}
    file_to_direct: dict[str, frozenset[str]] = {}
    for b in all_blocks:
        if b.file_rel not in file_to_direct:
            file_to_direct[b.file_rel] = b.file_imports
        if b.module_name and b.module_name not in mod_to_imports:
            mod_to_imports[b.module_name] = b.file_imports

    closure: dict[str, set[str]] = {}
    for frel, direct in file_to_direct.items():
        seen: set[str] = set()
        q: deque[str] = deque(direct)
        while q:
            m = q.popleft()
            if m in seen:
                continue
            seen.add(m)
            for nxt in mod_to_imports.get(m, ()):
                if nxt not in seen:
                    q.append(nxt)
        closure[frel] = seen
    return closure


def _strip_theorem_proof_body(code: str) -> str:
    """Lean Compass asymmetric pruning: strip a theorem/lemma's proof term after top-level `:=`.

    Proof bodies are verified by the Lean kernel and do NOT alter the theorem's statement semantics;
    stripping everything after `:=` prevents proof-only helper lemmas/defs from polluting the cone.
    Skips string literals, line comments (`--`), and nested block comments (`/- ... -/`).
    """
    depth_paren = 0
    depth_brack = 0
    depth_brace = 0
    block_comment = 0
    in_str = False
    i = 0
    n = len(code)
    while i < n:
        ch = code[i]
        if block_comment > 0:
            if ch == "/" and i + 1 < n and code[i + 1] == "-":
                block_comment += 1
                i += 2
                continue
            if ch == "-" and i + 1 < n and code[i + 1] == "/":
                block_comment -= 1
                i += 2
                continue
            i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "-" and i + 1 < n and code[i + 1] == "-":
            nl = code.find("\n", i + 2)
            if nl == -1:
                break
            i = nl + 1
            continue
        if ch == "/" and i + 1 < n and code[i + 1] == "-":
            block_comment = 1
            i += 2
            continue
        if ch == "(":
            depth_paren += 1
        elif ch == ")" and depth_paren > 0:
            depth_paren -= 1
        elif ch == "[":
            depth_brack += 1
        elif ch == "]" and depth_brack > 0:
            depth_brack -= 1
        elif ch in ("{", "⦃"):
            depth_brace += 1
        elif ch in ("}", "⦄") and depth_brace > 0:
            depth_brace -= 1
        elif (
            ch == ":"
            and i + 1 < n
            and code[i + 1] == "="
            and depth_paren == 0
            and depth_brack == 0
            and depth_brace == 0
        ):
            return code[:i]
        i += 1
    return code


def _extract_referenced_tokens(blk: DeclBlock) -> list[str]:
    """Extract referenced Lean identifiers from type/value (pruning theorem proof bodies)."""
    # Remove `/-- ... -/` docstrings before scanning identifiers so prose words don't trigger false deps
    body = re.sub(r"/--.*?-\/", " ", blk.code, flags=re.DOTALL)
    # Lean Compass asymmetry: for theorems/lemmas, scan ONLY the type signature (never proof body);
    # for defs/structures/inductives/classes, scan BOTH type and value/constructor bodies.
    if blk.kind in _THM_KINDS:
        body = _strip_theorem_proof_body(body)
    # Also scan `variable ...` lines from `blk.context_header` (not `open`/`namespace` lines) so
    # custom types introduced in section variables (e.g. `variable {P : PeriodicSpherePacking d}`)
    # are pulled into the transitive dependency closure!
    var_ctx_lines: list[str] = []
    in_var = False
    for cl in blk.context_header.splitlines():
        st = cl.strip()
        if st.startswith("variable "):
            in_var = True
            var_ctx_lines.append(cl)
        elif in_var and cl.startswith((" ", "\t")):
            var_ctx_lines.append(cl)
        else:
            in_var = False
    combined = body + "\n" + "\n".join(var_ctx_lines)
    # Remove named-argument labels `(init := ...)` (keep RHS!)
    combined = _NAMED_ARG_RE.sub(" ", combined)
    # Preserve order of first appearance (typically closest to target signature first)
    seen: set[str] = set()
    ordered: list[str] = []
    for tok in _IDENT_RE.findall(combined):
        if tok == blk.short_name or tok == blk.full_name:
            continue
        if tok not in seen:
            seen.add(tok)
            ordered.append(tok)
    return ordered


def _rank_candidates(
    blk: DeclBlock,
    tok: str,
    defs_by_full: dict[str, list[DeclBlock]],
    defs_by_short: dict[str, list[DeclBlock]],
    trans_imports: dict[str, set[str]],
) -> list[tuple[int, DeclBlock]]:
    """Rank candidate local definitions matching `tok` by Lean scoping & module locality."""
    short_tok = tok.split(".")[-1]
    is_qualified = "." in tok
    blk_imports = blk.file_imports
    blk_trans_imports = trans_imports.get(blk.file_rel, set())

    # Candidate namespace prefixes active at `blk`
    active_prefixes: list[str] = []
    for i in range(len(blk.namespaces), 0, -1):
        active_prefixes.append(".".join(blk.namespaces[:i]))
    active_prefixes.extend(blk.opened_namespaces)

    scored: list[tuple[int, DeclBlock]] = []
    seen_keys: set[tuple[str, str]] = set()

    def _add(cand: DeclBlock, priority: int) -> None:
        key = (cand.file_rel, cand.full_name)
        if key not in seen_keys:
            seen_keys.add(key)
            scored.append((priority, cand))

    # 1. Exact full_name match (guard 1-letter uppercase type vars against unimported distant files)
    for c in defs_by_full.get(tok, ()):
        if tok in _UPPER_SINGLE_VARS and c.file_rel != blk.file_rel and c.module_name not in blk_trans_imports:
            continue
        _add(c, 0)

    # 2. Scoped match under current namespace or opened namespace (`ns.tok`)
    for pref in active_prefixes:
        scoped_name = f"{pref}.{tok}"
        for c in defs_by_full.get(scoped_name, ()):
            _add(c, 1)

    # 3. Qualified suffix match (e.g. `RealIntegrals.J₁'` -> `MagicFunction.b.RealIntegrals.J₁'`)
    if is_qualified:
        for c in defs_by_short.get(short_tok, ()):
            if c.full_name.endswith("." + tok):
                _add(c, 1)

    # 4. Short-name matches ranked by locality & import graph
    short_cands = defs_by_short.get(short_tok, ())
    if short_cands:
        # Guard against generic stdlib/keyword names and 1-letter uppercase type vars in distant files
        is_generic = short_tok in _STDLIB_SHORT_NAMES
        is_single_upper = short_tok in _UPPER_SINGLE_VARS

        for c in short_cands:
            same_file = c.file_rel == blk.file_rel
            direct_imp = bool(c.module_name and c.module_name in blk_imports)
            trans_imp = bool(c.module_name and c.module_name in blk_trans_imports)
            ns_opened = any(
                c.full_name.startswith(pref + ".") for pref in active_prefixes if pref
            )
            dir_depth = _common_dir_depth(blk.file_rel, c.file_rel)

            if same_file:
                if not is_generic:
                    _add(c, 2)
            elif direct_imp and ns_opened:
                _add(c, 2)
            elif direct_imp:
                if not is_generic and not is_single_upper:
                    _add(c, 3)
            elif trans_imp and ns_opened:
                if not is_generic:
                    _add(c, 3)
            elif trans_imp:
                if not is_generic and not is_single_upper:
                    _add(c, 4)
            elif ns_opened and not is_generic:
                _add(c, 4)
            elif not is_qualified and not is_generic and not is_single_upper and dir_depth >= 2:
                _add(c, 5)
            elif (
                not is_qualified
                and not is_generic
                and not is_single_upper
                and len(short_tok) >= 4
                and not blk_imports
            ):
                # Fallback when files have no explicit local imports (e.g., synthetic fixtures)
                _add(c, 6)

    if not scored:
        return []

    scored.sort(
        key=lambda item: (
            item[0],
            -_common_dir_depth(blk.file_rel, item[1].file_rel),
            len(item[1].code),
        )
    )
    # If we found high-confidence local/scoped/imported matches (<= 3), drop noisy distant matches
    best_prio = scored[0][0]
    if best_prio <= 2:
        scored = [s for s in scored if s[0] <= 3]
    elif best_prio <= 4:
        scored = [s for s in scored if s[0] <= 4]
    return scored[:3]


def _render_chunk_size(blk: DeclBlock, seen_ctx: dict[str, str]) -> int:
    ctx_len = 0
    if blk.context_header and seen_ctx.get(blk.file_rel) != blk.context_header:
        ctx_len = len(blk.context_header) + 1
    return len(f"-- {blk.file_rel} :: {blk.full_name}\n") + ctx_len + len(blk.code) + 2


def parse_single_file_blocks(file_path: Path) -> list[DeclBlock]:
    """Parse a single standalone `.lean` file without recursively scanning its parent directory."""
    if not file_path.is_file():
        return []
    raw = file_path.read_text(encoding="utf-8", errors="replace").strip()
    if not raw:
        return []
    file_imports = _extract_imports(raw)
    comp = compact_lean_for_llm(raw, strip_docstrings=False)
    rel = file_path.name
    mod_name = _file_rel_to_module(rel)
    return _parse_file_blocks(comp, rel, module_name=mod_name, file_imports=file_imports)


def parse_project_blocks(formal_dir: Path, proj_root: Path) -> list[DeclBlock]:
    """Parse all `.lean` files under `formal_dir` (excluding `.lake`/`.git`/`.venv`) into `DeclBlock`s."""
    if not formal_dir.is_dir():
        return []
    skip_dirs = frozenset({".lake", ".lean-faith-cache", ".git", ".venv", "venv", "node_modules"})
    lean_files = sorted(
        lf
        for lf in formal_dir.rglob("*.lean")
        if not any(part in skip_dirs for part in lf.relative_to(formal_dir).parts)
    )
    all_blocks: list[DeclBlock] = []
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8", errors="replace").strip()
        if not raw:
            continue
        file_imports = _extract_imports(raw)
        comp = compact_lean_for_llm(raw, strip_docstrings=False)
        rel = lf.relative_to(proj_root).as_posix()
        mod_name = _file_rel_to_module(rel)
        all_blocks.extend(_parse_file_blocks(comp, rel, module_name=mod_name, file_imports=file_imports))
    return all_blocks


def build_decl_slice_with_defs(decl: DeclIR, *, strip_docstrings: bool = True) -> str:
    """Build a single Lean slice combining ``decl.localDefs`` and ``decl.prettyType``.

    Both the numeric falsifier trigger and execution consume this exact text so
    multi-def chains referenced by ``localDefs`` are never silently dropped.
    """
    parts: list[str] = []
    seen_defs: set[tuple[str, str, str, str]] = set()
    for ld in decl.localDefs:
        key = (ld.name, ld.kind, ld.prettyType, ld.prettyBody)
        if key in seen_defs:
            continue
        seen_defs.add(key)
        kind = (ld.kind or "def").strip()
        if kind not in _DEF_KINDS:
            kind = "def"
        sig = (ld.prettyType or "").strip()
        body = (ld.prettyBody or "").strip()
        if kind in ("structure", "inductive", "class"):
            if body:
                if body.startswith((kind, "where", "|")):
                    header = f"{kind} {ld.name}" + (f" : {sig}" if sig else "")
                    parts.append(f"{header} {body}" if not body.startswith(kind) else body)
                else:
                    header = f"{kind} {ld.name}" + (f" : {sig}" if sig else "")
                    parts.append(f"{header} := {body}")
            elif sig:
                parts.append(f"{kind} {ld.name} : {sig}")
            else:
                parts.append(f"{kind} {ld.name}")
        elif body:
            if sig:
                parts.append(f"{kind} {ld.name} : {sig} := {body}")
            else:
                parts.append(f"{kind} {ld.name} := {body}")
        elif sig:
            parts.append(f"{kind} {ld.name} : {sig}")
        else:
            parts.append(f"{kind} {ld.name}")

    decl_text = (decl.prettyType or "").strip()
    if decl_text:
        decl_kind = (decl.kind or "theorem").strip()
        if re.match(
            r"^(?:theorem|lemma|def|abbrev|structure|inductive|class|axiom|opaque|example)\b",
            decl_text,
        ) or decl_text.startswith("-- Root declaration"):
            parts.append(decl_text)
        else:
            parts.append(f"{decl_kind} {decl.declName} : {decl_text}")

    combined = "\n\n".join(parts)
    return compact_lean_for_llm(combined, strip_docstrings=strip_docstrings)


def extract_review_cone_from_blocks(
    all_blocks: list[DeclBlock],
    root_decl: str,
    max_chars: int = 14000,
    max_depth: int = 10,
    *,
    resolved_target_ids: Sequence[str] | None = None,
    resolved_targets: Sequence[TargetRef] | None = None,
    target_index: TargetIndex | None = None,
) -> tuple[str | None, ReviewConeSummary | None]:
    """Compute Lean Compass asymmetric review cone + compression metrics from parsed project blocks."""
    if not all_blocks:
        return None, None

    roots = _match_root_blocks(
        all_blocks,
        root_decl,
        resolved_target_ids=resolved_target_ids,
        resolved_targets=resolved_targets,
        target_index=target_index,
    )
    if not roots:
        return None, None

    # Index project-local semantic definitions ONLY (theorems are kernel-checked & pruned!)
    defs_by_full: dict[str, list[DeclBlock]] = {}
    defs_by_short: dict[str, list[DeclBlock]] = {}
    total_defs = 0
    total_thms = 0
    for b in all_blocks:
        if b.kind in _DEF_KINDS:
            total_defs += 1
            defs_by_full.setdefault(b.full_name, []).append(b)
            defs_by_short.setdefault(b.short_name, []).append(b)
        elif b.kind in _THM_KINDS:
            total_thms += 1

    trans_imports = _build_transitive_imports(all_blocks)

    # Pre-reserve budget for ALL root declarations so targets are NEVER truncated or evicted
    visited: set[tuple[str, str]] = set()
    root_blocks: list[DeclBlock] = []
    deps_blocks_with_depth: list[tuple[DeclBlock, int]] = []
    seen_ctx: dict[str, str] = {}
    reserved_chars = len(f"-- TARGET DECLARATION UNDER REVIEW: {root_decl}\n\n") + 90

    queue: deque[tuple[DeclBlock, int]] = deque()
    for r in roots:
        key = (r.file_rel, r.full_name)
        visited.add(key)
        root_blocks.append(r)
        reserved_chars += _render_chunk_size(r, seen_ctx)
        if r.context_header:
            seen_ctx[r.file_rel] = r.context_header
        queue.append((r, 0))

    total_chars = reserved_chars

    while queue and total_chars < max_chars:
        blk, depth = queue.popleft()
        if depth > 0:
            chunk_sz = _render_chunk_size(blk, seen_ctx)
            if total_chars + chunk_sz > max_chars:
                continue
            deps_blocks_with_depth.append((blk, depth))
            total_chars += chunk_sz
            if blk.context_header:
                seen_ctx[blk.file_rel] = blk.context_header

        if depth >= max_depth:
            continue

        # Collect and sort all neighbor candidates across all tokens of `blk` by priority & locality
        tokens = _extract_referenced_tokens(blk)
        ranked_neighbors: list[tuple[int, int, DeclBlock]] = []
        for tok_idx, tok in enumerate(tokens):
            for prio, cand in _rank_candidates(blk, tok, defs_by_full, defs_by_short, trans_imports):
                ranked_neighbors.append((prio, tok_idx, cand))

        root_ref_file = roots[0].file_rel
        ranked_neighbors.sort(
            key=lambda x: (
                -_common_dir_depth(root_ref_file, x[2].file_rel),
                x[0],
                -_common_dir_depth(blk.file_rel, x[2].file_rel),
                x[1],
            )
        )

        for _, _, nb in ranked_neighbors:
            nkey = (nb.file_rel, nb.full_name)
            if nkey not in visited:
                visited.add(nkey)
                queue.append((nb, depth + 1))

    deps_blocks = [b for b, _ in deps_blocks_with_depth]
    effective_root_label = "; ".join(b.full_name for b in root_blocks) if (resolved_targets or resolved_target_ids) else root_decl
    rendered_parts: list[str] = [f"-- TARGET DECLARATION UNDER REVIEW: {effective_root_label}"]
    emitted_ctx: dict[str, str] = {}
    for label, group in [
        ("TRANSITIVE LOCAL DEFINITIONS", deps_blocks),
        ("TARGET DECLARATION(S)", root_blocks),
    ]:
        if not group:
            continue
        rendered_parts.append(f"-- === {label} ===")
        for blk in group:
            ctx = ""
            if blk.context_header and emitted_ctx.get(blk.file_rel) != blk.context_header:
                ctx = blk.context_header + "\n"
                emitted_ctx[blk.file_rel] = blk.context_header
            rendered_parts.append(f"-- {blk.file_rel} :: {blk.full_name}\n{ctx}{blk.code}")

    total_project_decls = len(all_blocks)
    cone_nodes = len(root_blocks) + len(deps_blocks)
    root_thms = sum(1 for r in root_blocks if r.kind in _THM_KINDS)
    pruned_thms = max(0, total_thms - root_thms)
    compression = (
        round(max(0.0, 1.0 - (cone_nodes / total_project_decls)), 4)
        if total_project_decls > 0
        else 0.0
    )
    key_defs = [
        ReviewConeDef(
            name=b.full_name,
            kind=b.kind,
            file=b.file_rel,
            depth=d,
            shadows_standard=b.short_name in _STANDARD_MATH_NAMES,
        )
        for b, d in deps_blocks_with_depth
    ]
    summary = ReviewConeSummary(
        root_decl=effective_root_label,
        total_project_decls=total_project_decls,
        total_project_defs=total_defs,
        pruned_theorem_count=pruned_thms,
        review_cone_nodes=cone_nodes,
        compression_ratio=compression,
        key_local_defs=key_defs,
    )
    return "\n\n".join(rendered_parts).strip(), summary


def extract_review_cone(
    formal_dir: Path,
    proj_root: Path,
    root_decl: str,
    max_chars: int = 14000,
    max_depth: int = 10,
    *,
    resolved_target_ids: Sequence[str] | None = None,
    resolved_targets: Sequence[TargetRef] | None = None,
    target_index: TargetIndex | None = None,
) -> tuple[str | None, ReviewConeSummary | None]:
    """Build Lean Compass asymmetric review cone + summary metrics across `formal_dir`."""
    all_blocks = parse_project_blocks(formal_dir, proj_root)
    return extract_review_cone_from_blocks(
        all_blocks,
        root_decl,
        max_chars=max_chars,
        max_depth=max_depth,
        resolved_target_ids=resolved_target_ids,
        resolved_targets=resolved_targets,
        target_index=target_index,
    )


def extract_project_dep_closure(
    formal_dir: Path,
    proj_root: Path,
    root_decl: str,
    max_chars: int = 14000,
    max_depth: int = 10,
) -> str | None:
    """Build a compact, target-centered transitive dependency closure across `formal/**/*.lean`."""
    rendered, _ = extract_review_cone(
        formal_dir, proj_root, root_decl, max_chars=max_chars, max_depth=max_depth
    )
    return rendered
