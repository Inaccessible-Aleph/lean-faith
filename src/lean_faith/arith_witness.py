"""Fast (< 1ms) pure-Python Lean 4 arithmetic evaluator & counterexample witness synthesizer.

Used as a zero-FP accelerator for Layer 2 kernel probes (`LSG202` falsifiability and `LSG206`
reachability):
  - Evaluates Lean `Nat` / `Int` / `Bool` arithmetic with EXACT Lean 4 totalisation semantics:
      * `Nat` subtraction truncates at 0: `max(a - b, 0)`
      * `Nat` / `Int` division by 0 returns `0` (and `Int.ediv` / `Nat.div` Euclidean semantics)
      * `Nat` / `Int` modulo by 0 returns `a` (`a % 0 = a`)
  - Synthesizes targeted witness tuples (bounds, midpoints, sum splits, relational offsets,
    modular residues, literal neighbors, and deterministic seeded random samples).
  - EVERY returned witness is STILL certified by the Lean 4 kernel (`#print axioms`) before
    any finding is emitted, guaranteeing 0% false positives.
"""

from __future__ import annotations

import itertools
import random
import re
import unicodedata
from dataclasses import dataclass
from typing import Any

# Token types for recursive-descent Lean arithmetic/Prop parser
_TOKEN_SPEC: list[tuple[str, str]] = [
    ("WS", r"\s+"),
    ("ARROW", r"->|→"),
    ("IFF", r"<->|↔"),
    ("LE", r"<=|≤"),
    ("GE", r">=|≥"),
    ("NE", r"!=|≠"),
    ("AND", r"∧|/\\"),
    ("OR", r"∨|\\/"),
    ("NOT", r"¬"),
    ("LT", r"<"),
    ("GT", r">"),
    ("EQ", r"="),
    ("PLUS", r"\+"),
    ("MINUS", r"-"),
    ("STAR", r"\*"),
    ("SLASH", r"/"),
    ("PERCENT", r"%"),
    ("CARET", r"\^"),
    ("COLON", r":"),
    ("LPAREN", r"\("),
    ("RPAREN", r"\)"),
    ("NUM", r"\d+"),
    ("IDENT", r"[^\W\d][\w'\u2070-\u209f\u00b2\u00b3\u00b9]*"),
]
_TOKEN_RE = re.compile("|".join(f"(?P<{name}>{pat})" for name, pat in _TOKEN_SPEC))

_KEYWORDS = frozenset({"if", "then", "else", "true", "false", "True", "False", "Not", "And", "Or"})
_TYPED_NUM_LIT_RE = re.compile(r"\(\s*(-?\d+)\s*:\s*(?:Nat|ℕ|Int|ℤ)\s*\)")


def _strip_nat_int_lit_types(text: str) -> str:
    """Strip `: Nat`/`: Int` from parenthesized numeric literals ONLY (leaves `: UInt8`/`: Fin` intact)."""
    return _TYPED_NUM_LIT_RE.sub(r"\1", text)


def _is_ident_char(ch: str) -> bool:
    if ch.isalnum() or ch in ("_", "'"):
        return True
    return unicodedata.category(ch) in ("No", "Lm", "Mn")


def _tokenize(expr: str) -> list[tuple[str, str]] | None:
    tokens: list[tuple[str, str]] = []
    pos = 0
    n = len(expr)
    while pos < n:
        m = _TOKEN_RE.match(expr, pos)
        if not m:
            return None
        kind = m.lastgroup
        assert kind is not None
        val = m.group()
        pos = m.end()
        if kind == "WS":
            continue
        if kind == "IDENT" and val in _KEYWORDS:
            tokens.append((f"KW_{val}", val))
        else:
            tokens.append((kind, val))
    return tokens


def _lean_div(a: int, b: int, is_nat: bool) -> int:
    if b == 0:
        return 0
    if is_nat:
        return a // b
    # Lean `Int.ediv` (Euclidean division: remainder always >= 0)
    q, r = divmod(a, b)
    if r < 0:
        q += 1
    return q


def _lean_mod(a: int, b: int, is_nat: bool) -> int:
    if b == 0:
        return a
    if is_nat:
        return a % b
    # Lean `Int.emod` (always in [0, |b|))
    r = a % abs(b)
    return r


def _lean_pow(a: int, b: int) -> int:
    if b < 0:
        return 0
    if b > 60:
        raise OverflowError("exponent too large for fast witness eval")
    res = a**b
    if abs(res) > 10**30:
        raise OverflowError("power result too large")
    return res


class _ArithParser:
    """Recursive-descent parser for computable Lean 4 `Nat`/`Int`/`Bool` expressions & Props."""

    def __init__(self, tokens: list[tuple[str, str]], var_types: dict[str, str]) -> None:
        self.tokens = tokens
        self.pos = 0
        self.var_types = var_types
        # Determine default arithmetic domain (if any var is Int, use Int unless subexpr is pure Nat)
        self.has_int = any(t in ("Int", "ℤ") for t in var_types.values())
        self.all_nat = bool(var_types) and all(t in ("Nat", "ℕ") for t in var_types.values())

    def peek(self) -> tuple[str, str] | None:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def consume(self, expected: str | None = None) -> tuple[str, str]:
        tok = self.peek()
        if tok is None or (expected is not None and tok[0] != expected):
            raise ValueError(f"Expected {expected}, got {tok}")
        self.pos += 1
        return tok

    def parse_full(self) -> tuple[Any, str]:
        node = self.parse_iff()
        if self.pos != len(self.tokens):
            raise ValueError(f"Trailing tokens: {self.tokens[self.pos:]}")
        return node

    def parse_iff(self) -> tuple[Any, str]:
        left, ldom = self.parse_imp()
        while (tok := self.peek()) is not None and tok[0] == "IFF":
            self.consume()
            right, _ = self.parse_imp()
            left = ("iff", left, right)
            ldom = "Prop"
        return left, ldom

    def parse_imp(self) -> tuple[Any, str]:
        left, ldom = self.parse_or()
        if (tok := self.peek()) is not None and tok[0] == "ARROW":
            self.consume()
            right, _ = self.parse_imp()
            return ("imp", left, right), "Prop"
        return left, ldom

    def parse_or(self) -> tuple[Any, str]:
        left, ldom = self.parse_and()
        while (tok := self.peek()) is not None and tok[0] == "OR":
            self.consume()
            right, _ = self.parse_and()
            left = ("or", left, right)
            ldom = "Prop"
        return left, ldom

    def parse_and(self) -> tuple[Any, str]:
        left, ldom = self.parse_not()
        while (tok := self.peek()) is not None and tok[0] == "AND":
            self.consume()
            right, _ = self.parse_not()
            left = ("and", left, right)
            ldom = "Prop"
        return left, ldom

    def parse_not(self) -> tuple[Any, str]:
        if (tok := self.peek()) is not None and tok[0] in ("NOT", "KW_Not"):
            self.consume()
            sub, _ = self.parse_not()
            return ("not", sub), "Prop"
        return self.parse_cmp()

    def parse_cmp(self) -> tuple[Any, str]:
        left, ldom = self.parse_add()
        tok = self.peek()
        if tok is not None and tok[0] in ("LE", "GE", "LT", "GT", "EQ", "NE"):
            op = tok[0]
            self.consume()
            right, _ = self.parse_add()
            return ("cmp", op, left, right), "Prop"
        return left, ldom

    def parse_add(self) -> tuple[Any, str]:
        left, ldom = self.parse_mul()
        while (tok := self.peek()) is not None and tok[0] in ("PLUS", "MINUS"):
            op = tok[0]
            self.consume()
            right, rdom = self.parse_mul()
            if "Int" in (ldom, rdom):
                dom = "Int"
            elif "Nat" in (ldom, rdom):
                dom = "Nat"
            else:
                dom = "Int" if self.has_int else "Nat"
            left = ("bin", op, dom, left, right)
            ldom = dom
        return left, ldom

    def parse_mul(self) -> tuple[Any, str]:
        left, ldom = self.parse_unary()
        while (tok := self.peek()) is not None and tok[0] in ("STAR", "SLASH", "PERCENT"):
            op = tok[0]
            self.consume()
            right, rdom = self.parse_unary()
            if "Int" in (ldom, rdom):
                dom = "Int"
            elif "Nat" in (ldom, rdom):
                dom = "Nat"
            else:
                dom = "Int" if self.has_int else "Nat"
            left = ("bin", op, dom, left, right)
            ldom = dom
        return left, ldom

    def parse_unary(self) -> tuple[Any, str]:
        tok = self.peek()
        if tok is not None and tok[0] == "MINUS":
            self.consume()
            sub, _ = self.parse_unary()
            return ("neg", sub), "Int"
        return self.parse_pow()

    def parse_pow(self) -> tuple[Any, str]:
        base, bdom = self.parse_atom()
        if (tok := self.peek()) is not None and tok[0] == "CARET":
            self.consume()
            exp, _ = self.parse_unary()
            return ("pow", base, exp), bdom
        return base, bdom

    def parse_atom(self) -> tuple[Any, str]:
        tok = self.peek()
        if tok is None:
            raise ValueError("Unexpected EOF")
        kind, val = tok
        if kind == "KW_if":
            self.consume()
            cond, _ = self.parse_iff()
            self.consume("KW_then")
            t_br, tdom = self.parse_iff()
            self.consume("KW_else")
            e_br, edom = self.parse_iff()
            dom = "Int" if "Int" in (tdom, edom) else tdom
            return ("ite", cond, t_br, e_br), dom
        if kind == "LPAREN":
            self.consume()
            inner, idom = self.parse_iff()
            if (ntok := self.peek()) is not None and ntok[0] == "COLON":
                self.consume("COLON")
                ty_tok = self.consume("IDENT")
                ty_name = ty_tok[1]
                if ty_name in ("Nat", "ℕ"):
                    idom = "Nat"
                elif ty_name in ("Int", "ℤ"):
                    idom = "Int"
                elif ty_name == "Bool":
                    idom = "Bool"
                else:
                    # Non-Nat/Int/Bool literal (e.g. UInt8, Fin, Real, BitVec): delegate cleanly to Lean!
                    raise ValueError(f"Unsupported typed literal domain: {ty_name}")
            self.consume("RPAREN")
            return inner, idom
        if kind == "NUM":
            self.consume()
            return ("lit", int(val)), "Lit"
        if kind == "KW_true":
            self.consume()
            return ("lit", True), "Bool"
        if kind == "KW_false":
            self.consume()
            return ("lit", False), "Bool"
        if kind == "KW_True":
            self.consume()
            return ("lit", True), "Prop"
        if kind == "KW_False":
            self.consume()
            return ("lit", False), "Prop"
        if kind == "IDENT":
            if val not in self.var_types:
                raise ValueError(f"Unknown identifier: {val}")
            self.consume()
            vty = self.var_types[val]
            dom = "Nat" if vty in ("Nat", "ℕ") else ("Int" if vty in ("Int", "ℤ") else "Bool")
            return ("var", val), dom
        raise ValueError(f"Unsupported token: {tok}")


def _compile_expr(expr_str: str, var_types: dict[str, str]) -> Any | None:
    tokens = _tokenize(expr_str)
    if not tokens:
        return None
    try:
        node, _ = _ArithParser(tokens, var_types).parse_full()
        return node
    except ValueError:
        return None


def _eval_node(node: Any, env: dict[str, int | bool]) -> Any:
    tag = node[0]
    if tag == "lit":
        return node[1]
    if tag == "var":
        return env[node[1]]
    if tag == "neg":
        return -int(_eval_node(node[1], env))
    if tag == "not":
        return not bool(_eval_node(node[1], env))
    if tag == "and":
        return bool(_eval_node(node[1], env)) and bool(_eval_node(node[2], env))
    if tag == "or":
        return bool(_eval_node(node[1], env)) or bool(_eval_node(node[2], env))
    if tag == "imp":
        return (not bool(_eval_node(node[1], env))) or bool(_eval_node(node[2], env))
    if tag == "iff":
        return bool(_eval_node(node[1], env)) == bool(_eval_node(node[2], env))
    if tag == "ite":
        return _eval_node(node[2], env) if bool(_eval_node(node[1], env)) else _eval_node(node[3], env)
    if tag == "pow":
        return _lean_pow(int(_eval_node(node[1], env)), int(_eval_node(node[2], env)))
    if tag == "bin":
        _, op, dom, lhs, rhs = node
        a = int(_eval_node(lhs, env))
        b = int(_eval_node(rhs, env))
        is_nat = dom == "Nat"
        if op == "PLUS":
            return a + b
        if op == "MINUS":
            return max(0, a - b) if is_nat else (a - b)
        if op == "STAR":
            return a * b
        if op == "SLASH":
            return _lean_div(a, b, is_nat)
        if op == "PERCENT":
            return _lean_mod(a, b, is_nat)
    if tag == "cmp":
        _, op, lhs, rhs = node
        a = _eval_node(lhs, env)
        b = _eval_node(rhs, env)
        if op == "EQ":
            return a == b
        if op == "NE":
            return a != b
        if op == "LE":
            return a <= b
        if op == "GE":
            return a >= b
        if op == "LT":
            return a < b
        if op == "GT":
            return a > b
    raise ValueError(f"Unknown AST node: {tag}")


@dataclass
class ArithSearchResult:
    parsed_ok: bool
    witnesses: list[tuple[str, ...]]


def _format_val(v: int | bool, ty: str) -> str:
    if ty == "Bool":
        return "true" if v else "false"
    iv = int(v)
    if ty in ("Nat", "ℕ"):
        return str(max(0, iv))
    return f"({iv})" if iv < 0 else str(iv)


def _extract_linear_hints(
    prop_texts: list[str],
    var_names: list[str],
    var_types: list[str],
    literals: list[int],
) -> tuple[
    dict[str, int],
    dict[str, int],
    dict[str, int],
    dict[str, bool],
    list[tuple[str, str, int]],
    list[tuple[list[str], int]],
]:
    """Extract unary bounds, `v1 + delta ≤ v2`, and `sum(vars) ≤ cap` hints."""
    num_set = {v for v, t in zip(var_names, var_types, strict=True) if t in ("Nat", "ℕ", "Int", "ℤ")}
    bool_set = {v for v, t in zip(var_names, var_types, strict=True) if t == "Bool"}
    is_nat = {v: (t in ("Nat", "ℕ")) for v, t in zip(var_names, var_types, strict=True)}

    lb: dict[str, int] = {v: 0 for v in num_set if is_nat[v]}
    ub: dict[str, int] = {}
    eq_val: dict[str, int] = {}
    bool_eq: dict[str, bool] = {}
    # `(lo, hi, min_diff)` representing `lo + min_diff ≤ hi`
    rel_edges: list[tuple[str, str, int]] = []
    # `(vars, max_sum)` representing `sum(vars) ≤ max_sum`
    sum_caps: list[tuple[list[str], int]] = []

    id_pat = r"[^\s()≤≥<>≠=+\-*/%:∧∨¬,]+"
    for raw_prop in prop_texts:
        for chunk in raw_prop.split("∧"):
            p = _strip_nat_int_lit_types(re.sub(r"\s+", " ", chunk.strip()))
            while p.startswith("(") and p.endswith(")"):
                p = p[1:-1].strip()
            mb = re.match(rf"^({id_pat})\s*=\s*(true|false)$", p)
            if mb and mb.group(1) in bool_set:
                bool_eq[mb.group(1)] = mb.group(2) == "true"
                continue
            mb2 = re.match(rf"^(true|false)\s*=\s*({id_pat})$", p)
            if mb2 and mb2.group(2) in bool_set:
                bool_eq[mb2.group(2)] = mb2.group(1) == "true"
                continue
            m1 = re.match(rf"^({id_pat})\s*(≤|<=|<|≥|>=|>|=)\s*\(?(-?\d+)\)?$", p)
            if m1 and m1.group(1) in num_set:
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
            m2 = re.match(rf"^\(?(-?\d+)\)?\s*(≤|<=|<|≥|>=|>|=)\s*({id_pat})$", p)
            if m2 and m2.group(3) in num_set:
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
            m3 = re.match(rf"^({id_pat})\s*(≤|<=|<|≥|>=|>)\s*({id_pat})$", p)
            if m3 and m3.group(1) in num_set and m3.group(3) in num_set:
                v1, op, v2 = m3.group(1), m3.group(2), m3.group(3)
                if op in ("≤", "<="):
                    rel_edges.append((v1, v2, 0))
                elif op == "<":
                    rel_edges.append((v1, v2, 1))
                elif op in ("≥", ">="):
                    rel_edges.append((v2, v1, 0))
                elif op == ">":
                    rel_edges.append((v2, v1, 1))
                continue
            # `v1 < v2 + c` / `v1 ≤ v2 + c`
            m_diff = re.match(rf"^({id_pat})\s*(≤|<=|<)\s*({id_pat})\s*\+\s*(\d+)$", p)
            if m_diff and m_diff.group(1) in num_set and m_diff.group(3) in num_set:
                v1, op, v2, c = m_diff.group(1), m_diff.group(2), m_diff.group(3), int(m_diff.group(4))
                # Record as an upper-offset hint (`v1` can exceed `v2` by up to `c - 1` or `c`)
                max_gap = c - 1 if op == "<" else c
                if max_gap >= 1:
                    rel_edges.append((v2, v1, 1))
                continue
            # `v1 + v2 (+ v3 ...) < C` or `≤ C` (general k-variable sum cap!)
            m_sum = re.match(rf"^({id_pat}(?:\s*\+\s*{id_pat})+)\s*(≤|<=|<)\s*(\d+)$", p)
            if m_sum:
                parts = [tok.strip() for tok in m_sum.group(1).split("+")]
                if len(parts) >= 2 and all(tok in num_set for tok in parts):
                    op, c = m_sum.group(2), int(m_sum.group(3))
                    cap = c - 1 if op == "<" else c
                    sum_caps.append((parts, cap))
                    if len(parts) == 2:
                        v1, v2 = parts
                        if v1 in lb:
                            ub[v2] = min(ub.get(v2, cap - lb[v1]), cap - lb[v1])
                        if v2 in lb:
                            ub[v1] = min(ub.get(v1, cap - lb[v2]), cap - lb[v2])

    for _ in range(3):
        for lo_v, hi_v, delta in rel_edges:
            if lo_v in lb:
                lb[hi_v] = max(lb.get(hi_v, lb[lo_v] + delta), lb[lo_v] + delta)
            if hi_v in ub:
                ub[lo_v] = min(ub.get(lo_v, ub[hi_v] - delta), ub[hi_v] - delta)

    return lb, ub, eq_val, bool_eq, rel_edges, sum_caps


def _generate_candidate_envs(
    var_names: list[str],
    var_types: list[str],
    prop_texts: list[str],
    literals: list[int],
) -> list[dict[str, int | bool]]:
    """Build a deterministic ~150-300 candidate pool covering corners, midpoints, splits & random."""
    lb, ub, eq_val, bool_eq, rel_edges, sum_caps = _extract_linear_hints(
        prop_texts, var_names, var_types, literals
    )
    is_nat = {v: (t in ("Nat", "ℕ")) for v, t in zip(var_names, var_types, strict=True)}
    num_vars = [v for v, t in zip(var_names, var_types, strict=True) if t in ("Nat", "ℕ", "Int", "ℤ")]
    bool_vars = [v for v, t in zip(var_names, var_types, strict=True) if t == "Bool"]
    mag = max([abs(c) for c in literals if abs(c) <= 10**12] or [10]) + 1

    base: dict[str, int | bool] = {}
    for v in bool_vars:
        base[v] = bool_eq.get(v, True)
    for v in num_vars:
        if v in eq_val:
            val = eq_val[v]
        elif v in lb:
            val = lb[v]
        elif v in ub:
            val = ub[v] if not is_nat[v] else max(0, ub[v])
        else:
            val = 0
        if is_nat[v] and val < 0:
            val = 0
        base[v] = val

    def _repair_rel(env: dict[str, int | bool]) -> dict[str, int | bool]:
        out = dict(env)
        for _ in range(3):
            for lo_v, hi_v, delta in rel_edges:
                need = int(out[lo_v]) + delta
                if int(out[hi_v]) < need:
                    out[hi_v] = need
        return out

    base = _repair_rel(base)
    pool: list[dict[str, int | bool]] = []
    seen: set[tuple[int | bool, ...]] = set()

    def _push(env: dict[str, int | bool]) -> None:
        key = tuple(env[v] for v in var_names)
        if key not in seen:
            seen.add(key)
            pool.append(env)

    # 1. Small canonical grid (0, 1, 2, -1) & literal neighbors for <= 3 vars
    if len(var_names) <= 3:
        axes: list[list[int | bool]] = []
        for t in var_types:
            if t == "Bool":
                axes.append([False, True])
            elif t in ("Nat", "ℕ"):
                ax = [0, 1, 2]
                for c in literals[:5]:
                    for cand in (c - 1, c, c + 1):
                        if cand >= 0 and cand not in ax:
                            ax.append(cand)
                axes.append(ax[:7])
            else:
                ax = [0, 1, -1, 2, -2]
                for c in literals[:4]:
                    for cand in (c - 1, c, c + 1):
                        if cand not in ax:
                            ax.append(cand)
                axes.append(ax[:7])
        for tup in itertools.product(*axes):
            _push(dict(zip(var_names, tup, strict=True)))
            if len(pool) >= 80:
                break

    # 2. Bound-propagated base, single-var bumps, offsets (+1..+7 for mod/diff), all_up, all_ub, neg
    _push(base)
    for b_v in bool_vars:
        if b_v not in bool_eq:
            flipped = dict(base)
            flipped[b_v] = not bool(flipped[b_v])
            _push(flipped)

    for v in num_vars:
        if v in eq_val:
            continue
        # Test exact literal neighbors (c - 1, c, c + 1) per variable even for >3 vars or large literals
        for c in literals[:8]:
            if abs(c) > 10**12:
                continue
            for cand in (c - 1, c, c + 1):
                if is_nat[v] and cand < 0:
                    continue
                el = dict(base)
                el[v] = cand
                _push(el)
        # Small positive steps (+1..+7) catch modular/difference counterexamples (`n % 7 ≠ 3`, `a < b + 10`)
        for step in (1, 2, 3, 4, 5, 6, 7):
            e = dict(base)
            e[v] = int(e[v]) + step
            _push(e)
            _push(_repair_rel(e))
        if v not in ub:
            e = dict(base)
            e[v] = max(int(e[v]), mag)
            _push(_repair_rel(e))
            e2 = dict(base)
            e2[v] = max(int(e2[v]), mag * 2)
            _push(_repair_rel(e2))
        else:
            e = dict(base)
            e[v] = ub[v]
            _push(e)
            mid = (int(base[v]) + ub[v]) // 2
            if not is_nat[v] or mid >= 0:
                em = dict(base)
                em[v] = mid
                _push(em)
        if not is_nat[v] and v not in lb:
            ed = dict(base)
            ed[v] = min(int(ed[v]), -mag)
            _push(ed)

    # All-up, all-ub, all-midpoint
    all_up = dict(base)
    all_ub = dict(base)
    all_mid = dict(base)
    for v in num_vars:
        if v not in eq_val:
            if v not in ub:
                all_up[v] = max(int(all_up[v]), mag)
            else:
                all_ub[v] = ub[v]
                all_mid[v] = (int(base[v]) + ub[v]) // 2
    _push(_repair_rel(all_up))
    _push(all_ub)
    _push(all_mid)

    # Balanced splits for `v1 + v2 ≤ cap` (e.g. `a + b < 50` -> `(24, 25)` maximizes `a * b`!)
    for svars, cap in sum_caps:
        k = len(svars)
        half = cap // k
        e_bal = dict(base)
        for idx_s, sv in enumerate(svars):
            val = half + (1 if idx_s < (cap % k) else 0)
            if is_nat[sv]:
                val = max(0, val)
            e_bal[sv] = val
        _push(e_bal)
        if k == 2:
            for frac in (0.25, 0.4, 0.5, 0.6, 0.75):
                a_v = max(lb.get(svars[0], 0), int(cap * frac))
                b_v = max(lb.get(svars[1], 0), cap - a_v)
                if a_v + b_v <= cap:
                    ef = dict(base)
                    ef[svars[0]] = a_v
                    ef[svars[1]] = b_v
                    _push(ef)

    # Mixed-sign corners for Int (e.g. `x > -50, x < 50, y > -50 → x * y ≥ -100`)
    int_vars = [v for v in num_vars if not is_nat[v] and v not in eq_val]
    if len(int_vars) >= 2:
        for i_pos in int_vars:
            for i_neg in int_vars:
                if i_pos == i_neg:
                    continue
                emix = dict(base)
                emix[i_pos] = ub.get(i_pos, mag)
                emix[i_neg] = lb.get(i_neg, -mag)
                _push(emix)

    # 3. Deterministic seeded random exploration inside `[lo, hi]` (~90 samples)
    rng = random.Random(2026)
    for _ in range(90):
        env_r: dict[str, int | bool] = {}
        for v in bool_vars:
            env_r[v] = bool_eq[v] if v in bool_eq else rng.choice((False, True))
        for v in num_vars:
            if v in eq_val:
                env_r[v] = eq_val[v]
                continue
            lo = lb.get(v, 0 if is_nat[v] else -min(mag, 200))
            hi = ub.get(v, lo + min(max(mag, 40), 500))
            if hi < lo:
                hi = lo
            env_r[v] = rng.randint(lo, hi)
        _push(env_r)
        if rel_edges:
            _push(_repair_rel(env_r))

    return pool


def find_arith_counterexamples(
    var_names: list[str],
    var_types: list[str],
    prop_texts: list[str],
    conclusion_text: str,
    literals: list[int],
    max_witnesses: int = 3,
) -> ArithSearchResult:
    """Fast pure-Python counterexample search for computable `Nat`/`Int`/`Bool` statements.

    Returns `ArithSearchResult(parsed_ok, witnesses)`:
      - If `parsed_ok=True` and `witnesses` is non-empty: exact counterexamples where all premises
        hold and the conclusion fails!
      - If `parsed_ok=True` and `witnesses=[]`: every candidate in our comprehensive pool satisfied
        the theorem (caller can skip brute-force Lean `refine` grid).
      - If `parsed_ok=False`: statement uses non-arithmetic constructs; caller should fall back to
        standard Lean boundary grid.
    """
    if not var_names or not all(t in ("Nat", "ℕ", "Int", "ℤ", "Bool") for t in var_types):
        return ArithSearchResult(parsed_ok=False, witnesses=[])

    var_map = dict(zip(var_names, var_types, strict=True))
    prem_nodes = []
    for p in prop_texts:
        node = _compile_expr(p, var_map)
        if node is None:
            return ArithSearchResult(parsed_ok=False, witnesses=[])
        prem_nodes.append(node)

    concl_node = _compile_expr(conclusion_text, var_map)
    if concl_node is None:
        return ArithSearchResult(parsed_ok=False, witnesses=[])

    pool = _generate_candidate_envs(var_names, var_types, prop_texts, literals)
    found: list[tuple[str, ...]] = []
    seen_fmt: set[tuple[str, ...]] = set()
    for env in pool:
        try:
            if not all(bool(_eval_node(pn, env)) for pn in prem_nodes):
                continue
            if not bool(_eval_node(concl_node, env)):
                tup = tuple(_format_val(env[v], t) for v, t in zip(var_names, var_types, strict=True))
                if tup not in seen_fmt:
                    seen_fmt.add(tup)
                    found.append(tup)
                    if len(found) >= max_witnesses:
                        break
        except (OverflowError, ValueError, TypeError, ZeroDivisionError):
            continue

    return ArithSearchResult(parsed_ok=True, witnesses=found)


def find_arith_trap_witnesses(
    var_names: list[str],
    var_types: list[str],
    cond_texts: list[str],
    trap_text: str,
    literals: list[int],
    max_witnesses: int = 3,
) -> ArithSearchResult:
    """Fast pure-Python existential witness finder for `LSG206` trap reachability probes.

    Finds concrete tuples satisfying `all(cond_texts) ∧ trap_text` (e.g. `lhs < rhs` or `denom = 0`).
    """
    if not var_names or not all(t in ("Nat", "ℕ", "Int", "ℤ", "Bool") for t in var_types):
        return ArithSearchResult(parsed_ok=False, witnesses=[])

    var_map = dict(zip(var_names, var_types, strict=True))
    cond_nodes = []
    for c in cond_texts:
        node = _compile_expr(c, var_map)
        if node is None:
            return ArithSearchResult(parsed_ok=False, witnesses=[])
        cond_nodes.append(node)

    trap_node = _compile_expr(trap_text, var_map)
    if trap_node is None:
        return ArithSearchResult(parsed_ok=False, witnesses=[])

    pool = _generate_candidate_envs(var_names, var_types, [*cond_texts, trap_text], literals)
    found: list[tuple[str, ...]] = []
    seen_fmt: set[tuple[str, ...]] = set()
    for env in pool:
        try:
            if all(bool(_eval_node(cn, env)) for cn in cond_nodes) and bool(_eval_node(trap_node, env)):
                tup = tuple(_format_val(env[v], t) for v, t in zip(var_names, var_types, strict=True))
                if tup not in seen_fmt:
                    seen_fmt.add(tup)
                    found.append(tup)
                    if len(found) >= max_witnesses:
                        break
        except (OverflowError, ValueError, TypeError, ZeroDivisionError):
            continue

    return ArithSearchResult(parsed_ok=True, witnesses=found)
