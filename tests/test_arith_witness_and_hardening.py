"""Unit tests for arithmetic witness synthesizer and cross-module hardening fixes."""

from __future__ import annotations

import os
import time
from pathlib import Path

from lean_faith.arith_witness import (
    _lean_div,
    _lean_mod,
    find_arith_counterexamples,
    find_arith_trap_witnesses,
)
from lean_faith.config import parse_inline_suppressions
from lean_faith.dep_slicer import _parse_file_blocks, _strip_theorem_proof_body
from lean_faith.equiv import _strip_leading_decl_wrapper
from lean_faith.ir import AuditReport
from lean_faith.lean_runner import resolve_compiled_module_name
from lean_faith.num_falsifier import validate_python_sandbox_ast
from lean_faith.providers import extract_json_object
from lean_faith.report import render_sarif
from lean_faith.witness_lifter import _axioms_are_pure


def test_arith_witness_lean_semantics_and_hard_counterexamples() -> None:
    """Verify exact Lean 4 Int Euclidean div/mod, Nat.sub truncation, and multi-var counterexamples."""
    # Lean 4 Int `/` and `%` are Euclidean (remainder in [0, |b|))
    assert _lean_div(-1, 2, False) == -1
    assert _lean_mod(-1, 2, False) == 1
    assert _lean_div(-5, 2, False) == -3
    assert _lean_mod(-5, 2, False) == 1
    assert _lean_div(5, -2, False) == -2
    assert _lean_mod(5, -2, False) == 1
    assert _lean_div(7, 0, True) == 0
    assert _lean_mod(7, 0, True) == 7

    # Sum-constrained nonlinear false statement: a > 5, b > 5, a + b < 50 -> a * b < 200
    r_sum = find_arith_counterexamples(
        ["a", "b"], ["Nat", "Nat"], ["a > 5", "b > 5", "a + b < 50"], "a * b < 200", [5, 50, 200]
    )
    assert r_sum.parsed_ok and len(r_sum.witnesses) >= 1
    a, b = int(r_sum.witnesses[0][0]), int(r_sum.witnesses[0][1])
    assert a > 5 and b > 5 and a + b < 50 and a * b >= 200

    # Difference-constrained false statement: a > 100, b > 100, a < b + 10 -> a ≤ b
    r_diff = find_arith_counterexamples(
        ["a", "b"], ["Nat", "Nat"], ["a > 100", "b > 100", "a < b + 10"], "a ≤ b", [100, 10]
    )
    assert r_diff.parsed_ok and len(r_diff.witnesses) >= 1
    a, b = int(r_diff.witnesses[0][0]), int(r_diff.witnesses[0][1])
    assert a > 100 and b > 100 and a < b + 10 and a > b

    # Modular false statement: n > 100 -> n % 7 ≠ 3
    r_mod = find_arith_counterexamples(["n"], ["Nat"], ["n > 100"], "n % 7 ≠ 3", [100, 7, 3])
    assert r_mod.parsed_ok and len(r_mod.witnesses) >= 1
    assert int(r_mod.witnesses[0][0]) > 100 and int(r_mod.witnesses[0][0]) % 7 == 3

    # True statement returns parsed_ok=True and empty witnesses
    r_true = find_arith_counterexamples(
        ["a", "b"], ["Nat", "Nat"], ["b ≤ a"], "a - b + b = a", []
    )
    assert r_true.parsed_ok and r_true.witnesses == []

    # Large-bound Nat.sub trap reachability
    r_trap = find_arith_trap_witnesses(
        ["a", "b"], ["Nat", "Nat"], ["a > 50", "b > 100"], "a < b", [50, 100]
    )
    assert r_trap.parsed_ok and len(r_trap.witnesses) >= 1
    a, b = int(r_trap.witnesses[0][0]), int(r_trap.witnesses[0][1])
    assert a > 50 and b > 100 and a < b

    # Unsupported custom identifier cleanly returns parsed_ok=False
    r_unk = find_arith_counterexamples(["n"], ["Nat"], [], "MyCustomPred n", [])
    assert not r_unk.parsed_ok


def test_equiv_strip_leading_decl_wrapper_handles_typed_and_unicode_binders() -> None:
    assert _strip_leading_decl_wrapper("theorem foo (n : Nat) : n + 0 = n := rfl") == "∀ (n : Nat), n + 0 = n"
    assert _strip_leading_decl_wrapper("theorem α_eq (α' : Nat) : α' = α' := rfl") == "∀ (α' : Nat), α' = α'"
    assert (
        _strip_leading_decl_wrapper("private lemma bar (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by omega")
        == "∀ (a b : Nat) (h : a ≤ b), a ≤ b + 1"
    )
    assert _strip_leading_decl_wrapper("example (n : Nat) : n = n := rfl") == "∀ (n : Nat), n = n"
    assert _strip_leading_decl_wrapper("∀ n : Nat, n = n") == "∀ n : Nat, n = n"


def test_inline_suppressions_unicode_long_docstrings_and_namespace_isolation() -> None:
    src = """
-- lean-faith: ignore LSG001
theorem α_unicode_sub (a b : Nat) : a - b = 0 := sorry

-- lean-faith: ignore LSG001
/--
Line 1
Line 2
Line 3
Line 4
Line 5
Line 6
Line 7
Line 8
-/
theorem long_doc_thm (a b : Nat) : a - b = 0 := sorry

namespace Foo
-- lean-faith: ignore LSG001
theorem shared (a b : Nat) : a - b = 0 := sorry
end Foo

namespace Bar
theorem shared (a b : Nat) : a - b = 0 := sorry
end Bar
"""
    sup = parse_inline_suppressions(src)
    assert sup.is_suppressed("α_unicode_sub", "LSG001") is True
    assert sup.is_suppressed("long_doc_thm", "LSG001") is True
    assert sup.is_suppressed("Foo.shared", "LSG001") is True
    assert sup.is_suppressed("Bar.shared", "LSG001") is False


def test_witness_lifter_axioms_are_pure_requires_explicit_print_axioms() -> None:
    assert _axioms_are_pure("", "foo") is False
    assert _axioms_are_pure("some unrelated output", "foo") is False
    assert _axioms_are_pure("'foo' does not depend on any axioms", "foo") is True
    assert _axioms_are_pure("'foo' depends on axioms: [propext, Classical.choice]", "foo") is True
    assert _axioms_are_pure("'foo' depends on axioms: [propext, sorryAx]", "foo") is False
    assert _axioms_are_pure("'foo' depends on axioms: [Lean.ofReduceBool]", "foo") is False


def test_sandbox_ast_blocks_shift_pow_and_seq_mul_dos() -> None:
    for bad_code in (
        "x = 1 << 100000000",
        "x = pow(10, 10000000)",
        "x = 'a' * 100000000",
        "x = [0] * 100000000",
    ):
        ok, _ = validate_python_sandbox_ast(bad_code)
        assert ok is False, f"Expected AST sandbox to reject: {bad_code}"

    ok_good, _ = validate_python_sandbox_ast("x = pow(2, 10)\ny = 1 << 8\nz = [0] * 100")
    assert ok_good is True


def test_resolve_compiled_module_name_rejects_stale_olean(tmp_path: Path) -> None:
    proj = tmp_path / "MiniLake"
    proj.mkdir()
    (proj / "lakefile.toml").write_text('name = "mini"\n', encoding="utf-8")
    src = proj / "Foo.lean"
    src.write_text("theorem t : True := trivial\n", encoding="utf-8")
    olean = proj / ".lake" / "build" / "lib" / "lean" / "Foo.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    olean.write_bytes(b"olean")

    now = time.time()
    os.utime(src, (now - 20, now - 20))
    os.utime(olean, (now, now))
    assert resolve_compiled_module_name(src, proj) == "Foo"

    # Editing source after `.olean` build must invalidate `.olean` reuse
    os.utime(src, (now + 20, now + 20))
    assert resolve_compiled_module_name(src, proj) is None


def test_arith_witness_mixed_nat_int_huge_lit_and_three_var_sum_cap() -> None:
    """Wave 4 regressions: mixed Nat+Int preserves Nat.sub; >10^6 literals; k-var sum caps."""
    r_mix = find_arith_counterexamples(
        ["a", "b", "z"], ["Nat", "Nat", "Int"], [], "a - b + b = a ∧ z = z", []
    )
    assert r_mix.parsed_ok and len(r_mix.witnesses) >= 1
    assert int(r_mix.witnesses[0][0]) < int(r_mix.witnesses[0][1])

    r_huge = find_arith_counterexamples(
        ["n"], ["Nat"], ["n > 1000000"], "n < 5000000", [1000000, 5000000]
    )
    assert r_huge.parsed_ok and len(r_huge.witnesses) >= 1
    assert int(r_huge.witnesses[0][0]) >= 5000000

    r_3sum = find_arith_counterexamples(
        ["a", "b", "c"],
        ["Nat", "Nat", "Nat"],
        ["a > 2", "b > 2", "c > 2", "a + b + c < 40"],
        "a * b * c < 1000",
        [2, 40, 1000],
    )
    assert r_3sum.parsed_ok and len(r_3sum.witnesses) >= 1
    a, b, c = (int(x) for x in r_3sum.witnesses[0])
    assert a > 2 and b > 2 and c > 2 and a + b + c < 40 and a * b * c >= 1000


def test_dep_slicer_strings_mutual_and_providers_braced_prose_and_sarif_errors() -> None:
    """Wave 4 regressions across dep_slicer, providers, and SARIF error propagation."""
    import json

    stripped = _strip_theorem_proof_body('theorem t (s : String) : s = "a := b" := rfl')
    assert '"a := b"' in stripped and "rfl" not in stripped

    mut_src = (
        "namespace Foo\nvariable (x : Nat)\nmutual\n"
        "def f (n : Nat) : Nat := g n\ndef g (n : Nat) : Nat := f n\nend\n"
        "theorem after_mutual : x = x := rfl\nend Foo\n"
    )
    blks = _parse_file_blocks(mut_src, "Mut.lean")
    after_blk = next(b for b in blks if b.short_name == "after_mutual")
    assert "variable (x : Nat)" in after_blk.context_header

    prose = 'Note that {x | x > 0} is nonempty.\n{"verdict": "ALIGNED", "summary": "ok"}\nTrailing {a, b}.'
    assert extract_json_object(prose) == {"verdict": "ALIGNED", "summary": "ok"}

    err_rep = AuditReport(target="Broken.lean", errors=["Lean elaboration failed with errors"])
    sarif = json.loads(render_sarif(err_rep))
    assert any(res["ruleId"] == "LSG901" for res in sarif["runs"][0]["results"])

