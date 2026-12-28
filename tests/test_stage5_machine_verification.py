"""Stage 5 tests: Rich Lean 4 witness refutation lifting (List/Option/Tuple) & no-op fix rejection."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from lean_faith.ir import BinderInfoIR, DeclIR, DivergingWitness
from lean_faith.lean_runner import extract_file_ir
from lean_faith.witness_lifter import (
    _extract_witness_call_args,
    lift_witness_to_lean_refutation,
    recheck_suggested_fix,
)


def test_extract_witness_call_args_supports_lists_options_and_tuples() -> None:
    decl = DeclIR(
        declName="f",
        kind="theorem",
        prettyType="",
        binders=[
            BinderInfoIR(name="xs", prettyType="List Nat", isProp=False, isInstance=False, binderKind="default"),
            BinderInfoIR(name="opt", prettyType="Option Int", isProp=False, isInstance=False, binderKind="default"),
            BinderInfoIR(name="p", prettyType="Nat × Nat", isProp=False, isInstance=False, binderKind="default"),
        ],
    )
    args = _extract_witness_call_args(decl, "Counterexample: xs = [1, 2], opt = some -3, p = (0, 1)")
    assert args == ["[1, 2]", "(some (-3))", "(0, 1)"]


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_lift_witness_certifies_list_and_option_refutations_in_kernel(tmp_path: Path) -> None:
    f = tmp_path / "ListOptRefute.lean"
    f.write_text(
        "theorem bad_list_len (xs : List Nat) : xs.length < 2 := sorry\n"
        "theorem bad_opt_is_some (o : Option Nat) : o.isSome = true := sorry\n",
        encoding="utf-8",
    )
    probe = extract_file_ir(f)
    by_name = {d.declName: d for d in probe.declarations}

    ok_list, note_list, snip_list = lift_witness_to_lean_refutation(
        by_name["bad_list_len"],
        f,
        DivergingWitness(object_description="Take xs = [1, 2, 3], then xs.length = 3 >= 2."),
    )
    assert ok_list, note_list
    assert snip_list is not None and "[1, 2, 3]" in snip_list

    ok_opt, note_opt, snip_opt = lift_witness_to_lean_refutation(
        by_name["bad_opt_is_some"],
        f,
        DivergingWitness(object_description="Take o = none, then none.isSome = false."),
    )
    assert ok_opt, note_opt
    assert snip_opt is not None and "none" in snip_opt


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_recheck_suggested_fix_rejects_cosmetic_noop_rewrite(tmp_path: Path) -> None:
    """A suggested fix that is kernel-proved EQUIVALENT to the defective original must be rejected as NO-OP."""
    f = tmp_path / "NoOpFix.lean"
    f.write_text(
        "theorem weak_bound (n : Nat) (h : n > 10) : n ≥ 0 := by omega\n",
        encoding="utf-8",
    )
    probe = extract_file_ir(f)
    orig = probe.declarations[0]

    # Cosmetic rename (n -> m) is logically EQUIVALENT to the original trivial `n ≥ 0` theorem
    noop_res = recheck_suggested_fix(orig, f, "∀ (m : Nat), m > 10 → m ≥ 0")
    assert noop_res.compiles is True
    assert noop_res.l0_2_clean is False
    assert any("NO-OP" in msg for msg in noop_res.remaining_findings), noop_res.remaining_findings

    # Genuine stronger fix (`n > 5`) is NOT equivalent and passes L0-2 cleanly
    real_fix = recheck_suggested_fix(orig, f, "∀ (n : Nat), n > 10 → n > 5")
    assert real_fix.compiles is True
    assert real_fix.l0_2_clean is True, real_fix.remaining_findings
