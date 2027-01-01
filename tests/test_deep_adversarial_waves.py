"""Deep adversarial Lean 4 integration tests (Waves 1-3).

Covers:
  - `match` inside hypotheses & `Nat.sub` operands (zero `INCOMPLETE`)
  - Path-sensitive per-site `Div` guard verification (`LSG002`) & zero-FP `LSG206` reachability
  - `Or` right-branch path sensitivity (`a < b ∨ a - b + b = a`)
  - Hard multi-var arithmetic falsification (sum/diff/mod/5-var/Int mixed-sign/Int div)
  - Non-numeric & polymorphic falsification (`List`, `Option`, `Array`, `Prod`, `Sum ⊕`, `String`, `Fin`, `{α : Type}`)
  - Large-bound `LSG206` reachability, recursive `def fib`, multi-`autoImplicit`, joint `--roots`
  - `equiv.py` typed-binder & Unicode wrapper, `witness_lifter.py` Unicode namespace lifting
  - Real Lean 4 stdlib `.olean` extraction (`Init.Data.Option.Lemmas`, `congr_simp` filtered)
"""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from lean_faith.equiv import check_statement_equivalence
from lean_faith.ir import DivergingWitness
from lean_faith.lean_runner import extract_file_ir, extract_olean_ir
from lean_faith.pipeline import AuditConfig, audit_file
from lean_faith.static_rules import evaluate_static_rules
from lean_faith.witness_lifter import lift_witness_to_lean_refutation

pytestmark = [pytest.mark.slow, pytest.mark.skipif(
    shutil.which("lean") is None,
    reason="Lean 4 (`lean`) binary not available on PATH",
)]

_DEEP_ADVERSARIAL_LEAN = r"""
-- 1. Match inside hypothesis & Nat.sub operand (must NEVER fail elaboration / INCOMPLETE)
theorem d01_hyp_with_match (n : Nat) (h : match n with | 0 => True | k + 1 => k > 0) :
    n ≠ 1 := sorry

theorem d02_sub_of_match (n : Nat) (h : n ≥ 2) :
    (match n with | 0 => 0 | k + 1 => k) - 1 < n := sorry

-- 2. Path-sensitive Div (LSG002 & LSG206 zero-FP!)
theorem d03_div_shadowed (a b : Nat) (hb : b ≠ 0) :
    ∀ b : Nat, a / b * b = a := sorry

theorem d04_div_ite (a b : Nat) :
    if b ≠ 0 then a / b ≤ a else True := sorry

theorem d05_div_if_zero_else (a b : Nat) :
    if b = 0 then True else a / b ≤ a := sorry

theorem d06_div_match (a b : Nat) :
    match b with
    | 0 => True
    | _ + 1 => a / b ≤ a := sorry

theorem d07_div_plus_one (a b : Nat) :
    a / (b + 1) ≤ a := sorry

theorem d08_div_trans (a b c : Nat) (h1 : 0 < c) (h2 : c ≤ b) :
    a / b ≤ a := sorry

theorem d09_div_int_neg_guard (a b : Int) (h : b < 0) :
    a / b = a / b := sorry

theorem d10_div_mixed_ctx (a b : Nat) :
    (if b ≠ 0 then a / b else 0) + (a / b) = a / b := sorry

-- 3. Or right-branch path sensitivity
theorem d11_or_guarded (a b : Nat) :
    a < b ∨ a - b + b = a := sorry

theorem d12_or_unguarded (a b : Nat) :
    b ≤ a ∨ a - b = 0 := sorry

-- 4. Hard multi-var arithmetic falsification (LSG202)
theorem d13_strict_sum_false (a b : Nat) (h1 : a > 5) (h2 : b > 5) (h3 : a + b < 50) :
    a * b < 200 := sorry

theorem d14_diff_bound_false (a b : Nat) (h1 : a > 100) (h2 : b > 100) (h3 : a < b + 10) :
    a ≤ b := sorry

theorem d15_mod_false (n : Nat) (h : n > 100) :
    n % 7 ≠ 3 := sorry

theorem d16_five_var_false (a b c d e : Nat)
    (h1 : a > 10) (h2 : b > 20) (h3 : c > 30) (h4 : d > 40) (h5 : e > 50) :
    a + b + c + d + e < 500 := sorry

theorem d17_int_mixed_sign_false (x y : Int)
    (hx1 : x > -50) (hx2 : x < 50) (hy : y > -50) :
    x * y ≥ -100 := sorry

theorem d18_int_div_false (x : Int) : x / 2 * 2 = x := sorry

-- 5. Non-numeric & polymorphic falsification (List, Option, Array, Prod, Sum ⊕, String, Fin)
theorem d19_list_false (xs : List Nat) : xs.length > 0 := sorry
theorem d20_opt_false (o : Option Nat) : o.isSome = true := sorry
theorem d21_pair_false (p : Nat × Nat) : p.1 + p.2 > 0 := sorry
theorem d22_array_false (arr : Array Nat) : arr.size > 0 := sorry
theorem d23_string_false (s : String) : s.length > 0 := sorry
theorem d24_fin_false (i : Fin 5) : i.val > 0 := sorry
theorem d25_sum_infix_false (s : Nat ⊕ Nat) :
    match s with
    | .inl n => n + 1 > 0
    | .inr m => m < 5 := sorry
theorem d26_poly_list_false {α : Type} (xs : List α) : xs.length > 0 := sorry
theorem d27_poly_opt_false {α : Type} (o : Option α) : o.isSome = true := sorry

-- 6. Large-bound LSG206 reachability
theorem d28_sub_reach_large (a b : Nat) (h1 : a > 50) (h2 : b > 100) :
    a - b + b = a := sorry

theorem d29_div_reach_large (a b : Nat) (h1 : a > 50) :
    a / b ≤ a := sorry

-- 7. Recursive def + multi-autoImplicit + Unicode autoImplicit + joint roots
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem d30_fib_sub_guarded (n : Nat) (h : n ≥ 2) : fib (n - 1) ≤ fib n := sorry
theorem d31_two_auto (n : Nat) : n + m + k = k + m + n := sorry
theorem d32_unicode_auto (n : Nat) : n + β = β + n := sorry

-- lean-faith: ignore LSG001
theorem d33_root_a (a b : Nat) : a - b ≤ a := by omega
theorem d34_root_b (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 99 := by omega
"""


def test_deep_adversarial_waves_battery(tmp_path: Path) -> None:
    f = tmp_path / "DeepAdversarial.lean"
    f.write_text(_DEEP_ADVERSARIAL_LEAN, encoding="utf-8")

    rep = audit_file(f, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep.errors, rep.errors
    assert rep.incomplete_count == 0, [
        (r.decl_name, r.incomplete_probes, r.dynamic_probes.incomplete_reasons)
        for r in rep.results
        if r.probe_status != "complete"
    ]
    by_name = {r.decl_name: r for r in rep.results}

    # 1. Match inside hypothesis & Nat.sub operand: 0 INCOMPLETE, 0 FP
    assert by_name["d01_hyp_with_match"].findings == []
    assert by_name["d02_sub_of_match"].findings == []

    # 2. Path-sensitive Div
    d03_rules = {x.rule_id for x in by_name["d03_div_shadowed"].findings}
    assert {"LSG002", "LSG202", "LSG206"} <= d03_rules
    for clean_div in ("d04_div_ite", "d05_div_if_zero_else", "d06_div_match", "d07_div_plus_one", "d08_div_trans"):
        rules = {x.rule_id for x in by_name[clean_div].findings}
        assert "LSG002" not in rules and "LSG206" not in rules, f"{clean_div}: {by_name[clean_div].findings}"
    assert "LSG002" not in {x.rule_id for x in by_name["d09_div_int_neg_guard"].findings}
    assert {"LSG002", "LSG206"} <= {x.rule_id for x in by_name["d10_div_mixed_ctx"].findings}

    # 3. Or right-branch path sensitivity
    assert by_name["d11_or_guarded"].findings == []
    assert {"LSG001", "LSG206"} <= {x.rule_id for x in by_name["d12_or_unguarded"].findings}

    # 4 & 5. Hard arithmetic, non-numeric, and polymorphic falsification (all kernel-verified LSG202!)
    for false_name in (
        "d13_strict_sum_false",
        "d14_diff_bound_false",
        "d15_mod_false",
        "d16_five_var_false",
        "d17_int_mixed_sign_false",
        "d18_int_div_false",
        "d19_list_false",
        "d20_opt_false",
        "d21_pair_false",
        "d22_array_false",
        "d23_string_false",
        "d24_fin_false",
        "d25_sum_infix_false",
        "d26_poly_list_false",
        "d27_poly_opt_false",
    ):
        f202 = [x for x in by_name[false_name].findings if x.rule_id == "LSG202"]
        assert len(f202) == 1 and f202[0].machine_verified is True, (
            f"{false_name} missed LSG202: {by_name[false_name].findings}"
        )

    # 6. Large-bound reachability
    assert {"LSG001", "LSG202", "LSG206"} <= {x.rule_id for x in by_name["d28_sub_reach_large"].findings}
    assert {"LSG002", "LSG206"} <= {x.rule_id for x in by_name["d29_div_reach_large"].findings}

    # 7. Recursive fib, multi-autoImplicit, Unicode autoImplicit
    assert by_name["d30_fib_sub_guarded"].findings == []
    f31 = [x for x in by_name["d31_two_auto"].findings if x.rule_id == "LSG016"]
    assert len(f31) == 1 and "m" in (f31[0].evidence or "") and "k" in (f31[0].evidence or "")
    f32 = [x for x in by_name["d32_unicode_auto"].findings if x.rule_id == "LSG016"]
    assert len(f32) == 1 and "β" in (f32[0].evidence or "")

    # Joint roots merges probe summaries and respects per-root inline suppressions
    rep_jr = audit_file(
        f,
        AuditConfig(
            roots=["d33_root_a", "d34_root_b"],
            run_probes=True,
            run_llm=False,
            enable_plausible=False,
        ),
    )
    assert len(rep_jr.results) == 1
    jr = rep_jr.results[0]
    assert jr.dynamic_probes.premises_contradictory is True
    assert "LSG001" in jr.suppressed_rules
    assert "LSG201" in {x.rule_id for x in jr.findings}


def test_equiv_and_witness_lifter_live_hardening(tmp_path: Path) -> None:
    eq1 = check_statement_equivalence("theorem α_eq (n : Nat) : n + 0 = n := rfl", "∀ n : Nat, n + 0 = n")
    assert eq1.relation == "EQUIVALENT"

    fw = tmp_path / "WitnessNS.lean"
    fw.write_text(
        "namespace MyNS\n"
        "theorem α_false (α : Nat) (h : α > 5) : α < 3 := sorry\n"
        "end MyNS\n",
        encoding="utf-8",
    )
    ir = extract_file_ir(fw)
    assert ir.ok and len(ir.declarations) == 1
    ok, note, _ = lift_witness_to_lean_refutation(
        ir.declarations[0],
        fw,
        DivergingWitness(object_description="α = 6"),
    )
    assert ok is True, note


def test_stdlib_option_lemmas_olean_filters_congr_simp() -> None:
    po = extract_olean_ir("Init.Data.Option.Lemmas", Path("."))
    assert po.ok and len(po.declarations) > 100
    assert all(not d.declName.endswith(".congr_simp") for d in po.declarations)
    lsg008 = [
        d.declName
        for d in po.declarations
        if any(f.rule_id == "LSG008" for f in evaluate_static_rules(d))
    ]
    assert lsg008 == [], f"Unexpected LSG008 on Init.Data.Option.Lemmas: {lsg008}"


def test_wave4_fin_subtype_coercions_private_defs_and_monotonic_ablation(tmp_path: Path) -> None:
    """Wave 4 live Lean 4 regressions:
    - `pp.coercions.types true` eliminates `Fin 5` LSG202/LSG206 FP (`5 - i.val > 0`)
    - `Fin.isLt` & `Subtype.property` hints eliminate LSG001 FP on `Fin n` & `{ n : Nat // n > 0 }`
    - Mixed `Nat`/`Int`, huge literal `> 10^6`, and 3-var sum cap all catch `LSG202`
    - `private def` with active probes across >50 decls stays 0 `INCOMPLETE` (skips `.olean` hiding)
    - Monotonicity-gated ablation (`> 15` decls) still catches `LSG205` with 0% recall loss
    """
    f = tmp_path / "Wave4Live.lean"
    f.write_text(
        "theorem w4_fin5_sub (i : Fin 5) : 5 - i.val > 0 := sorry\n"
        "theorem w4_fin_sub (n : Nat) (i : Fin n) : n - 1 ≥ i.val := sorry\n"
        "theorem w4_subtype_sub (x : { n : Nat // n > 0 }) : x.val - 1 < x.val := sorry\n"
        "theorem w4_subtype_unguarded (x : { n : Nat // n ≥ 0 }) : x.val - 1 < x.val := sorry\n"
        "theorem w4_mixed_nat_int_sub_false (a b : Nat) (z : Int) : a - b + b = a ∧ z = z := sorry\n"
        "theorem w4_huge_lit_false (n : Nat) (h : n > 1000000) : n < 5000000 := sorry\n"
        "theorem w4_three_var_sum_cap_false (a b c : Nat)\n"
        "    (h1 : a > 2) (h2 : b > 2) (h3 : c > 2) (h4 : a + b + c < 40) : a * b * c < 1000 := sorry\n",
        encoding="utf-8",
    )
    rep = audit_file(f, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep.errors and rep.incomplete_count == 0
    by_name = {r.decl_name: r for r in rep.results}

    assert by_name["w4_fin5_sub"].findings == []
    assert by_name["w4_fin_sub"].findings == []
    assert by_name["w4_subtype_sub"].findings == []
    assert any(x.rule_id == "LSG001" for x in by_name["w4_subtype_unguarded"].findings)
    assert any(x.rule_id == "LSG202" for x in by_name["w4_mixed_nat_int_sub_false"].findings)
    assert any(x.rule_id == "LSG202" for x in by_name["w4_huge_lit_false"].findings)
    assert any(x.rule_id == "LSG202" for x in by_name["w4_three_var_sum_cap_false"].findings)

    # `private def` + active probes across >50 decls MUST NOT fail via temp `.olean` import
    fp = tmp_path / "PrivateBigProbes.lean"
    fp.write_text(
        "private def secretHelper (n : Nat) : Nat := n + 1\n"
        + "\n".join(
            f"theorem pub_p{i} (n : Nat) (h : n > 0) : secretHelper n > 1 := sorry"
            for i in range(55)
        )
        + "\n",
        encoding="utf-8",
    )
    rep_p = audit_file(fp, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep_p.errors and len(rep_p.results) == 55 and rep_p.incomplete_count == 0

    # Monotonicity-gated ablation (>15 decls) preserves 100% LSG205 recall
    fg = tmp_path / "Gate20.lean"
    lines20 = [
        f"theorem hard{i} (a b c d : Nat) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : 0 < a) (h5 : d < 1000) : "
        f"a*b*c*d % 97 + (d - a) * (c - b) ≠ 123456789 := sorry"
        for i in range(19)
    ]
    lines20.append(
        "theorem decoy (a b c : Nat) (ha : a > 0) (hb : b > 0) (hc : c > 100) : a + b + c > 101 := sorry"
    )
    fg.write_text("\n".join(lines20) + "\n", encoding="utf-8")
    rep_g = audit_file(fg, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep_g.errors and rep_g.incomplete_count == 0
    decoy = next(r for r in rep_g.results if r.decl_name == "decoy")
    assert any(x.rule_id == "LSG205" for x in decoy.findings)

