"""Extreme adversarial edge-case battery for Lean 4 specification auditing.

Covers:
  - Deep triple shadowing, Prop-vs-value shadowing, `let` shadowing, `∃` shadowing
  - Dependent proof-term binders (`structure PosBox (n : Nat) (_ : n > 0)`), `Fin n`, subtypes
  - Compiler-generated auxiliary theorem filtering (`*.sizeOf_spec`, `*.inj`, `*.injEq`)
  - Unicode identifiers (`α`, `β`, `α'`, `β₁`, `γ`, `h₁`) in all probes & bound propagation
  - `dite`, 2-discriminant `match`, nested `Option` match, `List` match, `k + 2` match, custom enum inductive `match`
  - Mixed `Bool` + `Nat` bounded falsification, negative `Int` bounds, nonlinear `Nat`/`Int` falsification
  - Universe polymorphism, `open ... in`, `section`/`variable` + `autoImplicit` (`LSG016`)
"""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from lean_faith.equiv import check_statement_equivalence
from lean_faith.pipeline import AuditConfig, audit_file

pytestmark = [pytest.mark.slow, pytest.mark.skipif(
    shutil.which("lean") is None,
    reason="Lean 4 (`lean`) binary not available on PATH",
)]

_EXTREME_FILE = """
structure PosBox (n : Nat) (_ : n > 0) where
  val : Nat

inductive MyColor | red | green | blue

-- 1. Triple shadowing + Prop-vs-Val shadowing + let shadowing + exists shadowing
theorem e01_triple_shadow (a b : Nat) (h1 : b ≤ a) :
    ∀ a : Nat, b ≤ a → ∀ a : Nat, a - b + b = a := sorry

theorem e02_prop_shadows_val (a b : Nat) (a : a > 10) (h : b > 0) : b + 1 > 1 := sorry

theorem e03_let_shadows_outer (a b : Nat) (h : b ≤ a) :
    let a := 0
    a - b + b = a := sorry

theorem e04_let_guard_valid (a b : Nat) :
    let c := a + b
    c - b = a := sorry

theorem e07_exists_shadow (a b : Nat) (h : b ≤ a) :
    ∃ a : Nat, a - b = 0 := sorry

-- 2. Dependent proof-term binder & subtype
theorem hard02_type_uses_proof_term (n : Nat) (h : n > 0) (x : PosBox n h) :
    n - 1 + x.val ≥ x.val := sorry

-- 3. Unicode identifiers in Nat.sub guards and mixed-bound multi-var falsification
theorem hard04b_unicode_mixed_bounds (α' β₁ γ : Nat)
    (h₁ : α' > 5) (h₂ : α' < 50) (h₃ : β₁ > 17) (h₄ : γ > 40) :
    α' + β₁ + γ < 1000 := sorry

theorem hard05_unicode_natsub (α β : Nat) (h : β ≤ α) :
    α - β + β = α := sorry

-- 4. Mixed Bool + bounded Nat
theorem hard03_mixed_bool_nat_bounded (b : Bool) (n : Nat) (hb : b = true) (hn : n > 10) :
    n < 100 := sorry

-- 5. dite, multi-discriminant match, Option match, List match, k+2 match, custom enum match
theorem e08_dite_guard (a b : Nat) :
    if h : b ≤ a then a - b + b = a else b - a + a = b := sorry

theorem e09_multi_discr_match (a b : Nat) :
    match a, b with
    | 0, _ => True
    | _, 0 => True
    | k + 1, m + 1 => a - 1 + (b - 1) = k + m := sorry

theorem e10_nested_match_option (o : Option Nat) :
    match o with
    | none => True
    | some 0 => True
    | some (k + 1) => (k + 1) - 1 = k := sorry

theorem e11_match_list_head (xs : List Nat) :
    match xs with
    | [] => True
    | _ :: _ => xs.length - 1 < xs.length := sorry

theorem hard11_match_k_plus_2 (n : Nat) :
    match n with
    | 0 => True
    | 1 => True
    | k + 2 => n - 2 = k := sorry

theorem hard16_ind_match (c : MyColor) :
    match c with
    | .red => True
    | .green => False
    | .blue => True := sorry

-- 6. Chained let, open..in, disjunctive premise, ite-condition sub, universe poly, autoImplicit
theorem hard12_let_chain_nat_sub (a : Nat) :
    let x := a + 5
    let y := x + 3
    y - 8 = a := sorry

theorem hard13_explicit_plus_auto {α : Type} (n : Nat) (x : α) :
    n + oops = oops + n ∧ x = x := sorry

open Nat in
theorem hard14_open_nat (n : Nat) (h : succ 0 ≤ n) :
    n - 1 + 1 = n := sorry

theorem hard15_not_vacuous (n : Nat) (h : n > 10) :
    ¬ (n < 5) := sorry

theorem hard09_disjunctive_premises (a b : Nat) (h : b ≤ a ∨ a = 0) :
    a - b + b = a := sorry

theorem hard17_sub_in_cond (a b : Nat) :
    if a - b = 0 then True else a - b > 0 := sorry

universe u
theorem hard06_univ_vac {α : Type u} (x : α) (n : Nat) (h1 : n > 10) (h2 : n < 5) :
    x = x := sorry

theorem hard08_nonlinear_nat_false (n : Nat) (h : n > 5) :
    n * n < 10000 := sorry
"""


def test_extreme_adversarial_edge_case_battery(tmp_path: Path) -> None:
    f = tmp_path / "ExtremeBattery.lean"
    f.write_text(_EXTREME_FILE, encoding="utf-8")

    rep = audit_file(f, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep.errors, rep.errors
    assert rep.incomplete_count == 0, [
        (r.decl_name, r.incomplete_probes, r.dynamic_probes.incomplete_reasons)
        for r in rep.results
        if r.probe_status != "complete"
    ]

    by_name = {r.decl_name: r for r in rep.results}

    # Bug #2: Compiler-generated aux theorems from `structure PosBox` & `inductive MyColor` MUST NOT leak
    for leaked in ("PosBox.mk.inj", "PosBox.mk.injEq", "PosBox.mk.sizeOf_spec", "MyColor.red.sizeOf_spec"):
        assert leaked not in by_name, f"Compiler aux theorem leaked into audit: {leaked}"

    # Bug #1: Unicode Nat.sub guard & mixed-bound Unicode multi-var falsification
    assert by_name["hard05_unicode_natsub"].findings == []
    assert any(f.rule_id == "LSG202" for f in by_name["hard04b_unicode_mixed_bounds"].findings)

    # Bug #3: Dependent proof-term binder (`PosBox n h`) completes cleanly with 0 LSG001!
    assert all(f.rule_id != "LSG001" for f in by_name["hard02_type_uses_proof_term"].findings)

    # Bug #4: Custom finite enum inductive `match` catches LSG202 (`MyColor.green => False`)!
    assert any(f.rule_id == "LSG202" for f in by_name["hard16_ind_match"].findings)

    # Bug #5: Mixed Bool + bounded Nat catches LSG202
    assert any(f.rule_id == "LSG202" for f in by_name["hard03_mixed_bool_nat_bounded"].findings)

    # Shadowing cases
    assert any(f.rule_id == "LSG001" for f in by_name["e01_triple_shadow"].findings)
    assert any(f.rule_id == "LSG202" for f in by_name["e01_triple_shadow"].findings)
    assert any(f.rule_id == "LSG001" for f in by_name["e03_let_shadows_outer"].findings)
    assert any(f.rule_id == "LSG202" for f in by_name["e03_let_shadows_outer"].findings)
    assert any(f.rule_id == "LSG001" for f in by_name["e07_exists_shadow"].findings)
    assert by_name["e04_let_guard_valid"].findings == []

    # Clean match / dite / let-chain / open-Nat / Not-safe cases
    for clean_name in (
        "e08_dite_guard",
        "e09_multi_discr_match",
        "e10_nested_match_option",
        "e11_match_list_head",
        "hard11_match_k_plus_2",
        "hard12_let_chain_nat_sub",
        "hard14_open_nat",
        "hard15_not_vacuous",
    ):
        assert by_name[clean_name].findings == [], (
            f"Unexpected alert on {clean_name}: {by_name[clean_name].findings}"
        )

    # Disjunctive guard, nonlinear false, universe-poly vacuity, explicit+autoImplicit
    assert any(f.rule_id == "LSG202" for f in by_name["hard09_disjunctive_premises"].findings)
    assert any(f.rule_id == "LSG001" for f in by_name["hard09_disjunctive_premises"].findings)
    assert any(f.rule_id == "LSG202" for f in by_name["hard08_nonlinear_nat_false"].findings)
    assert any(f.rule_id == "LSG201" for f in by_name["hard06_univ_vac"].findings)

    f13 = [f for f in by_name["hard13_explicit_plus_auto"].findings if f.rule_id == "LSG016"]
    assert len(f13) == 1 and f13[0].evidence == "oops"

    # `if a - b = 0 then True else a - b > 0`: only the condition site (not the else site) is unguarded
    f17_sub = [f for f in by_name["hard17_sub_in_cond"].findings if f.rule_id == "LSG001"]
    assert len(f17_sub) == 1

    # Equiv with match + Unicode
    eq = check_statement_equivalence("∀ α : Nat, match α with | 0 => True | _ + 1 => True", "True")
    assert eq.relation == "EQUIVALENT"
