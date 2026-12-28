"""Stage 6 convergence tests:
1. LSG016 must NOT cascade from earlier `inductive`/`structure` declarations using auto-implicit universes
   or variables, and must exempt idiomatic polymorphic `Type` parameters constrained by type constructors /
   typeclasses, while STILL catching value-level, Prop-level, and unconstrained bare-type autoImplicit typos.
2. Fast in-process `#print axioms` in `Extract.lean` probe/snippet workers must preserve exact axiom
   reporting (`sorryAx` vs pure axioms vs unknown identifier) without spawning `lake collect-axioms`.
"""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from lean_faith.dynamic_probes import parse_print_axioms_hits
from lean_faith.ir import Severity
from lean_faith.lean_runner import extract_file_ir, run_probe_on_file_env
from lean_faith.pipeline import AuditConfig, audit_file


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_lsg016_no_inductive_cascade_and_exempts_constrained_poly_type_params(tmp_path: Path) -> None:
    """LSG016 must not cascade from `inductive MyProp (Atom : Type u)` or flag `[HasOp α]`,
    while still catching value typos (`m : Nat`) and unconstrained bare type typos (`Nta`).
    """
    f = tmp_path / "AutoImplicitConvergence.lean"
    f.write_text(
        "inductive MyProp (Atom : Type u) : Type u where\n"
        "  | atom (x : Atom)\n"
        "  | pair (a b : MyProp Atom)\n\n"
        "class HasOp (α : Type u) where\n"
        "  op : α → α\n\n"
        "theorem clean_inductive_use (a : MyProp Atom) : a = a := rfl\n"
        "theorem clean_poly_tc [HasOp α] (x : α) : HasOp.op x = HasOp.op x := rfl\n"
        "theorem value_typo (n : Nat) : n + m = m + n := sorry\n"
        "theorem bare_type_typo (x : Nta) : x = x := rfl\n",
        encoding="utf-8",
    )

    report = audit_file(f, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: r for r in report.results}

    # No cascade from `MyProp` and no FP on constrained polymorphic `Atom` / `α`
    assert all(x.rule_id != "LSG016" for x in by_name["clean_inductive_use"].findings), (
        by_name["clean_inductive_use"].findings
    )
    assert all(x.rule_id != "LSG016" for x in by_name["clean_poly_tc"].findings), (
        by_name["clean_poly_tc"].findings
    )

    # Value-level autoImplicit typo `m` STILL caught
    f_val = [x for x in by_name["value_typo"].findings if x.rule_id == "LSG016"]
    assert len(f_val) == 1 and f_val[0].severity == Severity.WARN
    assert "m" in (f_val[0].evidence or "")

    # Unconstrained bare type typo `Nta` STILL caught
    f_bare = [x for x in by_name["bare_type_typo"].findings if x.rule_id == "LSG016"]
    assert len(f_bare) == 1 and f_bare[0].severity == Severity.WARN
    assert "Nta" in (f_bare[0].evidence or "")


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_fast_print_axioms_in_probe_worker_preserves_exact_semantics(tmp_path: Path) -> None:
    """In-process `#print axioms` handler in `runProbeOnEnv` reports pure, sorryAx, and errors cleanly."""
    f = tmp_path / "FastPrintAxioms.lean"
    f.write_text("theorem base_ok (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")

    po = extract_file_ir(f)
    assert po.ok

    probe_code = (
        "namespace _FastAxTest\n"
        "theorem p_proved : 1 + 1 = 2 := rfl\n"
        "#print axioms p_proved\n"
        "theorem p_sorry : 1 + 1 = 3 := sorry\n"
        "#print axioms p_sorry\n"
        "end _FastAxTest\n"
    )
    res = run_probe_on_file_env(f, probe_code, timeout_s=15.0)
    assert res is not None
    assert not res.timed_out
    hits = parse_print_axioms_hits(f"{res.stdout}\n{res.stderr}")
    assert hits.get("_FastAxTest.p_proved") is True, f"stdout={res.stdout!r}, stderr={res.stderr!r}"
    assert hits.get("_FastAxTest.p_sorry") is False, f"stdout={res.stdout!r}, stderr={res.stderr!r}"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_scoped_notation_def_prefix_and_matcher_congr_filter(tmp_path: Path) -> None:
    """Scoped notations (`pp.notation false`), theorems prefixed by a `def` (`openNamespace`),
    and compiler-generated `*.match_1.congr_eq_*` aux lemmas must produce 0 INCOMPLETE and 0 matcher noise.
    """
    f = tmp_path / "ScopedAndDefPrefix.lean"
    f.write_text(
        "namespace MyScoped\n"
        "def Hold (p : Prop) : Prop := p\n"
        "scoped prefix:max \"⇓\" => Hold\n"
        "end MyScoped\n\n"
        "open scoped MyScoped\n\n"
        "inductive MyExpr\n"
        "  | zero\n"
        "  | succ (e : MyExpr)\n\n"
        "def MyExpr.depth : MyExpr → Nat\n"
        "  | .zero => 0\n"
        "  | .succ e => e.depth + 1\n\n"
        "def MyPred (n : Nat) : Prop := n > 0\n\n"
        "theorem MyPred.scoped_ok (n : Nat) (h : n > 5) : ⇓(MyPred n) := by\n"
        "  exact Nat.lt_trans (by omega) h\n",
        encoding="utf-8",
    )

    rep = audit_file(f, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep.errors, rep.errors
    assert rep.incomplete_count == 0, [
        (r.decl_name, r.incomplete_probes, r.dynamic_probes.incomplete_reasons)
        for r in rep.results
        if r.probe_status == "incomplete"
    ]
    names = [r.decl_name for r in rep.results]
    assert "MyPred.scoped_ok" in names
    assert not any(".match_" in n for n in names), f"Compiler matcher aux leaked: {names}"

