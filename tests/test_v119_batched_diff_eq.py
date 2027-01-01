"""Regression tests for per-file batched `check_diff_statement_preservation_batch`,
Mathlib-aware diff timeouts, universe-polymorphic `PR #529`-style refactors, and Lake
multi-file extraction sharding.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest

from lean_faith.equiv import _diff_equiv_timeout
from lean_faith.pipeline import AuditConfig, audit_git_diff

pytestmark = pytest.mark.slow


def _git(cwd: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=str(cwd), check=True, capture_output=True)


def _init_git_repo(repo: Path) -> None:
    _git(repo, "init")
    _git(repo, "config", "user.email", "tester@example.com")
    _git(repo, "config", "user.name", "Tester")


def test_mathlib_aware_diff_equiv_timeout() -> None:
    # Mathlib import gets generous header + per-decl budget even when base timeout_s=15s
    t_math = _diff_equiv_timeout(
        timeout_s=15.0,
        lake_root=None,
        merged_imp="import Mathlib.Probability.Martingale.Basic\n",
        n_decls=5,
    )
    assert t_math >= 100.0, f"Expected >= 100s for 5 Mathlib decls, got {t_math}"
    # Small standalone stdlib file keeps snappy budget
    t_std = _diff_equiv_timeout(timeout_s=15.0, lake_root=None, merged_imp="", n_decls=1)
    assert 15.0 <= t_std <= 35.0, f"Unexpected stdlib timeout: {t_std}"


@pytest.mark.skipif(
    shutil.which("lean") is None or shutil.which("git") is None,
    reason="Lean 4 or git not available",
)
def test_batched_diff_equiv_runs_single_lean_invocation_for_multiple_decls(tmp_path: Path) -> None:
    """4 modified theorems in one file must be checked in ONE batched Lean snippet (not 4)."""
    _init_git_repo(tmp_path)
    f = tmp_path / "BatchDiff.lean"
    f.write_text(
        "theorem eq_rewritten (n : Nat) (h : n ≠ 0) : n ≥ 1 := by omega\n"
        "theorem weakened_thm (n : Nat) (h : n ≥ 10) : n ≥ 10 := h\n"
        "theorem strengthened_thm (n : Nat) (h : n ≥ 10) : n ≥ 5 := by omega\n"
        "theorem swapped_unrelated (m n : Nat) : m + n = n + m := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "BatchDiff.lean")
    _git(tmp_path, "commit", "-m", "base")

    f.write_text(
        "theorem eq_rewritten (n : Nat) (h : 0 < n) : n ≥ 1 := by omega\n"
        "theorem weakened_thm (n : Nat) (h : n ≥ 10) : n ≥ 2 := by omega\n"
        "theorem strengthened_thm (n : Nat) (h : n ≥ 5) : n ≥ 5 := h\n"
        "theorem swapped_unrelated (m n : Nat) : n + 0 = n := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "BatchDiff.lean")
    _git(tmp_path, "commit", "-m", "modify 4 theorems")

    diff_snippet_calls: list[str] = []
    from lean_faith import equiv as equiv_mod

    orig_run = equiv_mod.run_lean_snippet

    def spy_run(code: str, *args, **kwargs):
        if "_LeanFaithDiffEquiv" in code:
            diff_snippet_calls.append(code)
        return orig_run(code, *args, **kwargs)

    with patch("lean_faith.equiv.run_lean_snippet", side_effect=spy_run):
        rep = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))

    assert not rep.errors, rep.errors
    assert len(diff_snippet_calls) == 1, (
        f"Expected 1 batched diff-equiv Lean call for 4 modified decls, got {len(diff_snippet_calls)}"
    )
    by_name = {r.decl_name: r for r in rep.results}
    assert by_name["eq_rewritten"].diff_equivalence.relation == "EQUIVALENT"
    assert by_name["weakened_thm"].diff_equivalence.relation == "INCOMPARABLE"
    assert by_name["weakened_thm"].diff_equivalence.structural_risk is True
    assert by_name["weakened_thm"].diff_equivalence.separated_proved is False
    assert by_name["strengthened_thm"].diff_equivalence.relation == "INCOMPARABLE"
    assert by_name["strengthened_thm"].diff_equivalence.forward_proved is True
    assert by_name["strengthened_thm"].diff_equivalence.structural_risk is True
    assert by_name["swapped_unrelated"].diff_equivalence.relation == "INCOMPARABLE"
    assert by_name["swapped_unrelated"].diff_equivalence.structural_risk is True
    assert "LSG207" not in {x.rule_id for x in by_name["eq_rewritten"].findings}
    assert any(x.rule_id == "LSG207" and not x.machine_verified for x in by_name["strengthened_thm"].findings)
    assert any(x.rule_id == "LSG207" and not x.machine_verified for x in by_name["weakened_thm"].findings)
    assert any(x.rule_id == "LSG207" and not x.machine_verified for x in by_name["swapped_unrelated"].findings)


@pytest.mark.skipif(
    shutil.which("lake") is None or shutil.which("git") is None,
    reason="Lake or git not available",
)
def test_universe_poly_binder_reorder_and_typeclass_strengthening_pr529_pattern(tmp_path: Path) -> None:
    """Mirrors brownian-motion PR #529: universe-polymorphic theorems importing shared typeclasses
    from another module, with reordered implicit binders (`EQUIVALENT`) and weakened typeclass
    precondition `[MyPartialOrder] -> [MyPreorder]` (`STRONGER`), under `autoImplicit = false`.
    """
    proj = tmp_path / "poly_proj"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "poly_proj"\ndefaultTargets = ["PolyLib"]\n\n[[lean_lib]]\nname = "PolyLib"\n',
        encoding="utf-8",
    )
    (proj / "PolyLib").mkdir()
    (proj / "PolyLib" / "Defs.lean").write_text(
        "class MyPreorder (α : Type u) where\n"
        "  le : α → α → Prop\n\n"
        "class MyPartialOrder (α : Type u) extends MyPreorder α where\n"
        "  antisymm : ∀ a b, le a b → le b a → a = b\n\n"
        "def Good {α : Type u} [MyPreorder α] (x : α) : Prop := MyPreorder.le x x\n",
        encoding="utf-8",
    )
    f = proj / "PolyLib.lean"
    f.write_text(
        "import PolyLib.Defs\n\n"
        "set_option autoImplicit false\n\n"
        "theorem reorder_thm.{u, v} {α : Type u} [MyPreorder α] (h : ∀ x : α, Good x) {β : Type v} (f : β → α) (b : β) :\n"
        "    Good (f b) := h (f b)\n\n"
        "theorem strengthen_tc.{u} {α : Type u} [MyPartialOrder α] (h : ∀ x : α, Good x) (a : α) :\n"
        "    Good a := h a\n",
        encoding="utf-8",
    )
    subprocess.run(["lake", "build"], cwd=str(proj), check=True, capture_output=True, timeout=180)
    _init_git_repo(proj)
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    _git(proj, "add", "-A")
    _git(proj, "commit", "-m", "base")

    f.write_text(
        "import PolyLib.Defs\n\n"
        "set_option autoImplicit false\n\n"
        "theorem reorder_thm.{u, v} {α : Type u} {β : Type v} [MyPreorder α] {f : β → α} (h : ∀ x : α, Good x) (b : β) :\n"
        "    Good (f b) := h (f b)\n\n"
        "theorem strengthen_tc.{u} {α : Type u} [MyPreorder α] (h : ∀ x : α, Good x) (a : α) :\n"
        "    Good a := h a\n",
        encoding="utf-8",
    )
    _git(proj, "add", "PolyLib.lean")
    _git(proj, "commit", "-m", "refactor binders and generalize typeclass")

    rep = audit_git_diff("HEAD~1", proj, AuditConfig(run_probes=True, run_llm=False))
    assert not rep.errors, rep.errors
    by_name = {r.decl_name: r for r in rep.results}
    assert by_name["reorder_thm"].diff_equivalence.relation == "EQUIVALENT", (
        f"Expected EQUIVALENT for binder reorder, got: {by_name['reorder_thm'].diff_equivalence}"
    )
    assert by_name["strengthen_tc"].diff_equivalence.relation == "INCOMPARABLE", (
        f"Expected INCOMPARABLE structural risk without _sep, got: {by_name['strengthen_tc'].diff_equivalence}"
    )
    assert by_name["strengthen_tc"].diff_equivalence.forward_proved is True
    assert by_name["strengthen_tc"].diff_equivalence.separated_proved is False
    assert by_name["strengthen_tc"].diff_equivalence.structural_risk is True
    assert not [x for x in by_name["reorder_thm"].findings if x.rule_id == "LSG207"]
    assert any(x.rule_id == "LSG207" and not x.machine_verified for x in by_name["strengthen_tc"].findings)
