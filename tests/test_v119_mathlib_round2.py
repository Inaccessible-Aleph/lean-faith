"""Regression tests for v1.1.9 Round-2 real-world Mathlib 4 fixes:

1. Anonymous `example@L<line>_<idx>` line-shift matching in `lean-faith diff`:
   - Inserting lines above an unchanged `example` must NOT trigger false `LSG208` and MUST skip it.
   - Actually deleting or weakening an `example` MUST still trigger `LSG208 CRITICAL`.
   - Regressing a shifted `example` from proved to `sorry` MUST still trigger `LSG210 CRITICAL`.
2. Lean 4 `module` system support in Layer 2 probes and `diff` equivalence:
   - `parse_print_axioms_hits` normalizes `_private.<Mod>.0.<Name>` emitted under `module`.
   - `run_dynamic_probes_batch` completes with `probe_status == "complete"` on `module` files.
   - `audit_git_diff` succeeds (no `unexpected identifier; expected command` on `module` / `/- ... -/` /
     `public import` / `@[expose] public section`) when comparing modified theorems in a `module` file.
3. `CompleteLattice` `LSG003` exemption for transparent/abbreviated types (like `ENNReal := WithTop NNReal`):
   - `isCompleteLatticeTypeM` checks the un-unfolded type before `whnf` so `def MyENNReal := Option Nat`
     with `instance : CompleteLattice MyENNReal` is NOT unfolded to `Option Nat` and does NOT trigger `LSG003`.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

from lean_faith.dynamic_probes import parse_print_axioms_hits
from lean_faith.pipeline import AuditConfig, audit_file, audit_git_diff


def _git(cwd: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=str(cwd), check=True, capture_output=True)


def _init_git_repo(repo: Path) -> None:
    _git(repo, "init")
    _git(repo, "config", "user.email", "tester@example.com")
    _git(repo, "config", "user.name", "Tester")


# ---------------------------------------------------------------------------
# Fix 1: Anonymous `example@L<line>_<idx>` line-shift matching in `diff`
# ---------------------------------------------------------------------------
@pytest.mark.skipif(
    shutil.which("lean") is None or shutil.which("git") is None,
    reason="Lean 4 or git not available",
)
@pytest.mark.slow
def test_r2_1_example_line_shift_not_flagged_as_deleted_and_real_deletion_caught(tmp_path: Path) -> None:
    _init_git_repo(tmp_path)
    f = tmp_path / "ExShift.lean"
    f.write_text(
        "theorem helper_a (n : Nat) : n + 0 = n := by omega\n\n"
        "example (n : Nat) : n + 1 = 1 + n := by omega\n\n"
        "example (a b : Nat) : a + b = b + a := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "ExShift.lean")
    _git(tmp_path, "commit", "-m", "base")

    # Insert 5 new lines above the two unchanged examples -> both shift line numbers!
    f.write_text(
        "-- Added documentation comment\n"
        "-- Line 2\n"
        "-- Line 3\n"
        "theorem helper_a (n : Nat) : n + 0 = n := by omega\n"
        "theorem newly_added (n : Nat) : n * 1 = n := by omega\n\n"
        "example (n : Nat) : n + 1 = 1 + n := by omega\n\n"
        "example (a b : Nat) : a + b = b + a := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "ExShift.lean")
    _git(tmp_path, "commit", "-m", "shift examples down")

    rep_shift = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    assert not rep_shift.errors, rep_shift.errors
    rules_shift = {x.rule_id for r in rep_shift.results for x in r.findings}
    assert "LSG208" not in rules_shift, f"Shifted unchanged examples falsely triggered LSG208: {rep_shift.results}"
    assert rep_shift.skipped_unchanged_decls >= 3, (
        f"Expected helper_a + 2 shifted unchanged examples skipped, got {rep_shift.skipped_unchanged_decls}"
    )

    # Now actually delete the second example AND regress the first shifted example to `sorry`
    f.write_text(
        "-- Added documentation comment\n"
        "-- Line 2\n"
        "-- Line 3\n"
        "-- Extra shift line\n"
        "theorem helper_a (n : Nat) : n + 0 = n := by omega\n"
        "theorem newly_added (n : Nat) : n * 1 = n := by omega\n\n"
        "example (n : Nat) : n + 1 = 1 + n := sorry\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "ExShift.lean")
    _git(tmp_path, "commit", "-m", "delete one example and sorry another")

    rep_del = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    rules_del = {x.rule_id for r in rep_del.results for x in r.findings}
    assert "LSG208" in rules_del, f"Deleted example must trigger LSG208: {rep_del.results}"
    assert "LSG210" in rules_del, f"Shifted example regressed to sorry must trigger LSG210: {rep_del.results}"


# ---------------------------------------------------------------------------
# Fix 2: Lean 4 `module` system support in probes + diff equivalence
# ---------------------------------------------------------------------------
def test_r2_2a_parse_print_axioms_normalizes_module_private_prefix() -> None:
    out = (
        "'_private.LeanFaithTarget.0._LeanFaithBatchProbes._lf_rt_0_Foo' "
        "depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        "'_private.LeanFaithTarget.0._LeanFaithBatchProbes._lf_vac_0_Foo' "
        "depends on axioms: [sorryAx]\n"
        "'_private.Mod.Sub.0._LeanFaithDiffEquiv._defeq' does not depend on any axioms\n"
    )
    hits = parse_print_axioms_hits(out)
    assert hits.get("_LeanFaithBatchProbes._lf_rt_0_Foo") is True
    assert hits.get("_LeanFaithBatchProbes._lf_vac_0_Foo") is False
    assert hits.get("_LeanFaithDiffEquiv._defeq") is True


@pytest.mark.skipif(
    shutil.which("lake") is None or shutil.which("git") is None,
    reason="Lake or git not available",
)
@pytest.mark.slow
def test_r2_2b_module_file_probes_complete_and_diff_equiv_works(tmp_path: Path) -> None:
    proj = tmp_path / "mod_diff_proj"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "mod_diff_proj"\ndefaultTargets = ["ModDiff"]\n\n[[lean_lib]]\nname = "ModDiff"\n',
        encoding="utf-8",
    )
    (proj / "ModDiff").mkdir()
    (proj / "ModDiff" / "Helper.lean").write_text(
        "/-\nCopyright header\n-/\nmodule\n\n@[expose] public section\n\n"
        "def myDouble (n : Nat) : Nat := n + n\n",
        encoding="utf-8",
    )
    main_file = proj / "ModDiff.lean"
    main_file.write_text(
        "/-\nCopyright header\n-/\nmodule\n\n"
        "public import ModDiff.Helper\n\n"
        "@[expose] public section\n\n"
        "namespace MyNS\n\n"
        "theorem double_comm (n : Nat) : myDouble n = n + n := rfl\n\n"
        "theorem add_ge (n : Nat) (h : n ≥ 10) : n ≥ 10 := h\n\n"
        "end MyNS\n",
        encoding="utf-8",
    )
    build = subprocess.run(["lake", "build"], cwd=str(proj), capture_output=True, text=True, timeout=180)
    if build.returncode != 0:
        pytest.skip(f"Current Lean toolchain does not support `module`: {build.stderr[:200]}")

    # 1. Direct audit with probes on a `module` file must be COMPLETE (zero `missing_axiom_output`)
    rep_audit = audit_file(main_file, AuditConfig(run_probes=True, run_llm=False))
    assert not rep_audit.errors, rep_audit.errors
    assert rep_audit.incomplete_count == 0, (
        f"Module file probes had INCOMPLETE: {[(r.decl_name, r.dynamic_probes.incomplete_reasons) for r in rep_audit.results]}"
    )

    # 2. Git diff on a `module` file: benign docstring edit + equivalent rewrite passes without ERROR
    _init_git_repo(proj)
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    _git(proj, "add", "-A")
    _git(proj, "commit", "-m", "base")

    main_file.write_text(
        "/-\nCopyright header\n-/\nmodule\n\n"
        "public import ModDiff.Helper\n\n"
        "@[expose] public section\n\n"
        "namespace MyNS\n\n"
        "/-- Updated docstring + equivalent symmetric equality rewrite. -/\n"
        "theorem double_comm (n : Nat) : n + n = myDouble n := rfl\n\n"
        "theorem add_ge (n : Nat) (h : n ≥ 10) : n ≥ 10 := h\n\n"
        "end MyNS\n",
        encoding="utf-8",
    )
    _git(proj, "add", "ModDiff.lean")
    _git(proj, "commit", "-m", "edit docstring on module file")

    rep_diff = audit_git_diff("HEAD~1", proj, AuditConfig(run_probes=True, run_llm=False))
    assert not rep_diff.errors, rep_diff.errors
    assert rep_diff.skipped_unchanged_decls >= 1
    by_name = {r.decl_name: r for r in rep_diff.results}
    dc = by_name["MyNS.double_comm"]
    assert dc.diff_equivalence is not None and dc.diff_equivalence.relation == "EQUIVALENT", (
        f"Expected EQUIVALENT on module file diff, got: {dc.diff_equivalence}"
    )
    assert not [f for f in dc.findings if f.rule_id == "LSG207"], dc.findings


# ---------------------------------------------------------------------------
# Fix 3: `CompleteLattice` LSG003 exemption on `def` aliases (like `ENNReal := WithTop NNReal`)
# ---------------------------------------------------------------------------
@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_r2_3_lsg003_complete_lattice_not_destroyed_by_whnf_on_def_alias(tmp_path: Path) -> None:
    f = tmp_path / "AliasCL.lean"
    f.write_text(
        "class CompleteLattice (α : Type) where\n"
        "  top : α\n\n"
        "def iSup {α : Type} {ι : Type} (g : ι → α) (d : α) : α := d\n\n"
        "-- Mirrors Mathlib's `def ENNReal := WithTop NNReal` / `def WithTop α := Option α`:\n"
        "-- `whnf` reduces `MyAliasTop` to `Option Nat`, which has NO CompleteLattice instance!\n"
        "def MyAliasTop : Type := Option Nat\n\n"
        "instance : CompleteLattice MyAliasTop := ⟨none⟩\n\n"
        "theorem alias_cl_isup_ok (g : Nat → MyAliasTop) (d : MyAliasTop) : iSup g d = d := rfl\n"
        "theorem plain_option_isup_flagged (g : Nat → Option Nat) (d : Option Nat) : iSup g d = d := rfl\n",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=False, run_llm=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    assert "LSG003" not in by_name["alias_cl_isup_ok"], (
        f"CompleteLattice alias (like ENNReal) should not trigger LSG003: {by_name}"
    )
    assert "LSG003" in by_name["plain_option_isup_flagged"], (
        f"Non-CompleteLattice Option Nat should still trigger LSG003: {by_name}"
    )
