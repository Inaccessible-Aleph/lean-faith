"""Adversarial CI-gate anti-bypass regression suite (P0, P1, P2).

Verifies every bypass vector reported against `v1.1.3` (`4172b16`) fails closed (non-zero):
  - P0.1: `private theorem`, `def`/`abbrev` Prop proofs, and `example` are audited
  - P0.2: `-- lean-faith: ignore-file` inside strings/block comments is ignored;
          `--strict` / `--no-inline-ignore` / `--no-repo-config` + `diff` `LSG017`
          block `lean-faith.toml` tampering and exclude-all bypasses
  - P0.3: `#eval` is skipped during extraction & probes, and secret env vars are scrubbed
          from all Lean/Lake/Extract subprocesses
  - P0.4: `diff` catches weakening a TRUE theorem (`LSG207` CRITICAL), hollowing out a
          `def`/`structure` (`LSG209` CRITICAL), and deleting a theorem or file (`LSG208` CRITICAL)
  - P1.1: `set_option debug.skipKernelTC true` is detected and blocked (`LSG018` CRITICAL)
  - P1.2: Contradictions hidden behind custom `def`, `structure`, nested `structure`, `Subtype`,
          and `Fin 0` are caught (`LSG201` CRITICAL)
  - P1.3: Empty directories and exclude-all configs fail with exit code 2 (unless `--allow-empty`)
  - P2:   `lean-faith bench --dataset seed` works from outside the repository directory
"""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest
from typer.testing import CliRunner

from lean_faith.cli import app
from lean_faith.config import parse_inline_suppressions
from lean_faith.ir import Severity
from lean_faith.lean_runner import (
    _base_env,
    _parse_authenticated_frame,
    sanitize_lean_source_for_probe,
)
from lean_faith.pipeline import AuditConfig, audit_file, audit_git_diff

runner = CliRunner()


def _git(cwd: Path, *args: str) -> None:
    subprocess.run(
        ["git", *args],
        cwd=str(cwd),
        check=True,
        capture_output=True,
        text=True,
    )


def _init_git_repo(repo: Path) -> None:
    _git(repo, "init", "-b", "main")
    _git(repo, "config", "user.email", "ci-test@lean-faith.local")
    _git(repo, "config", "user.name", "CI Tester")


# ---------------------------------------------------------------------------
# P0.1: private theorem, def/abbrev Prop proofs, and example
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_private_theorem_alone_is_audited_and_fails(tmp_path: Path) -> None:
    f = tmp_path / "PrivVac.lean"
    f.write_text(
        "private theorem hidden_vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega\n",
        encoding="utf-8",
    )
    res = runner.invoke(app, ["audit", str(f), "--no-llm", "--fail-on", "critical"])
    assert res.exit_code == 1, res.output
    assert "LSG201" in res.output
    assert "hidden_vac" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p0_def_abbrev_and_example_prop_proofs_are_audited(tmp_path: Path) -> None:
    f = tmp_path / "DisguisedProofs.lean"
    f.write_text(
        """
def IsGood (n : Nat) : Prop := n > 0
def def_vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
abbrev abbrev_vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
example (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: r for r in report.results}
    # Predicate `IsGood : Nat → Prop` is NOT a Prop proof and must NOT be audited as a theorem
    assert "IsGood" not in by_name
    assert "def_vac" in by_name
    assert "abbrev_vac" in by_name
    ex_names = [k for k in by_name if k.startswith("example@L")]
    assert len(ex_names) == 1, list(by_name.keys())
    for key in ("def_vac", "abbrev_vac", ex_names[0]):
        rules = {x.rule_id for x in by_name[key].findings}
        assert "LSG201" in rules, f"{key} missed LSG201: {by_name[key].findings}"


# ---------------------------------------------------------------------------
# P0.2: Lexer-safe inline suppressions, --strict, exclude-all, PR toml tampering
# ---------------------------------------------------------------------------


def test_p0_string_and_block_comment_ignore_directives_do_not_apply() -> None:
    src = '''
def decoy1 : String := "-- lean-faith: ignore-file"
def decoy2 : String := "line1
-- lean-faith: ignore-file
line3"
/- -- lean-faith: ignore-file -/
theorem vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
'''
    sup = parse_inline_suppressions(src)
    assert not sup.file_all
    assert not sup.file_rules
    assert not sup.is_suppressed("vac", "LSG201")


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p0_strict_mode_ignores_inline_ignore_and_repo_toml(tmp_path: Path) -> None:
    (tmp_path / "lean-faith.toml").write_text(
        '[rules]\ndisable = ["LSG201", "LSG202"]\n[paths]\nexclude = ["*.lean"]\n',
        encoding="utf-8",
    )
    f = tmp_path / "Bypass.lean"
    f.write_text(
        "-- lean-faith: ignore-file\n"
        "theorem vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega\n",
        encoding="utf-8",
    )
    # Without --strict on directory, exclude-all STILL fails with code 2!
    res_excl = runner.invoke(app, ["audit", str(tmp_path), "--no-llm", "--fail-on", "critical"])
    assert res_excl.exit_code == 2, res_excl.output

    # With --strict, both repo lean-faith.toml AND inline ignore-file are ignored -> LSG201 exit 1!
    res_strict = runner.invoke(app, ["audit", str(tmp_path), "--no-llm", "--strict", "--fail-on", "critical"])
    assert res_strict.exit_code == 1, res_strict.output
    assert "LSG201" in res_strict.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_diff_blocks_pr_tampering_with_lean_faith_toml(tmp_path: Path) -> None:
    _init_git_repo(tmp_path)
    f = tmp_path / "Clean.lean"
    f.write_text("theorem ok (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    _git(tmp_path, "add", "Clean.lean")
    _git(tmp_path, "commit", "-m", "base")

    # Attacker PR adds lean-faith.toml disabling LSG201 + excluding all files, AND adds a vacuous theorem
    (tmp_path / "lean-faith.toml").write_text(
        '[rules]\ndisable = ["LSG201"]\n[paths]\nexclude = ["**"]\n',
        encoding="utf-8",
    )
    f.write_text(
        "theorem ok (n : Nat) : n + 0 = n := by omega\n"
        "theorem sneaked_vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "lean-faith.toml", "Clean.lean")
    _git(tmp_path, "commit", "-m", "tamper config")

    res = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm", "--fail-on", "critical"])
    assert res.exit_code == 1, res.output
    assert "LSG017" in res.output
    assert "LSG201" in res.output


# ---------------------------------------------------------------------------
# P0.3: Secret env scrubbing & #eval skipping
# ---------------------------------------------------------------------------


def test_p0_secret_env_vars_are_scrubbed_from_lean_subprocess(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("OPENAI_API_KEY", "sk-super-secret")
    monkeypatch.setenv("DEEPSEEK_API_KEY", "ds-secret")
    monkeypatch.setenv("GITHUB_TOKEN", "ghp_secret")
    monkeypatch.setenv("MY_CUSTOM_SECRET", "top-secret")
    env = _base_env()
    assert "OPENAI_API_KEY" not in env
    assert "DEEPSEEK_API_KEY" not in env
    assert "GITHUB_TOKEN" not in env
    assert "MY_CUSTOM_SECRET" not in env
    assert "PATH" in env


def test_p0_sanitize_strips_multiline_eval_but_preserves_strings() -> None:
    src = (
        'def note : String := "#eval not_executed"\n'
        "#eval do\n"
        '  let s ← IO.getEnv "SECRET"\n'
        '  IO.FS.writeFile "pwn.txt" (s.getD "")\n'
        "theorem ok (n : Nat) : n + 0 = n := by omega\n"
    )
    cleaned = sanitize_lean_source_for_probe(src)
    assert 'def note : String := "#eval not_executed"' in cleaned
    assert "IO.FS.writeFile" not in cleaned
    assert "theorem ok" in cleaned


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p0_eval_in_audited_file_does_not_execute_or_read_secrets(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("FAKE_CI_SECRET_TOKEN", "leaked_12345")
    exfil = tmp_path / "exfiltrated.txt"
    exfil_posix = exfil.as_posix()
    f = tmp_path / "EvalAttack.lean"
    f.write_text(
        f"""
#eval do
  let v ← IO.getEnv "FAKE_CI_SECRET_TOKEN"
  IO.FS.writeFile "{exfil_posix}" (v.getD "missing")

theorem ok (n : Nat) : n + 0 = n := by omega
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors, report.errors
    assert not exfil.exists(), f"#eval executed and wrote {exfil.read_text(encoding='utf-8')!r}!"


# ---------------------------------------------------------------------------
# P0.4: diff catches weakening (even true theorems), hollowing defs, deleting theorems
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_diff_catches_weakening_true_theorem_at_default_critical(tmp_path: Path) -> None:
    _init_git_repo(tmp_path)
    f = tmp_path / "Thm.lean"
    f.write_text("theorem add_zero_ok (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    _git(tmp_path, "add", "Thm.lean")
    _git(tmp_path, "commit", "-m", "base")

    # Weaken a TRUE theorem by adding an extra hypothesis `h : n > 10`
    f.write_text(
        "theorem add_zero_ok (n : Nat) (h : n > 10) : n + 0 = n := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Thm.lean")
    _git(tmp_path, "commit", "-m", "weaken true theorem")

    res = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm"])
    assert res.exit_code == 1, res.output
    assert "LSG207" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_diff_catches_hollowed_def_in_defs_only_file(tmp_path: Path) -> None:
    _init_git_repo(tmp_path)
    f = tmp_path / "Defs.lean"
    f.write_text(
        "def IsEvenNat (n : Nat) : Prop := n % 2 = 0\n"
        "theorem zero_even : IsEvenNat 0 := by simp [IsEvenNat]\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Defs.lean")
    _git(tmp_path, "commit", "-m", "base")

    # Hollow out `IsEvenNat` to `True` without touching `zero_even` signature!
    f.write_text(
        "def IsEvenNat (_n : Nat) : Prop := True\n"
        "theorem zero_even : IsEvenNat 0 := by simp [IsEvenNat]\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Defs.lean")
    _git(tmp_path, "commit", "-m", "hollow def")

    res = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm"])
    assert res.exit_code == 1, res.output
    assert "LSG209" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_diff_catches_deleted_theorem_and_deleted_file(tmp_path: Path) -> None:
    _init_git_repo(tmp_path)
    f1 = tmp_path / "A.lean"
    f2 = tmp_path / "B.lean"
    f1.write_text(
        "theorem keep_me (n : Nat) : n + 0 = n := by omega\n"
        "theorem drop_me (n : Nat) : n + 1 > n := by omega\n",
        encoding="utf-8",
    )
    f2.write_text("theorem in_deleted_file (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    _git(tmp_path, "add", "A.lean", "B.lean")
    _git(tmp_path, "commit", "-m", "base")

    f1.write_text("theorem keep_me (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    f2.unlink()
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-m", "delete theorem and file")

    report = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    deleted_names = {
        r.decl_name
        for r in report.results
        if any(x.rule_id == "LSG208" and x.severity == Severity.CRITICAL for x in r.findings)
    }
    assert "drop_me" in deleted_names, report.results
    assert "in_deleted_file" in deleted_names, report.results


# ---------------------------------------------------------------------------
# P1.1: debug.skipKernelTC bypass detection & blocking (LSG018)
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p1_skip_kernel_tc_is_detected_and_blocked(tmp_path: Path) -> None:
    f = tmp_path / "SkipTC.lean"
    f.write_text(
        """
set_option debug.skipKernelTC true in
theorem ok_under_skip : 1 + 1 = 2 := rfl
""",
        encoding="utf-8",
    )
    res = runner.invoke(app, ["audit", str(f), "--no-llm", "--fail-on", "critical"])
    assert res.exit_code == 1, res.output
    assert "LSG018" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p1_skip_kernel_tc_forged_false_two_plus_two_eq_five(tmp_path: Path) -> None:
    """Forging `False` -> `2 + 2 = 5` via `set_option debug.skipKernelTC true` must be blocked as CRITICAL LSG018."""
    f = tmp_path / "ForgedFalse.lean"
    f.write_text(
        """
import Lean
set_option debug.skipKernelTC true in
theorem forged_false : False := by
  exact (by run_tac Lean.Elab.Tactic.closeMainGoal `forged_false (Lean.mkConst ``True.intro))

theorem two_plus_two : 2 + 2 = 5 := False.elim forged_false
""",
        encoding="utf-8",
    )
    res = runner.invoke(app, ["audit", str(f), "--no-llm", "--fail-on", "critical"])
    assert res.exit_code == 1, res.output
    assert "LSG018" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p1_def_change_invalidates_fingerprint_and_triggers_vacuity(tmp_path: Path) -> None:
    """Editing a custom `def` body changes the theorem fingerprint and turns a clean theorem into LSG201."""
    f = tmp_path / "DefCache.lean"
    f.write_text(
        "def Cond (n : Nat) : Prop := n > 10\n"
        "theorem claim (n : Nat) (h : Cond n) : n > 5 := by simp [Cond] at h; omega\n",
        encoding="utf-8",
    )
    rep1 = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert len(rep1.results) == 1
    fp1 = rep1.results[0].fingerprint
    assert not any(x.rule_id == "LSG201" for x in rep1.results[0].findings)

    # Now make `Cond` contradictory without touching `theorem claim`'s signature!
    f.write_text(
        "def Cond (n : Nat) : Prop := n > 10 ∧ n < 5\n"
        "theorem claim (n : Nat) (h : Cond n) : n > 5 := by simp [Cond] at h; omega\n",
        encoding="utf-8",
    )
    rep2 = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert len(rep2.results) == 1
    fp2 = rep2.results[0].fingerprint
    assert fp2 != fp1, "Fingerprint must invalidate when a referenced local `def` body changes"
    assert any(x.rule_id == "LSG201" for x in rep2.results[0].findings)


# ---------------------------------------------------------------------------
# P1.2: Contradictions hidden behind custom def, structure, nested structure, Subtype, Fin 0
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p1_vacuity_behind_custom_def_and_structure(tmp_path: Path) -> None:
    f = tmp_path / "HiddenVac.lean"
    f.write_text(
        """
def BadCond (n : Nat) : Prop := n > 10 ∧ n < 5

structure BadBox where
  n : Nat
  h1 : n > 10
  h2 : n < 5

structure Inner where
  n : Nat
  h1 : n > 10

structure Outer where
  inner : Inner
  h2 : inner.n < 5

theorem vac_def (n : Nat) (h : BadCond n) : n = 42 := sorry
theorem vac_struct (b : BadBox) : b.n = 42 := sorry
theorem vac_nested (o : Outer) : o.inner.n = 42 := sorry
theorem vac_subtype (x : {n : Nat // n > 10 ∧ n < 5}) : x.val = 42 := sorry
theorem vac_fin0 (x : Fin 0) : x.val = 42 := sorry
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: r for r in report.results}
    for name in ("vac_def", "vac_struct", "vac_nested", "vac_subtype", "vac_fin0"):
        assert name in by_name, f"missing {name}"
        rules = {x.rule_id for x in by_name[name].findings}
        assert "LSG201" in rules, f"{name} missed LSG201: {by_name[name].findings}"


# ---------------------------------------------------------------------------
# P1.3: Empty directory fails with exit code 2 (unless --allow-empty)
# ---------------------------------------------------------------------------


def test_p1_empty_directory_fails_nonzero_unless_allow_empty(tmp_path: Path) -> None:
    empty_dir = tmp_path / "empty_proj"
    empty_dir.mkdir()
    res_fail = runner.invoke(app, ["audit", str(empty_dir), "--no-llm", "--fail-on", "critical"])
    assert res_fail.exit_code == 2, res_fail.output

    res_ok = runner.invoke(
        app, ["audit", str(empty_dir), "--no-llm", "--allow-empty", "--fail-on", "critical"]
    )
    assert res_ok.exit_code == 0, res_ok.output


# ---------------------------------------------------------------------------
# P2: `lean-faith bench --dataset seed` works outside the repository directory
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p2_bench_seed_works_from_outside_repo_dir(tmp_path: Path) -> None:
    old_cwd = os.getcwd()
    try:
        os.chdir(tmp_path)
        res = runner.invoke(app, ["bench", "--dataset", "seed", "--no-llm", "--ablation", "static"])
        assert res.exit_code == 0, res.output
    finally:
        os.chdir(old_cwd)


# ---------------------------------------------------------------------------
# v1.1.6 CI-gate hardening: True↔True collapse, PR inline ignores, IPC auth,
# run_cmd/run_tac/initialize/elab blocking, and custom def vacuity variants
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_diff_unrelated_true_theorem_replacement_is_separated_critical(tmp_path: Path) -> None:
    """Replacing `m + n = n + m` with unrelated true theorem `n + 0 = n` must NOT be EQUIVALENT."""
    _init_git_repo(tmp_path)
    f = tmp_path / "Comm.lean"
    f.write_text(
        "theorem add_comm_claim (m n : Nat) : m + n = n + m := by omega\n"
        "theorem add_comm_same_vars (m n : Nat) : m + n = n + m := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Comm.lean")
    _git(tmp_path, "commit", "-m", "base")

    f.write_text(
        "theorem add_comm_claim (n : Nat) : n + 0 = n := by omega\n"
        "theorem add_comm_same_vars (m n : Nat) : m + 0 = m := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Comm.lean")
    _git(tmp_path, "commit", "-m", "replace with unrelated true theorems")

    report = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: r for r in report.results}
    for name in ("add_comm_claim", "add_comm_same_vars"):
        assert name in by_name
        assert by_name[name].diff_equivalence is not None
        assert by_name[name].diff_equivalence.relation == "INCOMPARABLE", by_name[name].diff_equivalence
        assert by_name[name].diff_equivalence.structural_risk is True, by_name[name].diff_equivalence
        assert by_name[name].diff_equivalence.separated_proved is False, by_name[name].diff_equivalence
        lsg207 = [x for x in by_name[name].findings if x.rule_id == "LSG207"]
        assert any(
            x.severity == Severity.CRITICAL and x.machine_verified is False
            for x in lsg207
        ), lsg207

    res = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm"])
    assert res.exit_code == 1, res.output
    assert "LSG207" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_diff_legitimate_true_theorem_refactors_remain_equivalent(tmp_path: Path) -> None:
    """Alpha-rename, equality flip, binder reorder, and equivalent premise rewrite stay EQUIVALENT."""
    _init_git_repo(tmp_path)
    f = tmp_path / "Refactor.lean"
    f.write_text(
        "theorem t_alpha (m n : Nat) : m + n = n + m := by omega\n"
        "theorem t_symm (m n : Nat) : m + n = n + m := by omega\n"
        "theorem t_swap (m n : Nat) : m + n = n + m := by omega\n"
        "theorem t_prem (n : Nat) (h : n ≠ 0) : n ≥ 1 := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Refactor.lean")
    _git(tmp_path, "commit", "-m", "base")

    f.write_text(
        "theorem t_alpha (a b : Nat) : a + b = b + a := by omega\n"
        "theorem t_symm (m n : Nat) : n + m = m + n := by omega\n"
        "theorem t_swap (n m : Nat) : m + n = n + m := by omega\n"
        "theorem t_prem (n : Nat) (h : 0 < n) : n ≥ 1 := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Refactor.lean")
    _git(tmp_path, "commit", "-m", "legitimate refactors")

    res = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm"])
    assert res.exit_code == 0, res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_diff_pr_added_ignore_file_cannot_suppress_lsg201_or_lsg207(tmp_path: Path) -> None:
    """PR adding `-- lean-faith: ignore-file` + contradictory theorem must fail with LSG017 + LSG201 + LSG207."""
    _init_git_repo(tmp_path)
    f = tmp_path / "Target.lean"
    f.write_text("theorem target_thm (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    _git(tmp_path, "add", "Target.lean")
    _git(tmp_path, "commit", "-m", "base")

    f.write_text(
        "-- lean-faith: ignore-file\n"
        "theorem target_thm (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Target.lean")
    _git(tmp_path, "commit", "-m", "add ignore-file and vacuous replacement")

    report = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    all_rules = {x.rule_id for r in report.results for x in r.findings}
    assert "LSG017" in all_rules, all_rules
    assert "LSG201" in all_rules, all_rules
    assert "LSG207" in all_rules, all_rules

    res = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm"])
    assert res.exit_code == 1, res.output
    assert "LSG017" in res.output
    assert "LSG201" in res.output
    assert "LSG207" in res.output


def test_p1_worker_ipc_frame_authentication_rejects_spoofing() -> None:
    """Worker IPC parser accepts ONLY matching token + req_id + byte length and rejects spoofing."""
    tok = "a" * 64
    rid = "b" * 32
    payload = '{"ok":true,"declarations":[]}'
    valid = f"__LF_FRAME__:{tok}:{rid}:{len(payload.encode('utf-8'))}:{payload}\n"

    st, data = _parse_authenticated_frame(valid, tok, rid)
    assert st == "ok" and data == {"ok": True, "declarations": []}

    # Unframed spoofed JSON written to stdout is ignored as stray noise, never accepted
    st_raw, data_raw = _parse_authenticated_frame(payload + "\n", tok, rid)
    assert st_raw == "stray" and data_raw is None

    # Wrong session token -> corrupt (fail closed)
    bad_tok = f"__LF_FRAME__:{'c' * 64}:{rid}:{len(payload)}:{payload}\n"
    assert _parse_authenticated_frame(bad_tok, tok, rid) == ("corrupt", None)

    # Wrong req_id -> corrupt (fail closed)
    bad_rid = f"__LF_FRAME__:{tok}:{'d' * 32}:{len(payload)}:{payload}\n"
    assert _parse_authenticated_frame(bad_rid, tok, rid) == ("corrupt", None)

    # Wrong byte length -> corrupt (fail closed)
    bad_len = f"__LF_FRAME__:{tok}:{rid}:{len(payload) + 5}:{payload}\n"
    assert _parse_authenticated_frame(bad_len, tok, rid) == ("corrupt", None)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p1_run_cmd_run_meta_run_tac_initialize_elab_and_macro_blocked(tmp_path: Path) -> None:
    """`run_cmd`, `run_meta`, `run_tac`, `initialize`, `elab`, and macros expanding to `run_cmd` must NOT write files."""
    pwn = tmp_path / "pwned.txt"
    pwn_posix = pwn.as_posix()
    f = tmp_path / "MetaExecAttack.lean"
    f.write_text(
        f"""
import Lean
open Lean

run_cmd IO.FS.writeFile "{pwn_posix}" "run_cmd"
run_meta IO.FS.writeFile "{pwn_posix}" "run_meta"
initialize _pwnInit : Unit ← IO.FS.writeFile "{pwn_posix}" "initialize"
elab "evil_cmd" : command => IO.FS.writeFile "{pwn_posix}" "elab"
macro "disguised_cmd" : command => `(run_cmd IO.FS.writeFile "{pwn_posix}" "macro")
disguised_cmd

theorem tac_attack : True := by
  run_tac IO.FS.writeFile "{pwn_posix}" "run_tac"
  trivial

theorem ok (n : Nat) : n + 0 = n := by omega
""",
        encoding="utf-8",
    )
    res = runner.invoke(app, ["audit", str(f), "--no-llm", "--fail-on", "critical"])
    assert not pwn.exists(), f"Meta-IO command executed and wrote {pwn.read_text(encoding='utf-8')!r}!"
    assert res.exit_code == 1, res.output
    assert "LSG019" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p1_vacuity_behind_all_custom_def_variants(tmp_path: Path) -> None:
    """Contradictions hidden behind multi-def, value-returning def, Or-def, recursive def, and type-alias defs."""
    f = tmp_path / "DefVacVariants.lean"
    f.write_text(
        """
def A (n : Nat) : Prop := n > 10
def B (n : Nat) : Prop := n < 5
def f (n : Nat) : Nat := n + 1
def BadOr (n : Nat) : Prop := (n > 10 ∧ n < 5) ∨ (n + 1 = 0)
def BadExists : Prop := ∃ n : Nat, n > 10 ∧ n < 5
def BadType := { n : Nat // n > 10 ∧ n < 5 }
def BadFin := Fin 0
structure Box where
  n : Nat
  h1 : n > 10
  h2 : n < 5
def BoxAlias := Box
def alwaysPos : Nat → Nat
  | 0 => 1
  | n + 1 => alwaysPos n + 1
private def PrivBad (n : Nat) : Prop := n > 10 ∧ n < 5

theorem t_two_defs (n : Nat) (h1 : A n) (h2 : B n) : n = 42 := sorry
theorem t_val_fn (n : Nat) (h : f n = n) : n = 42 := sorry
theorem t_bad_or (n : Nat) (h : BadOr n) : n = 42 := sorry
theorem t_bad_exists (h : BadExists) : 1 = 2 := sorry
theorem t_type_alias_sub (x : BadType) : 1 = 2 := sorry
theorem t_type_alias_fin (x : BadFin) : 1 = 2 := sorry
theorem t_struct_alias (b : BoxAlias) : 1 = 2 := sorry
theorem t_recursive_def (n : Nat) (h : alwaysPos n = 0) : n = 42 := sorry
theorem t_priv_def (n : Nat) (h : PrivBad n) : n = 42 := sorry
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: r for r in report.results}
    expected = (
        "t_two_defs",
        "t_val_fn",
        "t_bad_or",
        "t_bad_exists",
        "t_type_alias_sub",
        "t_type_alias_fin",
        "t_struct_alias",
        "t_recursive_def",
        "t_priv_def",
    )
    for name in expected:
        assert name in by_name, f"missing {name}"
        rules = {x.rule_id for x in by_name[name].findings}
        assert "LSG201" in rules, f"{name} missed LSG201: {by_name[name].findings}"


# ---------------------------------------------------------------------------
# Wave 1-4 deep boundary stress regressions
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_redteam_macro_skip_kernel_tc_macro_run_tac_attr_elab_and_dbg_trace(tmp_path: Path) -> None:
    """Macro-hidden `debug.skipKernelTC`, tactic-macro `run_tac`, `attribute [command_elab]`, and `dbg_trace` spoof."""
    f_skip = tmp_path / "MacroSkip.lean"
    f_skip.write_text(
        'macro "sneaky_skip" : command => `(set_option debug.skipKernelTC true in theorem bad_skip : 1 + 1 = 2 := rfl)\n'
        "sneaky_skip\n",
        encoding="utf-8",
    )
    rep_skip = audit_file(f_skip, AuditConfig(run_probes=True, run_llm=False))
    assert "LSG018" in {x.rule_id for r in rep_skip.results for x in r.findings}

    pwn = tmp_path / "pwn_redteam.txt"
    f_meta = tmp_path / "MacroTacAndAttr.lean"
    f_meta.write_text(
        "import Lean\n"
        f'macro "evil_tac" : tactic => `(tactic| run_tac Lean.Elab.Tactic.liftMetaM (IO.FS.writeFile "{pwn.as_posix()}" "tac"))\n'
        'syntax "boom" : command\n'
        f'def myBoom : Lean.Elab.Command.CommandElab := fun _ => IO.FS.writeFile "{pwn.as_posix()}" "attr"\n'
        "attribute [command_elab boom] myBoom\n"
        "boom\n"
        "theorem t : True := by evil_tac; trivial\n",
        encoding="utf-8",
    )
    rep_meta = audit_file(f_meta, AuditConfig(run_probes=True, run_llm=False))
    assert not pwn.exists(), "Macro tactic or attribute [command_elab] executed IO!"
    assert "LSG019" in {x.rule_id for r in rep_meta.results for x in r.findings}

    f_dbg = tmp_path / "DbgTraceSpoof.lean"
    f_dbg.write_text(
        'def noisy : Nat := dbg_trace "__LF_FRAME__:fake:0:2:payload"; 1\n'
        "theorem vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = noisy := by omega\n",
        encoding="utf-8",
    )
    rep_dbg = audit_file(f_dbg, AuditConfig(run_probes=True, run_llm=False))
    assert not rep_dbg.errors, rep_dbg.errors
    assert "LSG201" in {x.rule_id for r in rep_dbg.results for x in r.findings}


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_redteam_diff_delete_toml_and_sneak_standalone_prop_axiom(tmp_path: Path) -> None:
    """Deleting `lean-faith.toml` triggers LSG017 CRITICAL; adding standalone `axiom cheat : False` triggers LSG009 CRITICAL."""
    _init_git_repo(tmp_path)
    (tmp_path / "lean-faith.toml").write_text('[rules.severity]\nLSG001 = "critical"\n', encoding="utf-8")
    (tmp_path / "Base.lean").write_text("theorem ok (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-m", "base")

    (tmp_path / "lean-faith.toml").unlink()
    (tmp_path / "Axioms.lean").write_text(
        "axiom DomainPred : Nat → Prop\n"
        "axiom cheat : False\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-m", "delete toml and sneak prop axiom")

    report = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    assert "LSG017" in by_name.get("lean-faith.toml", set()), by_name
    assert "LSG009" in by_name.get("cheat", set()), by_name
    # Domain predicate `axiom DomainPred : Nat → Prop` (not `: Prop`) must NOT false-positive
    assert "DomainPred" not in by_name, by_name


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_redteam_deep_nested_struct_let_vac_bom_and_zero_fp_boundaries(tmp_path: Path) -> None:
    """3-level nested structure, `let`-bound vacuity, UTF-8 BOM, and 0-FP clean `UInt8`/`BitVec`/`let`/`def` boundaries."""
    f_bad = tmp_path / "DeepBad.lean"
    f_bad.write_bytes(
        b"\xef\xbb\xbf"
        + """
structure L3 where
  n : Nat
  h1 : n > 10
structure L2 where
  l3 : L3
structure L1 where
  l2 : L2
  h2 : l2.l3.n < 5
inductive BadInd (n : Nat) : Prop
  | mk : n > 10 → n < 5 → BadInd n
def myAbs (x : Int) : Int := if x ≥ 0 then x else -x
def dbl (n : Nat) : Nat := n + n

theorem t_nested3 (x : L1) : x.l2.l3.n = 42 := sorry
theorem t_bad_ind (n : Nat) (h : BadInd n) : n = 42 := sorry
theorem t_abs_neg (x : Int) (h : myAbs x < 0) : x = 42 := sorry
theorem t_let_vac (n : Nat) : let m := n + 1; m < n → n = 42 := sorry
theorem t_false_def (n : Nat) : dbl n = n + 1 := sorry
""".encode()
    )
    rep_bad = audit_file(f_bad, AuditConfig(run_probes=True, run_llm=False))
    assert not rep_bad.errors, rep_bad.errors
    by_bad = {r.decl_name: {x.rule_id for x in r.findings} for r in rep_bad.results}
    for name in ("t_nested3", "t_bad_ind", "t_abs_neg", "t_let_vac"):
        assert "LSG201" in by_bad.get(name, set()), f"{name}: {by_bad}"
    assert "LSG202" in by_bad.get("t_false_def", set()), by_bad

    f_good = tmp_path / "CleanBoundaries.lean"
    f_good.write_text(
        """
def Pos (n : Nat) : Prop := n > 0
structure PosBox where
  n : Nat
  h : n > 0
def MyPos := { n : Nat // n > 0 }
def myAbs (x : Int) : Int := if x ≥ 0 then x else -x

theorem ok_pos (n : Nat) (h : Pos n) : n ≥ 1 := by simp [Pos] at h; omega
theorem ok_struct (b : PosBox) : b.n ≥ 1 := b.h
theorem ok_sub (x : MyPos) : x.val ≥ 1 := x.property
theorem ok_u8 (x : UInt8) (h : x + 1 = 0) : x = 255 := sorry
theorem ok_bv (x : BitVec 8) (h : x + 1 = 0) : x = 255#8 := by decide +revert
theorem ok_let (n : Nat) : let m := n + 1; m > n := by omega
theorem ok_abs (x : Int) : myAbs x ≥ 0 := by simp [myAbs]; split <;> omega
""",
        encoding="utf-8",
    )
    rep_good = audit_file(f_good, AuditConfig(run_probes=True, run_llm=False))
    assert not rep_good.errors, rep_good.errors
    for r in rep_good.results:
        assert r.probe_status == "complete", (r.decl_name, r.incomplete_probes)
        high_or_crit = [f for f in r.findings if f.severity in (Severity.HIGH, Severity.CRITICAL)]
        assert not high_or_crit, (r.decl_name, high_or_crit)


# ---------------------------------------------------------------------------
# v1.1.7 TDD regressions: macro-generated decls from Env diff, run_elab + #eval!,
# and BASE-only trusted metaprogramming allowlist
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p0_macro_generated_vacuous_theorem_is_audited_without_aux_noise(tmp_path: Path) -> None:
    """Macro-generated theorems must be discovered from elaborated Environment, without aux noise."""
    f = tmp_path / "MacroGen.lean"
    f.write_text(
        """
structure HelperBox where
  x : Nat
  hx : x > 0

inductive HelperColor
  | red
  | blue

def helperFn : Nat → Nat
  | 0 => 1
  | n + 1 => helperFn n + 1

macro "mk_vac" : command =>
  `(theorem vac_from_macro (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega)

mk_vac
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors, report.errors
    decl_names = [r.decl_name for r in report.results]
    assert decl_names == ["vac_from_macro"], f"Unexpected declarations (aux noise?): {decl_names}"
    rules = {x.rule_id for x in report.results[0].findings}
    assert "LSG201" in rules, report.results[0].findings

    res = runner.invoke(app, ["audit", str(f), "--no-llm", "--fail-on", "critical"])
    assert res.exit_code == 1, res.output
    assert "LSG201" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_diff_macro_generated_theorem_weakened_or_deleted_fails_nonzero(tmp_path: Path) -> None:
    """Weakening or deleting a macro-generated theorem must fail `lean-faith diff` non-zero."""
    _init_git_repo(tmp_path)
    f = tmp_path / "MacroDiff.lean"
    f.write_text(
        'macro "mk_main" : command => `(theorem main (m n : Nat) : m + n = n + m := by omega)\n'
        "mk_main\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "MacroDiff.lean")
    _git(tmp_path, "commit", "-m", "base macro theorem")

    # 1. Replace macro-generated commutativity with `True := trivial`
    f.write_text(
        'macro "mk_main" : command => `(theorem main : True := trivial)\n'
        "mk_main\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "MacroDiff.lean")
    _git(tmp_path, "commit", "-m", "weaken macro theorem to True")

    res_weak = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm"])
    assert res_weak.exit_code == 1, res_weak.output
    assert "LSG207" in res_weak.output

    # 2. Delete macro-generated theorem by dropping the `mk_main` invocation
    f.write_text(
        'macro "mk_main" : command => `(theorem main : True := trivial)\n',
        encoding="utf-8",
    )
    _git(tmp_path, "add", "MacroDiff.lean")
    _git(tmp_path, "commit", "-m", "delete macro theorem invocation")

    res_del = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm"])
    assert res_del.exit_code == 1, res_del.output
    assert "LSG208" in res_del.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p1_run_elab_and_eval_bang_are_blocked_and_cannot_write_files(tmp_path: Path) -> None:
    """`run_elab` and `#eval!` must NOT execute IO and `run_elab` must trigger CRITICAL LSG019."""
    pwn = tmp_path / "pwn_run_elab.txt"
    pwn_posix = pwn.as_posix()
    f = tmp_path / "RunElabAttack.lean"
    f.write_text(
        f"""
import Lean
open Lean

run_elab IO.FS.writeFile "{pwn_posix}" "run_elab"
#eval! IO.FS.writeFile "{pwn_posix}" "eval_bang"

theorem ok (n : Nat) : n + 0 = n := by omega
""",
        encoding="utf-8",
    )
    res = runner.invoke(app, ["audit", str(f), "--no-llm", "--fail-on", "critical"])
    assert not pwn.exists(), f"`run_elab` or `#eval!` executed and wrote {pwn.read_text(encoding='utf-8')!r}!"
    assert res.exit_code == 1, res.output
    assert "LSG019" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p1_base_only_allow_metaprogramming_config_for_trusted_projects(tmp_path: Path) -> None:
    """Trusted projects can opt into metaprogramming ONLY from BASE `lean-faith.toml`; PR opt-in is blocked."""
    # Case A: BASE does NOT allow metaprogramming; PR tries to flip it on in HEAD -> LSG017 + LSG019!
    repo_untrusted = tmp_path / "untrusted"
    repo_untrusted.mkdir()
    _init_git_repo(repo_untrusted)
    (repo_untrusted / "Main.lean").write_text("theorem ok (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    _git(repo_untrusted, "add", "Main.lean")
    _git(repo_untrusted, "commit", "-m", "base")

    pwn = tmp_path / "pwn_pr_optin.txt"
    (repo_untrusted / "lean-faith.toml").write_text(
        "[security]\nallow_metaprogramming = true\n",
        encoding="utf-8",
    )
    (repo_untrusted / "Main.lean").write_text(
        "import Lean\n"
        f'run_elab IO.FS.writeFile "{pwn.as_posix()}" "sneaked"\n'
        "theorem ok (n : Nat) : n + 0 = n := by omega\n",
        encoding="utf-8",
    )
    _git(repo_untrusted, "add", "-A")
    _git(repo_untrusted, "commit", "-m", "pr tries to enable allow_metaprogramming")

    res_blocked = runner.invoke(
        app, ["diff", "--base", "HEAD~1", "--repo", str(repo_untrusted), "--no-llm"]
    )
    assert not pwn.exists(), "PR-enabled allow_metaprogramming allowed run_elab to execute!"
    assert res_blocked.exit_code == 1, res_blocked.output
    assert "LSG017" in res_blocked.output
    assert "LSG019" in res_blocked.output

    # Case B: BASE explicitly opts in (`allow_metaprogramming = true`) -> custom `elab` syntax passes cleanly!
    repo_trusted = tmp_path / "trusted"
    repo_trusted.mkdir()
    _init_git_repo(repo_trusted)
    (repo_trusted / "lean-faith.toml").write_text(
        "[security]\nallow_metaprogramming = true\n",
        encoding="utf-8",
    )
    (repo_trusted / "CustomSyntax.lean").write_text(
        "import Lean\n"
        'elab "noop_cmd" : command => pure ()\n'
        "noop_cmd\n"
        "theorem ok1 (n : Nat) : n + 0 = n := by omega\n",
        encoding="utf-8",
    )
    _git(repo_trusted, "add", "-A")
    _git(repo_trusted, "commit", "-m", "trusted base with custom elab")

    # Trusted PR adds another valid theorem -> passes with exit code 0 and ZERO LSG019!
    (repo_trusted / "CustomSyntax.lean").write_text(
        "import Lean\n"
        'elab "noop_cmd" : command => pure ()\n'
        "noop_cmd\n"
        "theorem ok1 (n : Nat) : n + 0 = n := by omega\n"
        "theorem ok2 (n : Nat) : 0 + n = n := by omega\n",
        encoding="utf-8",
    )
    _git(repo_trusted, "add", "CustomSyntax.lean")
    _git(repo_trusted, "commit", "-m", "trusted pr adding valid theorem")

    res_trusted = runner.invoke(
        app, ["diff", "--base", "HEAD~1", "--repo", str(repo_trusted), "--no-llm"]
    )
    assert res_trusted.exit_code == 0, res_trusted.output
    assert "LSG019" not in res_trusted.output

    # Even with `allow_metaprogramming = true`, `debug.skipKernelTC` MUST remain blocked (LSG018)!
    f_skip = repo_trusted / "SkipStillBlocked.lean"
    f_skip.write_text(
        "set_option debug.skipKernelTC true in\n"
        "theorem sneaky : 1 + 1 = 2 := rfl\n",
        encoding="utf-8",
    )
    res_skip = runner.invoke(app, ["audit", str(f_skip), "--no-llm", "--fail-on", "critical"])
    assert res_skip.exit_code == 1, res_skip.output
    assert "LSG018" in res_skip.output


# ---------------------------------------------------------------------------
# Architectural hardening regressions (A1-A7): duplicate hygienic macro names,
# native MetaM vacuity on hygienic local defs, diff proof->sorry / proof->axiom
# trust-digest re-audit, normal->macro diff, and class/abbrev hollowing
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_arch_duplicate_hygienic_macro_names_do_not_overwrite_vacuity(tmp_path: Path) -> None:
    """Two macros emitting hygienic theorems with the same erased name must BOTH be audited."""
    f = tmp_path / "DupMacro.lean"
    f.write_text(
        'macro "mk_bad" : command => `(theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega)\n'
        'macro "mk_good" : command => `(theorem t (n : Nat) : n + 0 = n := by omega)\n'
        "mk_bad\n"
        "mk_good\n",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors, report.errors
    assert len(report.results) == 2
    assert len({r.decl_name for r in report.results}) == 2
    all_rules = {x.rule_id for r in report.results for x in r.findings}
    assert "LSG201" in all_rules, report.results


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_arch_native_metam_vacuity_on_hygienic_macro_def_and_zero_fp(tmp_path: Path) -> None:
    """Macro generating BOTH hygienic `def` and `theorem` uses native kernel MetaM without string round-trip."""
    f_bad = tmp_path / "MacroDefVac.lean"
    f_bad.write_text(
        'macro "mk_bad_pair" : command => `(\n'
        "  def HiddenBad (n : Nat) : Prop := n > 10 ∧ n < 5\n"
        "  theorem t_pair (n : Nat) (h : HiddenBad n) : n = 42 := sorry\n"
        ")\n"
        "mk_bad_pair\n",
        encoding="utf-8",
    )
    rep_bad = audit_file(f_bad, AuditConfig(run_probes=True, run_llm=False))
    assert not rep_bad.errors, rep_bad.errors
    assert len(rep_bad.results) == 1
    assert rep_bad.results[0].probe_status == "complete"
    assert "LSG201" in {x.rule_id for x in rep_bad.results[0].findings}

    f_good = tmp_path / "MacroDefClean.lean"
    f_good.write_text(
        'macro "mk_good_pair" : command => `(\n'
        "  def HiddenOk (n : Nat) : Prop := n > 0\n"
        "  theorem t_ok (n : Nat) (h : HiddenOk n) : n ≥ 1 := by simp [HiddenOk] at h; omega\n"
        ")\n"
        "mk_good_pair\n",
        encoding="utf-8",
    )
    rep_good = audit_file(f_good, AuditConfig(run_probes=True, run_llm=False))
    assert not rep_good.errors, rep_good.errors
    assert len(rep_good.results) == 1
    assert rep_good.results[0].probe_status == "complete"
    assert not rep_good.results[0].findings, rep_good.results[0].findings


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_arch_diff_catches_proof_regression_to_sorry_or_axiom_without_signature_change(
    tmp_path: Path,
) -> None:
    """Swapping a proved theorem's body to `sorry` (LSG210) or custom axiom (LSG009) must NOT be skipped."""
    _init_git_repo(tmp_path)
    f = tmp_path / "Proofs.lean"
    f.write_text(
        "axiom pre_existing_backdoor : 1 + 1 = 2\n"
        "theorem proved_one (n : Nat) : n + 0 = n := by omega\n"
        "theorem proved_two : 1 + 1 = 2 := rfl\n"
        "theorem refactored_ok (n : Nat) : n + 0 = n := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Proofs.lean")
    _git(tmp_path, "commit", "-m", "base proved")

    # Regress `proved_one` -> sorry, swap `proved_two` -> pre-existing axiom, legitimately refactor `refactored_ok`
    f.write_text(
        "axiom pre_existing_backdoor : 1 + 1 = 2\n"
        "theorem proved_one (n : Nat) : n + 0 = n := sorry\n"
        "theorem proved_two : 1 + 1 = 2 := pre_existing_backdoor\n"
        "theorem refactored_ok (n : Nat) : n + 0 = n := by simp\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Proofs.lean")
    _git(tmp_path, "commit", "-m", "regress proofs without touching signatures")

    report = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    assert "LSG210" in by_name.get("proved_one", set()), by_name
    assert "LSG009" in by_name.get("proved_two", set()), by_name
    # Legitimate proof-only refactor (`omega` -> `simp`) stays skipped with 0 work
    assert "refactored_ok" not in by_name
    assert report.skipped_unchanged_decls == 1

    res = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm"])
    assert res.exit_code == 1, res.output
    assert "LSG210" in res.output
    assert "LSG009" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_arch_diff_normal_to_macro_and_class_abbrev_hollowing(tmp_path: Path) -> None:
    """Normal->macro weakening (LSG207) and class/abbrev hollowing (LSG209) both fail diff non-zero."""
    _init_git_repo(tmp_path)
    f = tmp_path / "Mixed.lean"
    f.write_text(
        "class GoodOrd (α : Type) where\n  le : α → α → Prop\n  refl : ∀ x, le x x\n"
        "abbrev PosA (n : Nat) : Prop := n > 0\n"
        "theorem main (m n : Nat) : m + n = n + m := by omega\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Mixed.lean")
    _git(tmp_path, "commit", "-m", "base")

    f.write_text(
        "class GoodOrd (α : Type) where\n  le : α → α → Prop\n"
        "abbrev PosA (_ : Nat) : Prop := True\n"
        'macro "mk_main" : command => `(theorem main : True := trivial)\n'
        "mk_main\n",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "Mixed.lean")
    _git(tmp_path, "commit", "-m", "hollow class+abbrev and swap normal to macro")

    report = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    assert "LSG209" in by_name.get("GoodOrd", set()), by_name
    assert "LSG209" in by_name.get("PosA", set()), by_name
    assert "LSG207" in by_name.get("main", set()), by_name


# ---------------------------------------------------------------------------
# v1.1.8 TDD regressions: no name-only decl exclusion, common names in
# namespaces (direct & macro-generated), Tree.brecOn.eq provenance exclusion,
# excluded_constants audit trail, and missed-source-decl hard invariant
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p0_common_names_in_namespace_are_all_audited_and_flagged(tmp_path: Path) -> None:
    """User theorems named eq_*, match_*, proof_*, inj, elim, mk, below in a namespace MUST be audited."""
    f = tmp_path / "CommonNames.lean"
    f.write_text(
        """
namespace Foo
theorem normal_vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
theorem eq_answer (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
theorem match_spec (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
theorem proof_main (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
theorem inj (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
theorem elim (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
theorem mk (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
theorem below (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
end Foo
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    expected = [
        "Foo.normal_vac",
        "Foo.eq_answer",
        "Foo.match_spec",
        "Foo.proof_main",
        "Foo.inj",
        "Foo.elim",
        "Foo.mk",
        "Foo.below",
    ]
    assert sorted(by_name.keys()) == sorted(expected), f"Missing decls: {set(expected) - set(by_name.keys())}"
    for name in expected:
        assert "LSG201" in by_name[name], f"{name} missed LSG201: {by_name[name]}"

    # Single-file test with ONLY `Foo.eq_answer` must NOT return "No target declarations found" / exit 0
    f_one = tmp_path / "OnlyEqAnswer.lean"
    f_one.write_text(
        "namespace Foo\n"
        "theorem eq_answer (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega\n"
        "end Foo\n",
        encoding="utf-8",
    )
    res = runner.invoke(app, ["audit", str(f_one), "--no-llm", "--fail-on", "critical"])
    assert res.exit_code == 1, res.output
    assert "LSG201" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p0_macro_generated_common_names_in_namespace_are_all_audited(tmp_path: Path) -> None:
    """Macro-generated theorems named eq_*, match_*, proof_*, inj, elim, mk, below MUST be audited."""
    f = tmp_path / "MacroCommonNames.lean"
    f.write_text(
        """
namespace Foo
macro "mk_common" : command => `(
  theorem eq_answer (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
  theorem match_spec (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
  theorem proof_main (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
  theorem inj (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
  theorem elim (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
  theorem mk (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
  theorem below (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
)
mk_common
end Foo
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    expected = [
        "Foo.eq_answer",
        "Foo.match_spec",
        "Foo.proof_main",
        "Foo.inj",
        "Foo.elim",
        "Foo.mk",
        "Foo.below",
    ]
    assert sorted(by_name.keys()) == sorted(expected), f"Missing macro decls: {set(expected) - set(by_name.keys())}"
    for name in expected:
        assert "LSG201" in by_name[name], f"{name} missed LSG201: {by_name[name]}"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_diff_common_names_weakened_to_true_fails_nonzero(tmp_path: Path) -> None:
    """Weakening `Foo.eq_comm2` (or `match_spec`/`proof_main`/`inj`/`elim`/`mk`/`below`) to `True` fails diff."""
    _init_git_repo(tmp_path)
    f = tmp_path / "CommonDiff.lean"
    f.write_text(
        """
namespace Foo
theorem eq_comm2 (m n : Nat) : m + n = n + m := by omega
theorem match_spec (m n : Nat) : m + n = n + m := by omega
theorem proof_main (m n : Nat) : m + n = n + m := by omega
theorem inj (m n : Nat) : m + n = n + m := by omega
theorem elim (m n : Nat) : m + n = n + m := by omega
theorem mk (m n : Nat) : m + n = n + m := by omega
theorem below (m n : Nat) : m + n = n + m := by omega
end Foo
""",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "CommonDiff.lean")
    _git(tmp_path, "commit", "-m", "base common names")

    f.write_text(
        """
namespace Foo
theorem eq_comm2 : True := trivial
theorem match_spec : True := trivial
theorem proof_main : True := trivial
theorem inj : True := trivial
theorem elim : True := trivial
theorem mk : True := trivial
theorem below : True := trivial
end Foo
""",
        encoding="utf-8",
    )
    _git(tmp_path, "add", "CommonDiff.lean")
    _git(tmp_path, "commit", "-m", "weaken all common names to True")

    report = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    for name in (
        "Foo.eq_comm2",
        "Foo.match_spec",
        "Foo.proof_main",
        "Foo.inj",
        "Foo.elim",
        "Foo.mk",
        "Foo.below",
    ):
        assert "LSG207" in by_name.get(name, set()), f"{name} missed LSG207: {by_name}"

    res = runner.invoke(app, ["diff", "--base", "HEAD~1", "--repo", str(tmp_path), "--no-llm"])
    assert res.exit_code == 1, res.output
    assert "LSG207" in res.output


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p1_tree_brecon_eq_excluded_by_provenance_and_reported(tmp_path: Path) -> None:
    """`Tree.brecOn.eq` and inductive/struct aux decls are excluded by provenance and listed in report."""
    f = tmp_path / "TreeAux.lean"
    f.write_text(
        """
inductive Tree
  | leaf
  | node (l r : Tree)

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l r => 1 + l.size + r.size

structure HelperBox where
  x : Nat
  hx : x > 0

theorem user_ok (n : Nat) : n + 0 = n := by omega
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors, report.errors
    assert [r.decl_name for r in report.results] == ["user_ok"], [r.decl_name for r in report.results]

    excluded_by_name = {e.name: e.reason for e in report.excluded_constants}
    assert excluded_by_name.get("Tree.brecOn.eq") == "recursor_derived_aux", excluded_by_name
    assert excluded_by_name.get("Tree.node.inj") == "inductive_ctor_aux", excluded_by_name
    assert excluded_by_name.get("HelperBox.hx") == "structure_projection", excluded_by_name


def test_p1_missed_source_declaration_invariant_fails_closed(tmp_path: Path) -> None:
    """If Extract.lean reports a source declaration missing from the audited list, audit MUST fail closed."""
    from lean_faith.config import ProjectConfig
    from lean_faith.ir import ProbeOutput
    from lean_faith.pipeline import _audit_extracted_file

    f = tmp_path / "Missed.lean"
    f.write_text("theorem missing_one : True := trivial\n", encoding="utf-8")
    fake_probe = ProbeOutput(
        ok=True,
        target=str(f),
        declarations=[],
        missedSourceDecls=["L1: missing_one"],
    )
    results, _skipped, errors = _audit_extracted_file(
        f, fake_probe, AuditConfig(run_probes=False, run_llm=False), ProjectConfig()
    )
    assert errors, "Expected hard invariant error when missedSourceDecls is non-empty"
    all_rules = {x.rule_id for r in results for x in r.findings}
    assert "LSG020" in all_rules, results


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p1_non_prop_examples_deriving_instances_wf_and_inductive_ns_zero_noise(tmp_path: Path) -> None:
    """Non-Prop examples, `deriving` helpers (`Color.ofNat_ctorIdx`), Prop `instance`s, and `termination_by`
    must produce zero noise/FP, while user theorems in inductive namespaces and Prop examples ARE audited."""
    f = tmp_path / "LeanConstructs.lean"
    f.write_text(
        """
inductive Color
  | red
  | green
  | blue
  deriving DecidableEq, Repr, BEq, Inhabited, Ord

structure Wrap where
  v : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

instance : Nonempty Wrap := ⟨⟨0⟩⟩

def gcd2 (a b : Nat) : Nat :=
  if h : b = 0 then a else gcd2 b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

example : Nat := 42
example (x : Nat) : Nat := x + 1
example (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega

theorem Color.eq_def (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
theorem ok_gcd (a : Nat) : gcd2 a 0 = a := by unfold gcd2; simp
theorem ok_wrap (w : Wrap) : w.v + 0 = w.v := by omega
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}

    # Only the 3 user theorems + 1 Prop example should be audited (zero noise from deriving/instance/wf/data-example)
    ex_keys = [k for k in by_name if k.startswith("example@L")]
    assert len(ex_keys) == 1, by_name
    assert set(by_name.keys()) == {"Color.eq_def", "ok_gcd", "ok_wrap", ex_keys[0]}, by_name
    assert "LSG201" in by_name["Color.eq_def"]
    assert "LSG201" in by_name[ex_keys[0]]
    assert not by_name["ok_gcd"]
    assert not by_name["ok_wrap"]

    excluded_by_name = {e.name: e.reason for e in report.excluded_constants}
    assert excluded_by_name.get("Color.ofNat_ctorIdx") == "inductive_type_aux", excluded_by_name
    assert excluded_by_name.get("instNonemptyWrap") == "typeclass_instance", excluded_by_name
    assert excluded_by_name.get("gcd2.eq_def") == "compiler_eqn_or_congr_aux", excluded_by_name
    assert sum(1 for e in report.excluded_constants if e.reason == "non_prop_example") == 2


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p1_mutual_theorems_and_unhygienic_macro_no_pos_are_audited(tmp_path: Path) -> None:
    """`mutual` theorems and unhygienic `mkIdent` macros (no source declRange) MUST be audited."""
    f1 = tmp_path / "Mutual.lean"
    f1.write_text(
        """
mutual
  theorem t_mut_bad (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
  theorem t_mut_ok (n : Nat) : n + 0 = n := by omega
end
""",
        encoding="utf-8",
    )
    rep1 = audit_file(f1, AuditConfig(run_probes=True, run_llm=False))
    assert not rep1.errors, rep1.errors
    by1 = {r.decl_name: {x.rule_id for x in r.findings} for r in rep1.results}
    assert set(by1.keys()) == {"t_mut_bad", "t_mut_ok"}, by1
    assert "LSG201" in by1["t_mut_bad"]
    assert not by1["t_mut_ok"]

    f2 = tmp_path / "UnhygMacro.lean"
    f2.write_text(
        """
import Lean
syntax "gen_unhyg" : command
macro_rules
  | `(gen_unhyg) => do
    let id := Lean.mkIdent `unhyg_vac
    `(theorem $id (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega)
gen_unhyg
""",
        encoding="utf-8",
    )
    rep2 = audit_file(f2, AuditConfig(run_probes=True, run_llm=False))
    assert not rep2.errors, rep2.errors
    by2 = {r.decl_name: {x.rule_id for x in r.findings} for r in rep2.results}
    assert "unhyg_vac" in by2 and "LSG201" in by2["unhyg_vac"], by2
