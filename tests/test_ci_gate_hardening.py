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
from lean_faith.lean_runner import _base_env, sanitize_lean_source_for_probe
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
def test_p2_bench_seed_works_from_outside_repo_dir(tmp_path: Path) -> None:
    old_cwd = os.getcwd()
    try:
        os.chdir(tmp_path)
        res = runner.invoke(app, ["bench", "--dataset", "seed", "--no-llm", "--ablation", "static"])
        assert res.exit_code == 0, res.output
    finally:
        os.chdir(old_cwd)
