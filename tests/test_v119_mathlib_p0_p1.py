"""Regression tests for v1.1.9 Mathlib real-world P0 & P1 fixes.

P0:
  1. diff BASE temp files preserve Lake project context (`lake_root` / `LEAN_PATH`)
     so BASE-vs-HEAD LSG207/LSG208/LSG209/LSG210 & `skipped_unchanged_decls` work in Lake repos.
  2. Lean 4 `module` system (`public import`) does not trigger false-positive LSG009 via
     `Lean.collectAxioms` / `exportedAxiomsExt`.
  3. Cross-toolchain `ensure_extract_binary(lake_root=...)` propagates `lean-toolchain` into
     `probe_dir`, keys cache per toolchain, and falls back to `lean --run` on DLL crash (`0xC0000139`).
  4. `Plausible` runs batched, respects `total_timeout_s` deadline, and timeouts do not turn
     `probe_status` into `INCOMPLETE`.
  5. Standalone `Prop`-typed `axiom` declarations are audited in `audit_file` (`LSG009 CRITICAL`)
     while non-`Prop` domain axioms (`Nat → Prop`) are excluded cleanly.

P1:
  6. Local-def leakage: traps inside helper `def` bodies do not pollute theorems that reference them.
  7. `LSG010`: compiler-generated `<Inductive>.ctorIdx -> ctorIdx._impl` is exempt while manual
     `@[implemented_by]` still triggers `LSG010 HIGH`.
  8. `LSG003`: `sSup`/`iSup`/`sInf`/`iInf` over a `CompleteLattice` does not fire `LSG003`, while
     non-`CompleteLattice` `sSup` still triggers `LSG003 HIGH`.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest

from lean_faith.dynamic_probes import run_dynamic_probes_batch
from lean_faith.ir import DeclIR, Severity
from lean_faith.lean_runner import (
    LeanExecResult,
    _run_extract_probe,
    ensure_extract_binary,
)
from lean_faith.pipeline import AuditConfig, audit_file, audit_git_diff


def _git(cwd: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=str(cwd), check=True, capture_output=True)


def _init_git_repo(repo: Path) -> None:
    _git(repo, "init")
    _git(repo, "config", "user.email", "tester@example.com")
    _git(repo, "config", "user.name", "Tester")


# ---------------------------------------------------------------------------
# P0-1: diff BASE must elaborate with Lake project's `lake_root` / `LEAN_PATH`
# ---------------------------------------------------------------------------
@pytest.mark.skipif(
    shutil.which("lake") is None or shutil.which("git") is None,
    reason="Lake or git not available",
)
@pytest.mark.slow
def test_p0_1_diff_base_preserves_lake_project_imports_and_skips_unchanged(tmp_path: Path) -> None:
    repo = tmp_path / "lake_diff_repo"
    repo.mkdir()
    (repo / "lakefile.toml").write_text(
        'name = "demo_proj"\ndefaultTargets = ["DemoLib"]\n\n[[lean_lib]]\nname = "DemoLib"\n',
        encoding="utf-8",
    )
    (repo / "DemoLib").mkdir()
    (repo / "DemoLib" / "Helper.lean").write_text(
        "def MyBound (n : Nat) : Prop := n ≥ 10\n",
        encoding="utf-8",
    )
    (repo / "DemoLib.lean").write_text(
        "import DemoLib.Helper\n\n"
        "theorem unchanged_ok (n : Nat) : n + 0 = n := by omega\n\n"
        "theorem target_claim (n : Nat) (h : MyBound n) : n ≥ 10 := by\n"
        "  exact h\n",
        encoding="utf-8",
    )
    subprocess.run(["lake", "build"], cwd=str(repo), check=True, capture_output=True, timeout=180)
    _init_git_repo(repo)
    (repo / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "base")

    # PR weakens `target_claim` from `n ≥ 10` to `n ≥ 2` while leaving `unchanged_ok` untouched
    (repo / "DemoLib.lean").write_text(
        "import DemoLib.Helper\n\n"
        "theorem unchanged_ok (n : Nat) : n + 0 = n := by omega\n\n"
        "theorem target_claim (n : Nat) (h : MyBound n) : n ≥ 2 := by\n"
        "  unfold MyBound at h; omega\n",
        encoding="utf-8",
    )
    _git(repo, "add", "DemoLib.lean")
    _git(repo, "commit", "-m", "weaken target_claim")

    report = audit_git_diff("HEAD~1", repo, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    assert report.skipped_unchanged_decls >= 1, (
        f"Expected unchanged_ok to be skipped via BASE snapshot, got skipped={report.skipped_unchanged_decls}"
    )
    assert "LSG207" in by_name.get("target_claim", set()), (
        f"Expected LSG207 weakening on target_claim (importing DemoLib.Helper), got: {by_name}"
    )


# ---------------------------------------------------------------------------
# P0-2: Lean 4 `module` system must NOT produce false-positive LSG009
# ---------------------------------------------------------------------------
@pytest.mark.skipif(shutil.which("lake") is None, reason="Lake not available")
@pytest.mark.slow
def test_p0_2_module_system_zero_lsg009_false_positives_and_catches_real_axiom(tmp_path: Path) -> None:
    proj = tmp_path / "mod_proj"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "mod_proj"\ndefaultTargets = ["ModLib"]\n\n[[lean_lib]]\nname = "ModLib"\n',
        encoding="utf-8",
    )
    (proj / "ModLib").mkdir()
    (proj / "ModLib" / "Base.lean").write_text(
        "module\n\n"
        "@[expose] public section\n\n"
        "theorem helper_add_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        "axiom secret_ax : 1 = 2\n"
        "theorem uses_secret : 1 = 2 := secret_ax\n",
        encoding="utf-8",
    )
    (proj / "ModLib.lean").write_text(
        "module\n\n"
        "public import ModLib.Base\n\n"
        "@[expose] public section\n\n"
        "theorem clean_mod_thm (n : Nat) : n + 0 = n := helper_add_zero n\n"
        "theorem tainted_mod_thm : 1 = 2 := uses_secret\n",
        encoding="utf-8",
    )
    build = subprocess.run(["lake", "build"], cwd=str(proj), capture_output=True, text=True, timeout=180)
    if build.returncode != 0:
        pytest.skip(f"Current Lean toolchain does not support `module` syntax: {build.stderr[:200]}")

    report = audit_file(proj / "ModLib.lean", AuditConfig(run_probes=False, run_llm=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: r for r in report.results}
    clean_lsg009 = [f for f in by_name["clean_mod_thm"].findings if f.rule_id == "LSG009"]
    assert not clean_lsg009, f"False-positive LSG009 on clean module theorem: {clean_lsg009}"

    tainted_lsg009 = [f for f in by_name["tainted_mod_thm"].findings if f.rule_id == "LSG009"]
    assert tainted_lsg009, "Expected LSG009 on module theorem transitively depending on custom axiom"
    assert "secret_ax" in (tainted_lsg009[0].evidence or "")
    assert "helper_add_zero" not in (tainted_lsg009[0].evidence or "")


# ---------------------------------------------------------------------------
# P0-3: Cross-toolchain native `extract.exe` propagation & DLL crash fallback
# ---------------------------------------------------------------------------
def test_p0_3_cross_toolchain_writes_lean_toolchain_and_falls_back_on_dll_crash(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    proj_a = tmp_path / "proj_a"
    proj_a.mkdir()
    (proj_a / "lakefile.toml").write_text('name = "a"\n', encoding="utf-8")
    (proj_a / "lean-toolchain").write_text("leanprover/lean4:v4.36.0-rc2\n", encoding="utf-8")

    cache_dir = tmp_path / "cache"
    monkeypatch.setenv("LEAN_FAITH_CACHE_DIR", str(cache_dir))
    monkeypatch.delenv("LEAN_FAITH_NO_NATIVE_PROBE", raising=False)

    seen_toolchains: list[str] = []

    def fake_version_prefix(cwd_str: str = "") -> tuple[str, str]:
        return ("Lean (version 4.36.0-rc2)", "")

    def fake_run(cmd, cwd=None, **kwargs):
        pdir = Path(cwd)
        tc_file = pdir / "lean-toolchain"
        if tc_file.exists():
            seen_toolchains.append(tc_file.read_text(encoding="utf-8").strip())
        exe_name = "extract.exe" if shutil.which("cmd") else "extract"
        exe_out = pdir / ".lake" / "build" / "bin" / exe_name
        exe_out.parent.mkdir(parents=True, exist_ok=True)
        exe_out.write_bytes(b"fake")
        return subprocess.CompletedProcess(cmd, 0, "", "")

    with (
        patch("lean_faith.lean_runner._get_lean_version_and_prefix", side_effect=fake_version_prefix),
        patch("lean_faith.lean_runner.subprocess.run", side_effect=fake_run),
        patch("lean_faith.lean_runner._EXTRACT_BIN_CACHE", {}),
    ):
        exe = ensure_extract_binary(lake_root=proj_a)
        assert exe is not None and exe.exists()
        assert seen_toolchains == ["leanprover/lean4:v4.36.0-rc2"]

    # Verify `_run_extract_probe` falls back to `lean --run` when native exe crashes with 0xC0000139
    fallback_called: list[bool] = []

    def fake_subproc(cmd, cwd, timeout_s, extra_env=None):
        return LeanExecResult(returncode=3221225785, stdout="", stderr="", elapsed_ms=10)

    def fake_lean_cmd(lean_args, cwd, lake_root=None, timeout_s=60.0, extra_lean_path=None):
        fallback_called.append(True)
        return LeanExecResult(returncode=0, stdout='{"schemaVersion":"0.5"}', stderr="", elapsed_ms=20)

    with (
        patch("lean_faith.lean_runner.ensure_extract_binary", return_value=tmp_path / "extract.exe"),
        patch("lean_faith.lean_runner._run_subprocess", side_effect=fake_subproc),
        patch("lean_faith.lean_runner.run_lean_command", side_effect=fake_lean_cmd),
    ):
        res = _run_extract_probe(["--mode", "file"], cwd=proj_a, lake_root=proj_a, timeout_s=30.0)
        assert fallback_called == [True]
        assert res.returncode == 0


# ---------------------------------------------------------------------------
# P0-4: Batched & deadline-bounded Plausible that does not force INCOMPLETE
# ---------------------------------------------------------------------------
def test_p0_4_plausible_batched_budget_and_non_blocking_timeout(tmp_path: Path) -> None:
    f = tmp_path / "ManySorries.lean"
    f.write_text(
        "\n".join(f"theorem s{i} (n : Nat) : n = n := sorry" for i in range(5)) + "\n",
        encoding="utf-8",
    )
    decls = [
        DeclIR(
            declName=f"s{i}",
            kind="theorem",
            usesSorry=True,
            prettyType="∀ (n : Nat), n = n",
            probeType="∀ (n : Nat), n = n",
            probeTypeVerified=True,
            conclusionPretty="n = n",
        )
        for i in range(5)
    ]

    snippet_calls: list[str] = []

    def fake_run_snippet(code, cwd, lake_root=None, timeout_s=15.0, **kwargs):
        snippet_calls.append(code)
        if "import Plausible" in code:
            return LeanExecResult(returncode=124, stdout="", stderr="timed out", elapsed_ms=100, timed_out=True)
        # Normal batched probes: emit `#print axioms` for every `_lf_` probe as sorry-backed
        out_lines = []
        for line in code.splitlines():
            if line.startswith("#print axioms "):
                pname = line.split()[-1]
                if "_rt" in pname:
                    out_lines.append(f"'_LeanFaithBatchProbes.{pname}' does not depend on any axioms")
                else:
                    out_lines.append(f"'_LeanFaithBatchProbes.{pname}' depends on axioms: [sorryAx]")
        return LeanExecResult(returncode=0, stdout="\n".join(out_lines), stderr="", elapsed_ms=10)

    with (
        patch("lean_faith.dynamic_probes.is_plausible_available", return_value=True),
        patch("lean_faith.dynamic_probes.run_lean_snippet", side_effect=fake_run_snippet),
        patch("lean_faith.dynamic_probes.worker_enabled", return_value=False),
        patch("lean_faith.dynamic_probes.compile_temp_olean", return_value=None),
    ):
        res = run_dynamic_probes_batch(f, decls, timeout_s=5.0, total_timeout_s=15.0, enable_plausible=True)

    plausible_calls = [c for c in snippet_calls if "import Plausible" in c]
    assert len(plausible_calls) == 1, f"Expected 1 batched Plausible call for 5 sorries, got {len(plausible_calls)}"
    for i in range(5):
        summary, _ = res[f"s{i}"]
        assert summary.probe_status == "complete", (
            f"Best-effort Plausible timeout must not mark s{i} INCOMPLETE: {summary.incomplete_probes}"
        )
        assert "plausible_timeout" in summary.notes


# ---------------------------------------------------------------------------
# P0-5: Standalone `Prop`-typed `axiom` declarations audited in `audit_file`
# ---------------------------------------------------------------------------
@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_p0_5_standalone_prop_axiom_audited_in_audit_file(tmp_path: Path) -> None:
    f = tmp_path / "MazurLike.lean"
    f.write_text(
        "axiom DomainPred : Nat → Prop\n"
        "axiom Mazur_like (n : Nat) : n ≤ 16\n",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=False, run_llm=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: r for r in report.results}
    assert "Mazur_like" in by_name, f"Standalone Prop axiom was silently skipped! results={list(by_name)}"
    assert "DomainPred" not in by_name, "Non-Prop domain axiom should remain excluded"
    lsg009 = [x for x in by_name["Mazur_like"].findings if x.rule_id == "LSG009"]
    assert lsg009 and lsg009[0].severity == Severity.CRITICAL


# ---------------------------------------------------------------------------
# P1-1: Local-def leakage must NOT pollute referencing theorems
# ---------------------------------------------------------------------------
@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p1_1_local_def_traps_do_not_leak_onto_clean_theorems(tmp_path: Path) -> None:
    f = tmp_path / "NoLeak.lean"
    f.write_text(
        "def helperSub (k n : Nat) : Nat := if n ≤ k then k - n else 0\n"
        "def helperDiv (n : Nat) : Nat := n / (n + 1)\n"
        "def helperToNat (z : Int) : Nat := z.toNat\n\n"
        "theorem clean_sub (k : Nat) : helperSub k k = 0 := by simp [helperSub]\n"
        "theorem clean_div (n : Nat) : helperDiv n ≤ n := by\n"
        "  simp [helperDiv]; exact Nat.div_le_self _ _\n"
        "theorem clean_tonat : helperToNat 0 = 0 := rfl\n"
        "theorem direct_sub (a b : Nat) : a - b + b = a := sorry\n",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=False, run_llm=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    assert "LSG001" not in by_name["clean_sub"], by_name
    assert "LSG002" not in by_name["clean_div"], by_name
    assert "LSG007" not in by_name["clean_tonat"], by_name
    assert "LSG001" in by_name["direct_sub"], by_name


# ---------------------------------------------------------------------------
# P1-2: LSG010 must exempt compiler-generated `<Inductive>.ctorIdx._impl`
# ---------------------------------------------------------------------------
@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p1_2_lsg010_exempts_compiler_ctoridx_impl(tmp_path: Path) -> None:
    f = tmp_path / "IndCtorIdx.lean"
    body_header = (
        "inductive MyInterval\n"
        "  | empty\n"
        "  | closed (a b : Nat)\n\n"
    )
    manual_ctor_impl = (
        "def MyInterval.ctorIdx._impl (x : MyInterval) : Nat := MyInterval.ctorIdx x\n"
        "attribute [implemented_by MyInterval.ctorIdx._impl] MyInterval.ctorIdx\n\n"
    )
    body_tail = (
        "def manualImpl (n : Nat) : Nat := n\n"
        "@[implemented_by manualImpl]\n"
        "def manualSpec (n : Nat) : Nat := n\n\n"
        "theorem ctoridx_clean : MyInterval.ctorIdx .empty = 0 := rfl\n"
        "theorem manual_flagged : manualSpec 0 = 0 := rfl\n"
    )
    f.write_text(body_header + manual_ctor_impl + body_tail, encoding="utf-8")
    report = audit_file(f, AuditConfig(run_probes=False, run_llm=False))
    if report.errors:
        # Lean 4.37+ auto-generates `MyInterval.ctorIdx._impl` and attaches `[implemented_by]`
        # directly, so re-declaring it fails elaboration; test the real compiler-generated one.
        f.write_text(body_header + body_tail, encoding="utf-8")
        report = audit_file(f, AuditConfig(run_probes=False, run_llm=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    assert "LSG010" not in by_name.get("ctoridx_clean", set()), by_name
    assert "LSG010" in by_name.get("manual_flagged", set()), by_name


# ---------------------------------------------------------------------------
# P1-3: LSG003 must NOT flag `sSup`/`iSup`/`sInf`/`iInf` on a `CompleteLattice`
# ---------------------------------------------------------------------------
@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_p1_3_lsg003_exempts_complete_lattice_and_flags_non_complete_lattice(tmp_path: Path) -> None:
    f = tmp_path / "CompleteLat.lean"
    f.write_text(
        "class CompleteLattice (α : Type) where\n"
        "  top : α\n\n"
        "def sSup {α : Type} (s : α → Prop) (d : α) : α := d\n\n"
        "structure MyENNReal where\n"
        "  val : Nat\n\n"
        "instance : CompleteLattice MyENNReal := ⟨⟨0⟩⟩\n\n"
        "theorem cl_sup_ok (s : MyENNReal → Prop) (x : MyENNReal) : sSup s x = x := rfl\n"
        "theorem non_cl_sup_flagged (s : Nat → Prop) (x : Nat) : sSup s x = x := rfl\n",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=False, run_llm=False))
    assert not report.errors, report.errors
    by_name = {r.decl_name: {x.rule_id for x in r.findings} for r in report.results}
    assert "LSG003" not in by_name["cl_sup_ok"], f"CompleteLattice sSup should not trigger LSG003: {by_name}"
    assert "LSG003" in by_name["non_cl_sup_flagged"], f"Non-CompleteLattice sSup must trigger LSG003: {by_name}"
