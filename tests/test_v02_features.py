"""Tests for v0.2 upgrades: lean-faith.toml, inline suppressions, batched probes, Plausible, and decl-level git diff."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

from lean_faith.config import load_project_config, parse_inline_suppressions
from lean_faith.dynamic_probes import parse_plausible_counterexample, parse_print_axioms_hits
from lean_faith.ir import Finding, SCIDimension, Severity
from lean_faith.lean_runner import is_plausible_available
from lean_faith.pipeline import (
    AuditConfig,
    apply_config_and_suppressions,
    audit_file,
    audit_git_diff,
)


def test_load_project_config_toml(tmp_path: Path) -> None:
    (tmp_path / "lean-faith.toml").write_text(
        """
[rules]
disable = ["LSG001"]
extra_stdlib_prefixes = ["MyCore"]

[rules.severity]
LSG002 = "info"

[paths]
exclude = ["Scratch/**", "Archive/*.lean"]

[probes]
enable_plausible = false
timeout_seconds = 25
""",
        encoding="utf-8",
    )
    sub = tmp_path / "Src" / "Foo.lean"
    sub.parent.mkdir()
    sub.write_text("", encoding="utf-8")

    cfg = load_project_config(sub)
    assert "LSG001" in cfg.disabled_rules
    assert cfg.severity_overrides["LSG002"] == Severity.INFO
    assert cfg.extra_stdlib_prefixes == ["MyCore"]
    assert cfg.enable_plausible is False
    assert cfg.probe_timeout_s == 25.0
    assert cfg.is_path_excluded(tmp_path / "Scratch" / "Test.lean", base_dir=tmp_path)
    assert not cfg.is_path_excluded(sub, base_dir=tmp_path)


def test_inline_suppression_parsing_and_application() -> None:
    src = """
-- lean-faith: ignore-file LSG007 reason="clamping intentional in file"

-- lean-faith: ignore LSG001, LSG002 reason="nat sub is intentional"
/-- Docstring between ignore directive and theorem. -/
theorem t1 (a b : Nat) : a - b ≤ a := by omega

theorem t2 (n : Nat) : n = n := rfl -- lean-faith: ignore-all reason="demo"

theorem t3 (n : Nat) : n = n := rfl
"""
    sup = parse_inline_suppressions(src)
    assert sup.is_suppressed("Pkg.t1", "LSG001")
    assert sup.is_suppressed("t1", "LSG002")
    assert sup.is_suppressed("t1", "LSG007")
    assert not sup.is_suppressed("t1", "LSG201")
    assert sup.is_suppressed("t2", "LSG203")
    assert sup.is_suppressed("t3", "LSG007")
    assert not sup.is_suppressed("t3", "LSG001")

    cfg = load_project_config(Path("."))
    findings = [
        Finding(
            rule_id="LSG001",
            layer="L1-static",
            severity=Severity.WARN,
            sci_dimension=SCIDimension.IMPLEMENTATION,
            sci_category="I-NatSubTruncation",
            title="t",
            detail="d",
        ),
        Finding(
            rule_id="LSG201",
            layer="L2-probe",
            severity=Severity.CRITICAL,
            sci_dimension=SCIDimension.CONSTRAINT,
            sci_category="C-VacuousPremises",
            title="v",
            detail="d",
        ),
    ]
    kept, suppressed = apply_config_and_suppressions("t1", findings, cfg, sup)
    assert [f.rule_id for f in kept] == ["LSG201"]
    assert suppressed == ["LSG001"]


def test_parse_print_axioms_hits() -> None:
    sample = """
'_LeanFaithBatchProbes._lf_vac_0_foo' does not depend on any axioms
'_LeanFaithBatchProbes._lf_neg_0_bar' depends on axioms: [propext, Classical.choice]
'_LeanFaithBatchProbes._lf_triv_0_baz' depends on axioms: [propext, sorryAx]
"""
    hits = parse_print_axioms_hits(sample)
    assert hits["_LeanFaithBatchProbes._lf_vac_0_foo"] is True
    assert hits["_LeanFaithBatchProbes._lf_neg_0_bar"] is True
    assert hits["_LeanFaithBatchProbes._lf_triv_0_baz"] is False


def test_parse_plausible_counterexample_and_detection(tmp_path: Path) -> None:
    out = """
Found a counter-example!
xs := #[0]
ys := #[1]
issue: #[0] = #[1] does not hold
(0 shrinks)
"""
    ce = parse_plausible_counterexample(out)
    assert ce is not None
    assert "Found a counter-example!" in ce
    assert "xs := #[0]" in ce
    assert "ys := #[1]" in ce

    assert parse_plausible_counterexample("Unable to find a counter-example") is None

    # Manifest detection
    assert is_plausible_available(str(tmp_path)) is False
    (tmp_path / "lake-manifest.json").write_text('{"packages": [{"name": "plausible"}]}', encoding="utf-8")
    is_plausible_available.cache_clear()
    assert is_plausible_available(str(tmp_path)) is True


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_multi_decl_batched_probes_and_inline_ignore(tmp_path: Path) -> None:
    lean_file = tmp_path / "Multi.lean"
    lean_file.write_text(
        """
-- lean-faith: ignore LSG001 reason="intentional Nat subtraction"
theorem ignored_natsub (a b : Nat) : a - b ≤ a := by
  omega

theorem vacuous_case (n : Nat) (h1 : n > 10) (h2 : n < 2) : n = 99 := by
  omega

theorem false_stub (a b : Nat) : (a - b) + b = a := by
  sorry

theorem clean_case (a b : Nat) (ha : a > 0) (hb : b > 0) : a + b > 1 := by
  omega
""",
        encoding="utf-8",
    )
    report = audit_file(lean_file, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors
    by_name = {r.decl_name: r for r in report.results}

    assert "LSG001" in by_name["ignored_natsub"].suppressed_rules
    assert all(f.rule_id != "LSG001" for f in by_name["ignored_natsub"].findings)

    assert by_name["vacuous_case"].dynamic_probes.batched is True
    assert any(f.rule_id == "LSG201" for f in by_name["vacuous_case"].findings)

    assert any(f.rule_id == "LSG202" for f in by_name["false_stub"].findings)

    assert not [f for f in by_name["clean_case"].findings if f.severity.rank() >= Severity.WARN.rank()]


@pytest.mark.skipif(
    shutil.which("lean") is None or shutil.which("git") is None,
    reason="Lean 4 or git not available",
)
@pytest.mark.slow
def test_declaration_level_git_diff_skips_proof_only_edits(tmp_path: Path) -> None:
    def _git(*args: str) -> None:
        subprocess.run(["git", *args], cwd=str(tmp_path), check=True, capture_output=True)

    _git("init")
    _git("config", "user.email", "test@example.com")
    _git("config", "user.name", "Tester")

    f = tmp_path / "Demo.lean"
    f.write_text(
        """
theorem unchanged_sig (a b : Nat) (ha : a > 0) (hb : b > 0) : a + b > 1 := by
  omega
""",
        encoding="utf-8",
    )
    _git("add", "Demo.lean")
    _git("commit", "-m", "base")

    # Modify ONLY the proof body of `unchanged_sig`, and add a new vacuous theorem `new_bad`
    f.write_text(
        """
theorem unchanged_sig (a b : Nat) (ha : a > 0) (hb : b > 0) : a + b > 1 := by
  have : a ≥ 1 := ha
  have : b ≥ 1 := hb
  omega

theorem new_bad (n : Nat) (h1 : n > 10) (h2 : n < 3) : n = 7 := by
  omega
""",
        encoding="utf-8",
    )
    _git("add", "Demo.lean")
    _git("commit", "-m", "proof edit + new theorem")

    report = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors
    assert report.skipped_unchanged_decls == 1
    assert [r.decl_name for r in report.results] == ["new_bad"]
    assert any(f.rule_id == "LSG201" for f in report.results[0].findings)
