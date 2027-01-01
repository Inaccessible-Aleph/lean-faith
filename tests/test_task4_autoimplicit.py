"""Task 4 tests: `LSG016` (`warn`) for `autoImplicit`-introduced variables."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from lean_faith.ir import Severity
from lean_faith.pipeline import AuditConfig, audit_file

pytestmark = [pytest.mark.slow, pytest.mark.skipif(
    shutil.which("lean") is None,
    reason="Lean 4 (`lean`) binary not available on PATH",
)]


def test_task4_lsg016_detects_autoimplicit_and_skips_explicit_and_variable(tmp_path: Path) -> None:
    """Task 4 acceptance:
    - `theorem t (n : Nat) : n + m = m + n := sorry` -> flags `m` with LSG016 (warn)
    - explicit `{α : Type}` and `variable (k : Nat)` -> NO false positive
    - inline `-- lean-faith: ignore LSG016` -> suppressed cleanly
    - `lean-faith.toml` `[rules] disable = ["LSG016"]` -> suppressed cleanly
    """
    lean_file = tmp_path / "AutoImplicit.lean"
    lean_file.write_text(
        "variable (k : Nat)\n"
        "theorem explicit_ok {α : Type} (x : α) : x = x := rfl\n"
        "theorem var_ok : k = k := rfl\n"
        "theorem typo_auto (n : Nat) : n + m = m + n := sorry\n"
        "-- lean-faith: ignore LSG016 reason=\"intentional autoImplicit\"\n"
        "theorem suppressed_auto (n : Nat) : n + p = p + n := sorry\n",
        encoding="utf-8",
    )

    report = audit_file(
        lean_file,
        AuditConfig(run_probes=False, run_llm=False, enable_plausible=False),
    )
    assert not report.errors, report.errors
    by_name = {r.decl_name: r for r in report.results}

    # Explicit `{α : Type}` -> NO LSG016
    assert all(f.rule_id != "LSG016" for f in by_name["explicit_ok"].findings)

    # `variable (k : Nat)` -> NO LSG016
    assert all(f.rule_id != "LSG016" for f in by_name["var_ok"].findings)

    # `typo_auto` -> LSG016 (WARN) citing `m`
    f16 = [f for f in by_name["typo_auto"].findings if f.rule_id == "LSG016"]
    assert len(f16) == 1, by_name["typo_auto"].findings
    assert f16[0].severity == Severity.WARN
    assert "m" in (f16[0].evidence or "")

    # Inline ignore -> suppressed cleanly
    assert all(f.rule_id != "LSG016" for f in by_name["suppressed_auto"].findings)
    assert "LSG016" in by_name["suppressed_auto"].suppressed_rules

    # `lean-faith.toml` disable = ["LSG016"] -> suppressed cleanly
    cfg_toml = tmp_path / "lean-faith.toml"
    cfg_toml.write_text('[rules]\ndisable = ["LSG016"]\n', encoding="utf-8")
    report_disabled = audit_file(
        lean_file,
        AuditConfig(config_path=cfg_toml, run_probes=False, run_llm=False, enable_plausible=False),
    )
    by_name_dis = {r.decl_name: r for r in report_disabled.results}
    assert all(f.rule_id != "LSG016" for f in by_name_dis["typo_auto"].findings)
    assert "LSG016" in by_name_dis["typo_auto"].suppressed_rules
