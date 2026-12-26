"""Task 3 tests: Expanded boundary value falsification probes (`LSG202`)."""

from __future__ import annotations

import json
import shutil
from pathlib import Path

import pytest

from lean_faith.dynamic_probes import (
    _boundary_values_for_type,
    _extract_numeric_literals,
    _select_boundary_combos,
)
from lean_faith.ir import Severity
from lean_faith.pipeline import AuditConfig, audit_file


def test_extract_numeric_literals_and_priority_cap() -> None:
    """Task 3A & 3B: Extracts literals c -> {c-1, c, c+1}, filters <0 for Nat, keeps 0/1, caps at 27."""
    lits = _extract_numeric_literals("∀ (x : Int) (h1 : x > 5), x < 100")
    assert 5 in lits and 100 in lits
    assert 1 not in lits  # `h1` must NOT be mistaken for literal `1`!

    nat_vals = _boundary_values_for_type("Nat", literals=[0, 1000])
    assert nat_vals is not None
    assert nat_vals[:2] == ["0", "1"]
    assert all(not v.startswith("-") and not v.startswith("(-") for v in nat_vals)
    assert "999" in nat_vals and "1000" in nat_vals and "1001" in nat_vals

    int_vals = _boundary_values_for_type("Int", literals=[5, 100])
    assert int_vals is not None
    assert int_vals[:3] == ["0", "1", "(-1)"]
    for expected in ("4", "5", "6", "99", "100", "101"):
        assert expected in int_vals

    # Multi-variable Cartesian product is deterministically capped at 27 and includes (0,0), (0,1), (1,0), (1,1)
    combos = _select_boundary_combos([nat_vals, nat_vals], max_combos=27)
    assert len(combos) <= 27
    for pair in (("0", "0"), ("0", "1"), ("1", "0"), ("1", "1")):
        assert pair in combos


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_task3_falsifies_int_gt5_lt100_and_nat_lt1000(tmp_path: Path) -> None:
    """Task 3 acceptance: both false bounded theorems MUST report kernel-proved LSG202."""
    lean_file = tmp_path / "Task3Bounds.lean"
    lean_file.write_text(
        "theorem int_bound_false (x : Int) (h : x > 5) : x < 100 := sorry\n"
        "theorem nat_bound_false (n : Nat) : n < 1000 := sorry\n"
        "theorem int_bound_true (x : Int) (h1 : x > 5) (h2 : x < 50) : x < 100 := sorry\n",
        encoding="utf-8",
    )
    report = audit_file(
        lean_file,
        AuditConfig(run_probes=True, run_llm=False, enable_plausible=False),
    )
    assert not report.errors, report.errors
    by_name = {r.decl_name: r for r in report.results}

    f_int = [f for f in by_name["int_bound_false"].findings if f.rule_id == "LSG202"]
    assert len(f_int) == 1 and f_int[0].machine_verified is True

    f_nat = [f for f in by_name["nat_bound_false"].findings if f.rule_id == "LSG202"]
    assert len(f_nat) == 1 and f_nat[0].machine_verified is True

    # True statement MUST NOT trigger LSG202!
    assert all(f.rule_id != "LSG202" for f in by_name["int_bound_true"].findings)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_task3_seed_aligned_cases_zero_new_alerts() -> None:
    """Task 3 acceptance: benchmarks/seed_cases aligned cases MUST add 0 alerts."""
    seed_dir = Path(__file__).resolve().parent.parent / "benchmarks" / "seed_cases"
    manifest = json.loads((seed_dir / "manifest.json").read_text(encoding="utf-8"))
    aligned_cases = [c for c in manifest if c["label"] == "aligned"]
    assert len(aligned_cases) == 10
    for case in aligned_cases:
        rep = audit_file(
            seed_dir / case["file"],
            AuditConfig(
                decl_name=case["decl"],
                run_probes=True,
                run_llm=False,
                enable_plausible=False,
            ),
        )
        assert not rep.errors
        res = rep.results[0]
        bad = [f for f in res.findings if f.severity.rank() >= Severity.WARN.rank()]
        assert not bad, f"Aligned seed {case['id']} regressed: {bad}"
