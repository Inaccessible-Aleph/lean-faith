"""Task 2 tests: Path-sensitive per-site `Nat.sub` guard verification & `LSG206` path conditions.

Covers all 8 exact acceptance cases from the Task 2 specification.
"""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from lean_faith.pipeline import AuditConfig, audit_file

pytestmark = [pytest.mark.slow, pytest.mark.skipif(
    shutil.which("lean") is None,
    reason="Lean 4 (`lean`) binary not available on PATH",
)]

_ACCEPTANCE_FILE = """
-- Case 1: properly guarded by premise `b ≤ a` -> NO alert
theorem case1_guarded (a b : Nat) (h : b ≤ a) : a - b + b = a := sorry

-- Case 2: reversed order premise `a ≤ b` does NOT guard `a - b` -> unguarded LSG001
theorem case2_reversed (a b : Nat) (h : a ≤ b) : a - b + b = a := sorry

-- Case 3: unrelated Nat order premise `c < 5` does NOT guard `a - b` -> unguarded LSG001
theorem case3_unrelated (a b c : Nat) (h : c < 5) : a - b + b = a := sorry

-- Case 4: `if b ≤ a then ... else True` guards `a - b` inside then-branch -> NO alert, NO LSG206
theorem case4_ite_then (a b : Nat) : if b ≤ a then a - b + b = a else True := sorry

-- Case 5: `P ∧ Q` adds `P` (`b ≤ a`) when scanning `Q` (`a - b = 0`) -> NO alert
theorem case5_and_lhs (a b : Nat) : b ≤ a ∧ a - b = 0 → a = b := sorry

-- Case 6: `if a < b then True else ...` adds `¬ (a < b)` in else-branch -> NO alert
theorem case6_ite_else (a b : Nat) : if a < b then True else a - b + b = a := sorry

-- Case 7: transitive premises `b ≤ c` and `c ≤ a` prove `b ≤ a` via omega -> NO alert
theorem case7_transitive (a b c : Nat) (h1 : b ≤ c) (h2 : c ≤ a) : a - b + b = a := sorry

-- Case 8: `a - b` is guarded by `b ≤ a`, but `b - a` is NOT -> alert ONLY for `b - a`
theorem case8_mixed_sites (a b : Nat) (h : b ≤ a) : a - b + (b - a) = a - b := sorry
"""


def test_task2_all_8_acceptance_cases(tmp_path: Path) -> None:
    lean_file = tmp_path / "Task2Acceptance.lean"
    lean_file.write_text(_ACCEPTANCE_FILE, encoding="utf-8")

    report = audit_file(
        lean_file,
        AuditConfig(run_probes=True, run_llm=False, enable_plausible=False),
    )
    assert not report.errors, report.errors
    by_name = {r.decl_name: r for r in report.results}

    # Case 1: NO LSG001, NO LSG206
    c1_rules = {f.rule_id for f in by_name["case1_guarded"].findings}
    assert "LSG001" not in c1_rules, by_name["case1_guarded"].findings
    assert "LSG206" not in c1_rules, by_name["case1_guarded"].findings

    # Case 2: unguarded LSG001 (warn), wording must say unconfirmed / not confirmed (not proven buggy)
    c2_sub = [f for f in by_name["case2_reversed"].findings if f.rule_id == "LSG001"]
    assert len(c2_sub) == 1, by_name["case2_reversed"].findings
    assert "a - b" in (c2_sub[0].evidence or "")
    assert "not confirmed" in c2_sub[0].title.lower() or "unconfirmed" in c2_sub[0].title.lower()

    # Case 3: unguarded LSG001
    c3_sub = [f for f in by_name["case3_unrelated"].findings if f.rule_id == "LSG001"]
    assert len(c3_sub) == 1, by_name["case3_unrelated"].findings
    assert "a - b" in (c3_sub[0].evidence or "")

    # Case 4: NO LSG001 and NO LSG206!
    c4_rules = {f.rule_id for f in by_name["case4_ite_then"].findings}
    assert "LSG001" not in c4_rules, by_name["case4_ite_then"].findings
    assert "LSG206" not in c4_rules, by_name["case4_ite_then"].findings

    # Case 5: NO LSG001, NO LSG206
    c5_rules = {f.rule_id for f in by_name["case5_and_lhs"].findings}
    assert "LSG001" not in c5_rules, by_name["case5_and_lhs"].findings
    assert "LSG206" not in c5_rules, by_name["case5_and_lhs"].findings

    # Case 6: NO LSG001, NO LSG206
    c6_rules = {f.rule_id for f in by_name["case6_ite_else"].findings}
    assert "LSG001" not in c6_rules, by_name["case6_ite_else"].findings
    assert "LSG206" not in c6_rules, by_name["case6_ite_else"].findings

    # Case 7: NO LSG001, NO LSG206
    c7_rules = {f.rule_id for f in by_name["case7_transitive"].findings}
    assert "LSG001" not in c7_rules, by_name["case7_transitive"].findings
    assert "LSG206" not in c7_rules, by_name["case7_transitive"].findings

    # Case 8: alert ONLY for `b - a`, NOT for `a - b`!
    c8_sub = [f for f in by_name["case8_mixed_sites"].findings if f.rule_id == "LSG001"]
    assert len(c8_sub) == 1, by_name["case8_mixed_sites"].findings
    ev8 = c8_sub[0].evidence or ""
    assert "b - a" in ev8
    assert "a - b" not in ev8


def test_task2_same_expr_in_guarded_and_unguarded_contexts_not_conflated(tmp_path: Path) -> None:
    """Task 2C: Identical `a - b` in guarded and unguarded positions MUST NOT be deduplicated away."""
    from lean_faith.lean_runner import extract_file_ir

    lean_file = tmp_path / "Task2Dedup.lean"
    lean_file.write_text(
        "theorem mixed_ctx (a b : Nat) : "
        "(if b ≤ a then a - b else 0) + (a - b) = a - b := sorry\n",
        encoding="utf-8",
    )
    ir = extract_file_ir(lean_file)
    assert ir.ok and len(ir.declarations) == 1
    sites = ir.declarations[0].astSignals.natSubSites
    assert len(sites) == 2, f"Expected 2 distinct context sites for `a - b`, got {sites}"
    assert any("b ≤ a" in " ".join(s.pathConds) for s in sites)
    assert any(not s.pathConds for s in sites)

    report = audit_file(
        lean_file,
        AuditConfig(run_probes=True, run_llm=False, enable_plausible=False),
    )
    assert not report.errors
    res = report.results[0]
    sub_findings = [f for f in res.findings if f.rule_id == "LSG001"]
    assert len(sub_findings) == 1, res.findings
    assert "a - b" in (sub_findings[0].evidence or "")
