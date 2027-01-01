"""P0 regression tests: Type loss (`Int`/`UInt8`/`Fin`/`List`/`Option`) & 2-layer round-trip safety net.

Verifies:
  1. True premises `(h : (2 : Int) - 3 < 0)`, `(h : (2 : UInt8) - 3 > 0)`, `(h : (2 : Fin 5) - 3 > 0)`
     are NEVER falsely flagged vacuous (`LSG201`).
  2. False statements `(2 : Int) - 3 = 0`, `(2 : UInt8) - 3 = 0`, `(2 : Fin 5) - 3 = 0`, and
     `(x : UInt8) : x + 1 > x` ARE caught with kernel-verified `LSG202`.
  3. `audit_git_diff` changing `(2 : Int) - 3 ≠ 0` (TRUE) -> `(2 : Nat) - 3 ≠ 0` (FALSE)
     proves `HEAD → BASE` (ex falso) and `¬(HEAD ↔ BASE)`, so it reports certified `STRONGER`
     (`LSG207` + `LSG202`), NEVER `EQUIVALENT`.
  4. Non-numeric type-loss cases (`([] : List Int) = []`, `(none : Option UInt8) = none`) are
     automatically rescued via `Extract.lean` `roundTripIsDefEq` + `pp.explicit` fallback.
  5. Layer B kernel `rfl` safety net (`_lf_rt` / `_lf_rtp`): fault-injecting a drifted `probeType`
     or peeled binder type blocks any bogus `LSG201`/`LSG202` verdict and marks `INCOMPLETE`
     (`roundtrip_type_mismatch`).
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

from lean_faith.dynamic_probes import run_dynamic_probes_batch
from lean_faith.lean_runner import extract_file_ir
from lean_faith.pipeline import AuditConfig, audit_file, audit_git_diff

pytestmark = [pytest.mark.slow, pytest.mark.skipif(
    shutil.which("lean") is None,
    reason="Lean 4 (`lean`) binary not available on PATH",
)]

_P0_TYPES_LEAN = r"""
-- 1. True premises that previously triggered FALSE CRITICAL LSG201 when defaulted to Nat
theorem p0_int_true_prem (h : (2 : Int) - 3 < 0) (k : Int) : k + 0 = k := sorry
theorem p0_uint8_true_prem (h : (2 : UInt8) - 3 > 0) (k : UInt8) : k = k := sorry
theorem p0_fin_true_prem (h : (2 : Fin 5) - 3 > 0) (k : Fin 5) : k = k := sorry
theorem p0_int_true_prem_non_triv (h : (2 : Int) - 3 < 0) (n : Nat) : n < n + 2 := sorry

-- Actually contradictory Int/UInt8/Fin premises MUST still catch LSG201!
theorem p0_int_contradictory_prem (h : (2 : Int) - 3 > 0) (n : Nat) : n = 42 := sorry
theorem p0_uint8_contradictory_prem (h : (2 : UInt8) - 3 = 0) (n : Nat) : n = 42 := sorry
theorem p0_fin_contradictory_prem (h : (2 : Fin 5) - 3 = 0) (n : Nat) : n = 42 := sorry

-- 2. False ground & quantified statements that previously got MISSED
theorem p0_int_false : (2 : Int) - 3 = 0 := sorry
theorem p0_uint8_false : (2 : UInt8) - 3 = 0 := sorry
theorem p0_fin_false : (2 : Fin 5) - 3 = 0 := sorry
theorem p0_uint8_wrap_false (x : UInt8) : x + 1 > x := sorry

-- 3. Non-numeric type-loss rescued automatically by Extract.lean `roundTripIsDefEq` + `pp.explicit`
theorem p0_list_nil_int (h : ([] : List Int) = []) (n : Nat) : n = n := sorry
theorem p0_opt_none_uint8 : (none : Option UInt8) = none := rfl
"""


def test_p0_numeric_and_non_numeric_type_preservation(tmp_path: Path) -> None:
    f = tmp_path / "P0Types.lean"
    f.write_text(_P0_TYPES_LEAN, encoding="utf-8")

    rep = audit_file(f, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep.errors, rep.errors
    assert rep.incomplete_count == 0, [
        (r.decl_name, r.incomplete_probes, r.dynamic_probes.incomplete_reasons)
        for r in rep.results
        if r.probe_status != "complete"
    ]
    by_name = {r.decl_name: r for r in rep.results}

    # True premises MUST NEVER be flagged as vacuous (LSG201)!
    for ok_prem in (
        "p0_int_true_prem",
        "p0_uint8_true_prem",
        "p0_fin_true_prem",
        "p0_int_true_prem_non_triv",
        "p0_list_nil_int",
        "p0_opt_none_uint8",
    ):
        rules = {x.rule_id for x in by_name[ok_prem].findings}
        assert "LSG201" not in rules, f"False LSG201 on {ok_prem}: {by_name[ok_prem].findings}"
        assert "LSG202" not in rules, f"False LSG202 on {ok_prem}: {by_name[ok_prem].findings}"

    # Actually contradictory ground Int/UInt8/Fin premises MUST catch LSG201!
    for vac_name in (
        "p0_int_contradictory_prem",
        "p0_uint8_contradictory_prem",
        "p0_fin_contradictory_prem",
    ):
        f201 = [x for x in by_name[vac_name].findings if x.rule_id == "LSG201"]
        assert len(f201) == 1 and f201[0].machine_verified is True, (
            f"{vac_name} missed LSG201: {by_name[vac_name].findings}"
        )

    # False Int/UInt8/Fin statements MUST catch kernel-verified LSG202!
    for false_name in ("p0_int_false", "p0_uint8_false", "p0_fin_false", "p0_uint8_wrap_false"):
        f202 = [x for x in by_name[false_name].findings if x.rule_id == "LSG202"]
        assert len(f202) == 1 and f202[0].machine_verified is True, (
            f"{false_name} missed LSG202: {by_name[false_name].findings}"
        )


def test_p0_diff_int_to_nat_is_separated_never_equivalent(tmp_path: Path) -> None:
    """Changing `(2 : Int) - 3 ≠ 0` (TRUE) to `(2 : Nat) - 3 ≠ 0` (FALSE) proves `HEAD → BASE` and `¬(HEAD ↔ BASE)` (`STRONGER`, never `EQUIVALENT`)."""
    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init"], cwd=str(repo), check=True, capture_output=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=str(repo), check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=str(repo), check=True)

    lean_file = repo / "DiffTypes.lean"
    lean_file.write_text("theorem t : (2 : Int) - 3 ≠ 0 := by omega\n", encoding="utf-8")
    subprocess.run(["git", "add", "DiffTypes.lean"], cwd=str(repo), check=True)
    subprocess.run(["git", "commit", "-m", "base"], cwd=str(repo), check=True, capture_output=True)

    # Mutate Int -> Nat (true statement becomes false!)
    lean_file.write_text("theorem t : (2 : Nat) - 3 ≠ 0 := sorry\n", encoding="utf-8")
    subprocess.run(["git", "add", "DiffTypes.lean"], cwd=str(repo), check=True)
    subprocess.run(["git", "commit", "-m", "head"], cwd=str(repo), check=True, capture_output=True)

    rep = audit_git_diff("HEAD~1", repo, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep.errors, rep.errors
    assert len(rep.results) == 1
    res = rep.results[0]
    eq = res.diff_equivalence
    assert eq is not None
    # BASE `(2 : Int) - 3 ≠ 0` is TRUE and HEAD `(2 : Nat) - 3 ≠ 0` is FALSE:
    # Lean kernel proves HEAD → BASE and independently proves ¬(HEAD ↔ BASE),
    # yielding certified STRONGER (never EQUIVALENT).
    assert eq.relation == "STRONGER", f"Expected STRONGER, got {eq}"
    assert eq.relation != "EQUIVALENT"
    assert eq.forward_proved is True and eq.forward_qualified is True
    assert eq.backward_proved is False and eq.backward_qualified is False
    assert eq.separated_proved is True and eq.separation_qualified is True
    assert eq.sa_pass is False
    assert eq.evidence_conflict is False
    assert eq.structural_risk is False
    for key in ("HEAD_TO_BASE", "SEPARATION"):
        assert key in eq.direction_proof_receipts, eq.direction_proof_receipts
        rec = eq.direction_proof_receipts[key]
        assert rec["defeq"] is True
        assert rec["closed"] is True
        assert rec["acyclic"] is True
        assert rec["axioms_complete"] is True
        assert rec["replay_ok"] is True
        assert set(rec["axioms"]).issubset({"propext", "Classical.choice", "Quot.sound"})
    f207 = [f for f in res.findings if f.rule_id == "LSG207"]
    f202 = [f for f in res.findings if f.rule_id == "LSG202"]
    assert f207 and all(f.machine_verified is True for f in f207), res.findings
    assert f202 and all(f.machine_verified is True for f in f202), res.findings


def test_p0_kernel_roundtrip_safety_net_blocks_drifted_probes(tmp_path: Path) -> None:
    """Layer B total safety net: if probeType or peeled binders EVER drift from @declName,
    kernel `rfl` rejects the mismatch, blocks bogus LSG201/LSG202, and marks INCOMPLETE."""
    f = tmp_path / "FaultInject.lean"
    f.write_text(
        "theorem ok_int (h : (2 : Int) - 3 < 0) (n : Nat) : n < n + 2 := sorry\n",
        encoding="utf-8",
    )
    ir = extract_file_ir(f)
    assert ir.ok and len(ir.declarations) == 1
    decl = ir.declarations[0]
    assert decl.probeTypeVerified is True

    # Simulate a future pretty-printer bug that drops `: Int` (causing Nat default `2 - 3 < 0` -> False!)
    corrupted = decl.model_copy(
        update={
            "probeType": "∀ (h : 2 - 3 < 0) (n : Nat), n < n + 2",
            "binders": [
                decl.binders[0].model_copy(update={"prettyType": "2 - 3 < 0"}),
                *decl.binders[1:],
            ],
        }
    )

    out = run_dynamic_probes_batch(f, [corrupted], enable_plausible=False)
    summary, findings = out["ok_int"]
    # MUST NOT emit bogus CRITICAL LSG201!
    assert all(x.rule_id != "LSG201" for x in findings), f"Safety net failed to block bogus LSG201: {findings}"
    # MUST mark INCOMPLETE with `roundtrip_type_mismatch` (NEVER silently PASS!)
    assert summary.probe_status == "incomplete", summary
    assert "roundtrip_type_mismatch" in summary.incomplete_reasons, summary.incomplete_reasons
