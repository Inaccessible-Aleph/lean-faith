"""Kernel probes must preserve dependencies hidden by Lean's pretty printer."""

import shutil

import pytest

from lean_faith.dynamic_probes import run_dynamic_probes_batch
from lean_faith.lean_runner import extract_file_ir

pytestmark = [pytest.mark.slow, pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 required")]

_SOURCE = r"""
theorem indexed (xs : List Nat) (i : Nat) (h : i < xs.length) :
    xs[i] = xs[i] := rfl

theorem indexedExtra (xs : Array Nat) (i : Nat) (h : i < xs.size) (extra : True) :
    xs[i] = xs[i] := rfl

theorem independent (x : Nat) (h : x > 0) : x = x := rfl

theorem multiPremise (x : Nat) (h : x > 0) (k : x < 10) : x = x := rfl

theorem explicitHead (xs : List Nat) (h : xs ≠ []) (extra : True) :
    xs.head h = xs.head h := rfl

macro "makeHead" n:ident : command =>
  `(theorem $n (xs : List Nat) (h : xs ≠ []) (k : xs.head h = xs.head h) :
      xs.head h = xs.head h := k)
makeHead scopedHead

theorem finProof {α : Type} [BEq α] (x : α) (xs : List α) :
    (⟨0, by omega⟩ : Fin (xs.count x + 1)).val = 0 := rfl
"""


@pytest.fixture(scope="module")
def probes(tmp_path_factory: pytest.TempPathFactory):
    path = tmp_path_factory.mktemp("dependent") / "Dependent.lean"
    path.write_text(_SOURCE, encoding="utf-8")
    ir = extract_file_ir(path, allow_meta_exec=True)
    assert ir.ok, ir
    decls = {d.declName: d for d in ir.declarations}
    results = run_dynamic_probes_batch(
        path, list(decls.values()), enable_plausible=False, allow_meta_exec=True, timeout_s=45
    )
    return path, decls, results


@pytest.mark.parametrize("name", ["indexed", "indexedExtra"])
def test_implicit_index_proof_cannot_be_removed(probes, name):
    _, _, results = probes
    summary, findings = results[name]
    assert summary.probe_status == "complete", summary
    assert summary.triviality_checked
    assert all(f.rule_id != "LSG203" for f in findings)
    if name == "indexedExtra":
        assert summary.ablation_checked
        assert summary.redundant_hypotheses == ["extra : True"]
        assert any(f.rule_id == "LSG205" and f.machine_verified for f in findings)


@pytest.mark.parametrize("name", ["independent", "multiPremise"])
def test_independent_premises_can_still_be_removed(probes, name):
    _, _, results = probes
    summary, findings = results[name]
    assert summary.probe_status == "complete"
    assert any(f.rule_id == "LSG203" and f.machine_verified for f in findings)


def test_no_partial_removal_counts_as_triviality(probes):
    _, _, results = probes
    summary, findings = results["explicitHead"]
    assert summary.probe_status == "complete"
    assert summary.triviality_checked
    assert all(f.rule_id != "LSG203" for f in findings)


@pytest.mark.parametrize("name", ["scopedHead", "finProof"])
def test_dependent_proof_terms_round_trip(probes, name):
    _, decls, results = probes
    decl = decls[name]
    assert decl.probeTypeVerified
    assert all("✝" not in b.prettyType for b in decl.binders)
    assert "✝" not in decl.conclusionPretty
    assert "⋯" not in decl.conclusionPretty
    summary, _ = results[name]
    assert summary.probe_status == "complete", summary
    if name == "scopedHead":
        assert summary.triviality_checked and not summary.conclusion_trivial_without_hyps


def test_private_let_proof_in_full_type(tmp_path):
    path = tmp_path / "LocalProof.lean"
    path.write_text(
        """module
public section
theorem withBound (n : Nat) (h : 1 < n) :
    (have hpos : 0 < n := by omega
     (⟨0, hpos⟩ : Fin n).val) = 0 := rfl
""",
        encoding="utf-8",
    )
    ir = extract_file_ir(path)
    assert ir.ok, ir
    decl = next(d for d in ir.declarations if d.declName == "withBound")
    assert decl.probeTypeVerified, decl.probeType
    summary, _ = run_dynamic_probes_batch(path, [decl], enable_plausible=False)["withBound"]
    assert summary.probe_status == "complete", summary


def test_changed_peeled_target_is_still_rejected(probes):
    path, decls, _ = probes
    drift = decls["indexed"].model_copy(update={"conclusionPretty": "True"})
    summary, findings = run_dynamic_probes_batch(
        path, [drift], enable_plausible=False, allow_meta_exec=True, timeout_s=45
    )["indexed"]
    assert summary.probe_status == "incomplete"
    assert "roundtrip_type_mismatch" in summary.incomplete_reasons
    assert not findings


def test_scoped_delaborator_roundtrip(tmp_path):
    path = tmp_path / "Scoped.lean"
    path.write_text(
        r"""
import Lean
open Lean PrettyPrinter Delaborator SubExpr

namespace Symbols
def Holds (p : Prop) : Prop := p
scoped notation "⇓" p:90 => Holds p

@[app_delab Symbols.Holds]
def delabHolds : Delab := do
  guard ((← getExpr).getAppNumArgs == 1)
  let p ← withAppArg delab
  `(⇓ $p)
end Symbols

namespace Client
open scoped Symbols
theorem scopedUse (p : Prop) (h : ⇓p) : ⇓p := h
end Client
""",
        encoding="utf-8",
    )
    ir = extract_file_ir(path, allow_meta_exec=True)
    assert ir.ok, ir.error
    decl = next(d for d in ir.declarations if d.declName == "Client.scopedUse")
    assert decl.probeTypeVerified, decl.probeType
    drifted = decl.model_copy(update={"conclusionPretty": "False"})
    for target, drift in [(decl, False), (drifted, True)]:
        summary, findings = run_dynamic_probes_batch(
            path, [target], enable_plausible=False, allow_meta_exec=True, timeout_s=45
        )[decl.declName]
        if drift:
            assert summary.probe_status == "incomplete"
            assert "roundtrip_type_mismatch" in summary.incomplete_reasons
            assert not findings
        else:
            assert summary.probe_status == "complete", summary
