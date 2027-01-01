"""Recursive definitions must reach both model stages and their cache keys."""

import shutil

import pytest

from lean_faith.audit_result import ModelStage
from lean_faith.ir import DeclIR, LocalDefIR, compute_fingerprint
from lean_faith.lean_runner import extract_file_ir
from lean_faith.llm_auditor import (
    _build_blind_user_prompt,
    _build_judge_user_prompt,
    prepare_request,
)
from lean_faith.pipeline import _decl_signature_and_defs_identical

_SOURCE = """
namespace Sample
def braid : List α → List α → List α
  | [], ys => ys
  | a :: xs, ys => a :: braid ys xs
termination_by xs ys => xs.length + ys.length

def total : List Nat → Nat
  | [] => 0
  | a :: xs => a + total xs

def ordinary (n : Nat) : Nat := n + 1

def climb : Nat → Nat → Nat
  | 0, m => m
  | n+1, m => ordinary (climb n m)
termination_by n m => n + m

theorem braid_test (xs ys : List Nat) : braid xs ys = braid xs ys := rfl
theorem nested_test (xs : List Nat) : ordinary (total xs) = ordinary (total xs) := rfl
theorem climb_test (n m : Nat) : climb n m = climb n m := rfl
end Sample
"""


@pytest.fixture(scope="module")
def decls(tmp_path_factory):
    if not shutil.which("lean"):
        pytest.skip("Lean 4 required")
    path = tmp_path_factory.mktemp("recursive") / "Recursive.lean"
    path.write_text(_SOURCE, encoding="utf-8")
    ir = extract_file_ir(path)
    assert ir.ok, ir
    return {d.declName: d for d in ir.declarations}


@pytest.mark.slow
def test_well_founded_equations_in_both_prompts(decls):
    decl = decls["Sample.braid_test"]
    blind = _build_blind_user_prompt(decl, [], dealias=True)
    judge = _build_judge_user_prompt(decl, "spec", "translation", [])
    for text in (blind, judge):
        assert "_unary" not in text
        assert "[]" in text and "::" in text
    assert "braid" not in blind
    assert blind.count("LocalDef_1") >= 4
    assert judge.count("braid") >= 4
    # The original executable body is separate from explanatory equations.
    assert "_unary" in decl.localDefs[0].prettyBody
    assert len(decl.localDefs[0].equations) == 2
    assert all("_unary" not in d.name for d in decl.localDefs)


def test_structural_and_nonrecursive_context(decls):
    decl = decls["Sample.nested_test"]
    defs = {d.name: d for d in decl.localDefs}
    assert len(defs["Sample.total"].equations) == 2
    assert not defs["Sample.ordinary"].equations
    judge = _build_judge_user_prompt(decl, "spec", "translation", [])
    assert "[]" in judge and "::" in judge
    assert defs["Sample.ordinary"].prettyBody in judge


def test_equations_recover_local_dependencies_behind_worker(decls):
    decl = decls["Sample.climb_test"]
    defs = {d.name: d for d in decl.localDefs}
    assert set(defs) == {"Sample.climb", "Sample.ordinary"}
    assert "ordinary" not in defs["Sample.climb"].prettyBody
    assert any("ordinary" in eq for eq in defs["Sample.climb"].equations)
    blind = _build_blind_user_prompt(decl, [], dealias=True)
    assert "ordinary" not in blind and "climb" not in blind
    assert blind.count(defs["Sample.ordinary"].alias) >= 2
    assert not any(".eq_" in name for name in decls)


def _request(decl, stage):
    return prepare_request(
        stage=stage,
        system_prompt="system",
        user_prompt="fixed to isolate the input digest",
        decl=decl,
        spec_text="spec",
        prior_findings=[],
        provider="test",
        model="test",
    )


@pytest.mark.parametrize("stage", [ModelStage.TRANSLATE, ModelStage.JUDGE])
def test_equation_change_invalidates_cache_and_diff_shortcut(stage):
    def make(equation):
        local = LocalDefIR(
            name="Demo.loop",
            kind="def",
            alias="LocalDef_1",
            prettyType="Nat → Nat",
            prettyBody="fun n => Demo.loop._unary n",
            shadowsStandard=False,
            equations=[equation],
        )
        return DeclIR(
            declName="Demo.t", kind="theorem", prettyType="Demo.loop 0 = 0", localDefs=[local]
        )

    left, right = make("Demo.loop 0 = 0"), make("Demo.loop 0 = 1")
    assert compute_fingerprint(left) != compute_fingerprint(right)
    assert _request(left, stage).input_digest != _request(right, stage).input_digest
    assert _request(left, stage).request_digest != _request(right, stage).request_digest
    assert not _decl_signature_and_defs_identical(left, right)


def test_old_definition_payload_falls_back_to_body():
    local = LocalDefIR(
        name="plain",
        kind="def",
        alias="LocalDef_1",
        prettyType="Nat",
        prettyBody="37",
        shadowsStandard=False,
    )
    decl = DeclIR(declName="t", kind="theorem", prettyType="plain = 37", localDefs=[local])
    assert "def LocalDef_1 : Nat := 37" in _build_blind_user_prompt(decl, [], dealias=True)
    assert "`plain` (def): `Nat` := `37`" in _build_judge_user_prompt(
        decl, "spec", "translation", []
    )
