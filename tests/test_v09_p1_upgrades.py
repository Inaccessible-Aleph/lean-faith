"""Tests for v0.9.0 P1 upgrades:
  1. LSG010 TCB expansion & @[csimp] / @[implemented_by] axiom-smuggling audit
  2. Declarative Guard-Aware Junk-Value Registry (built-in + custom lean-faith.toml)
  3. Kernel-certified witness refutation lifting (LSG301) & --suggest-fix L0-2 re-audit
  4. External `lake comparator` / `nanoda` parser
"""

from __future__ import annotations

import re
import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import pytest

from lean_faith.config import load_project_config
from lean_faith.ecosystem import parse_comparator_output
from lean_faith.ir import AstSignals, BinderInfoIR, DeclIR, DivergingWitness, Severity
from lean_faith.junk_registry import evaluate_junk_registry
from lean_faith.llm_auditor import run_llm_audit
from lean_faith.pipeline import AuditConfig, audit_file
from lean_faith.static_rules import evaluate_static_rules
from lean_faith.witness_lifter import lift_witness_to_lean_refutation, recheck_suggested_fix


def test_junk_registry_guard_awareness_for_mathlib_traps() -> None:
    # 1. `deriv` without DifferentiableAt -> LSG011; with DifferentiableAt -> clean
    bad_deriv = DeclIR(
        declName="Demo.bad_deriv",
        kind="theorem",
        prettyType="∀ (f : ℝ → ℝ) (x : ℝ), deriv f x = 0",
        astSignals=AstSignals(usedConstants=["deriv"]),
    )
    f_bad = evaluate_junk_registry(bad_deriv)
    assert any(f.rule_id == "LSG011" and f.severity == Severity.WARN for f in f_bad)

    good_deriv = DeclIR(
        declName="Demo.good_deriv",
        kind="theorem",
        prettyType="∀ (f : ℝ → ℝ) (x : ℝ), DifferentiableAt ℝ f x → deriv f x = 0",
        binders=[
            BinderInfoIR(
                name="h",
                prettyType="DifferentiableAt ℝ f x",
                isProp=True,
                isInstance=False,
                binderKind="default",
            )
        ],
        astSignals=AstSignals(usedConstants=["deriv"], premiseConstants=["DifferentiableAt"]),
    )
    assert all(f.rule_id != "LSG011" for f in evaluate_junk_registry(good_deriv))

    # 2. `tprod` without Multipliable -> LSG012 HIGH; with Multipliable -> clean
    bad_tprod = DeclIR(
        declName="Demo.bad_tprod",
        kind="theorem",
        prettyType="∀ (f : ℕ → ℝ), tprod f = 1",
        astSignals=AstSignals(usedConstants=["tprod"]),
    )
    assert any(f.rule_id == "LSG012" and f.severity == Severity.HIGH for f in evaluate_junk_registry(bad_tprod))

    good_tprod = bad_tprod.model_copy(
        update={
            "astSignals": AstSignals(usedConstants=["tprod"], premiseConstants=["Multipliable"]),
        }
    )
    assert all(f.rule_id != "LSG012" for f in evaluate_junk_registry(good_tprod))

    # 3. `MeasureTheory.integral` without Integrable -> LSG013; with Integrable -> clean
    bad_int = DeclIR(
        declName="Demo.bad_int",
        kind="theorem",
        prettyType="∀ (f : ℝ → ℝ), MeasureTheory.integral volume f = 0",
        astSignals=AstSignals(usedConstants=["MeasureTheory.integral"]),
    )
    assert any(f.rule_id == "LSG013" for f in evaluate_junk_registry(bad_int))

    good_int = bad_int.model_copy(
        update={
            "astSignals": AstSignals(
                usedConstants=["MeasureTheory.integral"],
                premiseConstants=["MeasureTheory.Integrable"],
            )
        }
    )
    assert all(f.rule_id != "LSG013" for f in evaluate_junk_registry(good_int))

    # 4. `List.head!` without nonempty guard -> LSG014
    bad_head = DeclIR(
        declName="Demo.bad_head",
        kind="theorem",
        prettyType="∀ (xs : List Nat), xs.head! = 0",
        astSignals=AstSignals(usedConstants=["List.head!"]),
    )
    assert any(f.rule_id == "LSG014" for f in evaluate_junk_registry(bad_head))


def test_custom_junk_values_loaded_from_lean_faith_toml(tmp_path: Path) -> None:
    (tmp_path / "lean-faith.toml").write_text(
        """
[[junk_values]]
id = "custom_bad_op"
rule_id = "LSG099"
severity = "high"
sci_dimension = "I"
sci_category = "I-CustomJunk"
constants = ["MyLib.unsafeOp"]
guard_constants = ["MyLib.Valid"]
title = "Custom unsafeOp missing Valid guard"
""",
        encoding="utf-8",
    )
    cfg = load_project_config(tmp_path)
    assert len(cfg.custom_junk_rules) == 1
    assert cfg.custom_junk_rules[0].rule_id == "LSG099"

    decl = DeclIR(
        declName="Demo.t",
        kind="theorem",
        prettyType="MyLib.unsafeOp 0 = 0",
        astSignals=AstSignals(usedConstants=["MyLib.unsafeOp"]),
    )
    findings = evaluate_static_rules(decl, custom_junk_rules=cfg.custom_junk_rules)
    assert any(f.rule_id == "LSG099" and f.severity == Severity.HIGH for f in findings)


def test_comparator_output_parser() -> None:
    assert parse_comparator_output("All checks passed.", "", 0) == []
    bad = parse_comparator_output("", "nanoda: declaration mismatch on theorem foo", 1)
    assert len(bad) == 1
    assert bad[0][1].rule_id == "EXT-COMPARATOR"
    assert bad[0][1].severity == Severity.CRITICAL


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_lsg010_catches_csimp_native_decide_axiom_smuggling_end_to_end(tmp_path: Path) -> None:
    """Real Lean 4 end-to-end test: `@[csimp]` theorem proved with `sorry` + `native_decide`."""
    f = tmp_path / "CSimpSmuggle.lean"
    f.write_text(
        """
def slowZero (_n : Nat) : Nat := 0
def fastOne (_n : Nat) : Nat := 1

@[csimp]
theorem slowZero_eq_fastOne : @slowZero = @fastOne := sorry

theorem smuggled_false : slowZero 0 = 1 := by
  native_decide
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(decl_name="smuggled_false", run_probes=False, run_llm=False))
    assert not report.errors
    assert len(report.results) == 1
    res = report.results[0]
    lsg010 = [x for x in res.findings if x.rule_id == "LSG010"]
    assert lsg010, f"Expected LSG010 on @[csimp] smuggling, got: {[x.rule_id for x in res.findings]}"
    assert lsg010[0].severity == Severity.CRITICAL
    assert "sorryAx" in (lsg010[0].evidence or "")
    assert "slowZero_eq_fastOne" in (lsg010[0].evidence or "")


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_lsg010_catches_implemented_by_tcb_expansion_end_to_end(tmp_path: Path) -> None:
    f = tmp_path / "ImplBy.lean"
    f.write_text(
        """
def implFn (n : Nat) : Nat := n + 1

@[implemented_by implFn]
def specFn (n : Nat) : Nat := n

theorem uses_impl_by : specFn 0 = 0 := rfl
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(decl_name="uses_impl_by", run_probes=False, run_llm=False))
    assert not report.errors
    assert len(report.results) == 1
    lsg010 = [x for x in report.results[0].findings if x.rule_id == "LSG010"]
    assert lsg010
    assert lsg010[0].severity == Severity.HIGH
    assert "specFn -> implFn" in (lsg010[0].evidence or "")


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.slow
def test_witness_lifter_and_suggest_fix_recheck_end_to_end(tmp_path: Path) -> None:
    f = tmp_path / "BadSub.lean"
    f.write_text("theorem bad_sub (a b : Nat) : a - b + b = a := sorry\n", encoding="utf-8")
    decl = DeclIR(
        declName="bad_sub",
        kind="theorem",
        usesSorry=True,
        prettyType="∀ (a b : Nat), a - b + b = a",
        binders=[
            BinderInfoIR(name="a", prettyType="Nat", isProp=False, isInstance=False, binderKind="default"),
            BinderInfoIR(name="b", prettyType="Nat", isProp=False, isInstance=False, binderKind="default"),
        ],
    )

    # 1. Lift discrete witness `a = 0, b = 1` (with NO optional_lean_example) to kernel-certified refutation
    w = DivergingWitness(object_description="Counterexample: take a = 0, b = 1.")
    ok, note, lifted = lift_witness_to_lean_refutation(decl, f, w)
    assert ok is True, note
    assert lifted is not None, f"Expected lifted Lean proof, got None ({note})"
    assert not re.search(r"\bsorry\b", lifted), f"Lifted proof must not contain sorry:\n{lifted}"
    thm_match = re.search(r"^\s*(?:private\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_']*)\s*:", lifted, re.MULTILINE)
    assert thm_match is not None, f"Could not find theorem declaration in lifted proof:\n{lifted}"
    thm_name = thm_match.group(1)

    # Re-verify the lifted proof directly in Lean against the exact negated target and check axioms.
    verify_dir = tmp_path / "_verify_lifted"
    verify_dir.mkdir(exist_ok=True)
    verify_file = verify_dir / "CheckLifted.lean"
    verify_file.write_text(
        "set_option debug.skipKernelTC false\n"
        + lifted
        + f"\ntheorem _lf_exact_neg_check : ¬ (∀ (a b : Nat), a - b + b = a) := @{thm_name}\n"
        + f"#print axioms {thm_name}\n",
        encoding="utf-8",
    )
    proc = subprocess.run(
        ["lean", str(verify_file)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
    )
    out_text = (proc.stdout or "") + "\n" + (proc.stderr or "")
    assert proc.returncode == 0, f"Lean failed verifying lifted proof:\n{out_text}"
    assert "sorryAx" not in out_text, f"Lifted proof depends on sorryAx:\n{out_text}"
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    ax_no = f"'{thm_name}' does not depend on any axioms"
    ax_match = re.search(rf"'{re.escape(thm_name)}' depends on axioms: \[([^\]]*)\]", out_text)
    if ax_no not in out_text:
        assert ax_match is not None, f"Missing #print axioms output for {thm_name}:\n{out_text}"
        used_axioms = {tok.strip() for tok in ax_match.group(1).split(",") if tok.strip()}
        assert used_axioms.issubset(allowed_axioms), f"Unexpected axioms: {used_axioms}\n{out_text}"


    # 2. End-to-end Layer 3 mock verifying LSG302 upgrades to LSG301 + --suggest-fix rechecks cleanly
    mock_responses = [
        ({"blind_translation": "For all Nat a, b, (a - b) + b = a."}, 80, 20),
        (
            {
                "verdict": "MISFORMALIZED",
                "sci_category": "I-NatSubTruncation",
                "summary": "Nat subtraction truncates when a < b.",
                "suggested_lean_signature": "∀ (a b : Nat), b ≤ a → a - b + b = a",
                "diverging_witness": {
                    "object_description": "Take a = 0, b = 1: (0 - 1) + 1 = 1 != 0.",
                    "lean_truth_value": "False",
                    "informal_truth_value": "True over integers",
                },
            },
            100,
            40,
        ),
    ]
    with (
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=mock_responses),
        patch.dict("sys.modules", {"openai": SimpleNamespace(OpenAI=lambda **_: object())}),
    ):
        verdict, findings = run_llm_audit(
            decl=decl,
            file_path=f,
            spec_text="For all integers a, b, (a - b) + b = a.",
            prior_findings=[],
            verify_witness=True,
            suggest_fix=True,
            api_key="test-key",
        )
    assert verdict.diverging_witness is not None
    assert verdict.diverging_witness.kernel_verified is True
    assert any(x.rule_id == "LSG301" and x.severity == Severity.CRITICAL for x in findings)
    assert verdict.fix_recheck is not None
    assert verdict.fix_recheck.compiles is True
    assert verdict.fix_recheck.l0_2_clean is True
    assert "b ≤ a" in verdict.fix_recheck.unified_diff

    # 3. A vacuous suggested fix is caught by L0-2 re-audit (l0_2_clean == False)
    vacuous_check = recheck_suggested_fix(
        decl=decl,
        file_path=f,
        suggested_signature="∀ (a b : Nat), a > 10 → a < 5 → a - b + b = a",
    )
    assert vacuous_check.compiles is True
    assert vacuous_check.l0_2_clean is False
    assert any("LSG201" in item for item in vacuous_check.remaining_findings)
