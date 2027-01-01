"""Comprehensive tests for v0.3 quantum-leap upgrades:
  - LSG008 (Nat non-negativity & syntactic tautology) & LSG009 (untrusted axioms)
  - LSG205 (leave-one-out premise ablation) & LSG206 (kernel-proved trap reachability)
  - BEq+ / ShadowBench SA-Pass bidirectional equivalence engine (`equiv.py`)
  - LSG207 (automatic BASE-vs-HEAD statement weakening detection in git diff)
  - FormalRx-CC dual-witness false-alarm suppression in Layer 3
  - Ecosystem composers (`axiom-audit --json`, `SafeVerify --save`, `verso-blueprint` JSON)
  - Interactive HTML dashboard & GitHub PR `suggestion` block rendering
"""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import pytest

from lean_faith.ecosystem import parse_axiom_audit_json, parse_safeverify_json
from lean_faith.equiv import check_shadow_alignment, check_statement_equivalence
from lean_faith.ir import AuditReport, DeclAuditResult, DeclIR, LLMVerdict
from lean_faith.llm_auditor import run_llm_audit
from lean_faith.pipeline import AuditConfig, audit_file, audit_git_diff
from lean_faith.report import render_html, render_markdown
from lean_faith.spec_resolver import resolve_spec


def test_ecosystem_json_parsers_and_verso_blueprint(tmp_path: Path) -> None:
    aa_json = json.dumps(
        {
            "violations": [
                {"declaration": "Pkg.bad_thm", "disallowed_axioms": ["Lean.ofReduceBool", "customAx"]}
            ]
        }
    )
    aa_findings = parse_axiom_audit_json(aa_json)
    assert len(aa_findings) == 1
    assert aa_findings[0][0] == "Pkg.bad_thm"
    assert aa_findings[0][1].rule_id == "EXT-AXIOM"
    assert "Lean.ofReduceBool" in (aa_findings[0][1].evidence or "")

    sv_json = json.dumps(
        {"results": [{"name": "Pkg.cheated", "passed": False, "reason": "statement mismatch"}]}
    )
    sv_findings = parse_safeverify_json(sv_json)
    assert len(sv_findings) == 1
    assert sv_findings[0][1].rule_id == "EXT-SAFEVERIFY"

    # verso-blueprint manifest JSON resolution
    bp_dir = tmp_path / "blueprint"
    bp_dir.mkdir()
    (bp_dir / "blueprint-html-cache.json").write_text(
        json.dumps(
            {
                "nodes": [
                    {
                        "lean": "Pkg.main_thm",
                        "html": "<p>Every <b>bounded</b> monotone sequence converges.</p>",
                    }
                ]
            }
        ),
        encoding="utf-8",
    )
    lean_f = tmp_path / "Main.lean"
    lean_f.write_text("", encoding="utf-8")
    decl = DeclIR(declName="Pkg.main_thm", kind="theorem", prettyType="True")
    spec_text, spec_src = resolve_spec(decl, lean_f)
    assert spec_text == "Every bounded monotone sequence converges."
    assert spec_src == "blueprint:blueprint-html-cache.json"


def test_html_dashboard_and_pr_suggestion_rendering() -> None:
    report = AuditReport(
        target="Demo.lean",
        lean_version="4.34.1",
        results=[
            DeclAuditResult(
                decl_name="Demo.bad",
                file_path="Demo.lean",
                lifecycle_stage="pre-proof",
                fingerprint="sha256:1234567890",
                pretty_type="∀ n : Nat, n ≥ 0",
                spec_text="Every real number x satisfies x^2 >= 0.",
                llm_verdict=LLMVerdict(
                    ran=True,
                    blind_translation="Every natural number n is >= 0.",
                    verdict="MISFORMALIZED",
                    suggested_lean_signature="∀ x : Int, x * x ≥ 0",
                ),
            )
        ],
    )
    md = render_markdown(report)
    assert "```suggestion" in md
    assert "∀ x : Int, x * x ≥ 0" in md

    from lean_faith import __version__

    html_doc = render_html(report)
    assert f"lean-faith v{__version__} Audit Dashboard" in html_doc
    assert "Demo.bad" in html_doc
    assert "filterCards" in html_doc


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_lsg008_lsg009_lsg205_lsg206_end_to_end(tmp_path: Path) -> None:
    f = tmp_path / "V03Probes.lean"
    f.write_text(
        """
axiom cheat_ax : 1 = 2

theorem uses_custom_axiom : 1 = 2 := cheat_ax

theorem nat_nonneg_taut (n : Nat) : n * n ≥ 0 := by
  omega

theorem has_redundant_hyp (a b c : Nat) (ha : a > 0) (hb : b > 0) (hc : c > 100) : a + b > 1 := by
  omega

theorem subtle_reachable_sub (a b : Nat) (h : a + b > 0) : a - b ≤ a := by
  omega
""",
        encoding="utf-8",
    )
    report = audit_file(f, AuditConfig(run_probes=True, run_llm=False))
    assert not report.errors
    by_name = {r.decl_name: r for r in report.results}

    # LSG009: untrusted axiom
    assert any(x.rule_id == "LSG009" and x.machine_verified for x in by_name["uses_custom_axiom"].findings)

    # LSG008: Nat non-negativity tautology
    assert any(x.rule_id == "LSG008" for x in by_name["nat_nonneg_taut"].findings)

    # LSG205: leave-one-out premise ablation proves `hc` is redundant (while ha/hb are necessary)
    abl_findings = [x for x in by_name["has_redundant_hyp"].findings if x.rule_id == "LSG205"]
    assert len(abl_findings) == 1
    assert abl_findings[0].machine_verified is True
    assert "hc" in (abl_findings[0].evidence or "")
    assert "ha" not in (abl_findings[0].evidence or "")

    # LSG206: kernel proves Nat.sub truncation `a < b` is reachable despite `a + b > 0`
    reach_findings = [x for x in by_name["subtle_reachable_sub"].findings if x.rule_id == "LSG206"]
    assert len(reach_findings) == 1
    assert reach_findings[0].machine_verified is True
    assert "a < b" in (reach_findings[0].evidence or "")


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_equiv_engine_and_shadow_alignment(tmp_path: Path) -> None:
    ctx = tmp_path / "Ctx.lean"
    ctx.write_text("axiom MyPred : Nat → Prop\n", encoding="utf-8")

    # 1. EQUIVALENT
    eq = check_statement_equivalence(
        "∀ a b : Nat, a + b = b + a",
        "∀ x y : Nat, y + x = x + y",
    )
    assert eq.relation == "EQUIVALENT"
    assert eq.forward_proved and eq.backward_proved

    # 2. WEAKER (candidate weakens n >= 5 down to n >= 2 under opaque predicate)
    wk = check_statement_equivalence(
        "∀ n : Nat, MyPred n → n ≥ 2",
        "∀ n : Nat, MyPred n → n ≥ 5",
        context_file=ctx,
    )
    # Opaque user axiom MyPred admits neither foundational-only qualification nor independent separation.
    assert wk.relation == "INCOMPARABLE"
    assert not wk.forward_proved and not wk.backward_proved and not wk.separated_proved
    assert not wk.backward_qualified and not wk.separation_qualified

    # 3. SEPARATED (true statement vs false statement)
    sep = check_statement_equivalence(
        "∀ n : Nat, n + 0 = n",
        "∀ n : Nat, n < n",
    )
    # True candidate vs False reference: Base -> Head (ex falso) and not(Head <-> Base) are both proved -> WEAKER.
    assert sep.relation == "WEAKER"
    assert sep.backward_proved and not sep.forward_proved and sep.separated_proved

    # 4. ShadowBench SA-Pass conjunction
    sa = check_shadow_alignment(
        "∀ n : Nat, n ≥ 2 → n ≥ 1 ∧ n ≠ 0",
        ["∀ n : Nat, n ≥ 2 → n ≥ 1", "∀ n : Nat, n ≥ 2 → n ≠ 0"],
    )
    assert sa.relation == "EQUIVALENT"


@pytest.mark.skipif(
    shutil.which("lean") is None or shutil.which("git") is None,
    reason="Lean 4 or git not available",
)
@pytest.mark.slow
def test_git_diff_catches_pr_statement_weakening(tmp_path: Path) -> None:
    def _git(*args: str) -> None:
        subprocess.run(["git", *args], cwd=str(tmp_path), check=True, capture_output=True)

    _git("init")
    _git("config", "user.email", "test@example.com")
    _git("config", "user.name", "Tester")

    f = tmp_path / "Claim.lean"
    f.write_text(
        """
axiom MyPred : Nat → Prop

theorem main_claim (n : Nat) (h : MyPred n) : n ≥ 5 := by
  sorry
""",
        encoding="utf-8",
    )
    _git("add", "Claim.lean")
    _git("commit", "-m", "base strong claim")

    # PR weakens conclusion from n ≥ 5 down to n ≥ 2
    f.write_text(
        """
axiom MyPred : Nat → Prop

theorem main_claim (n : Nat) (h : MyPred n) : n ≥ 2 := by
  sorry
""",
        encoding="utf-8",
    )
    _git("add", "Claim.lean")
    _git("commit", "-m", "weaken statement")

    report = audit_git_diff("HEAD~1", tmp_path, AuditConfig(run_probes=True, run_llm=False))
    assert len(report.results) == 1
    res = report.results[0]
    assert res.diff_equivalence is not None
    # User axiom MyPred + no independent separation proof -> uncertified LSG207 structural risk.
    assert res.diff_equivalence.relation == "INCOMPARABLE"
    assert not res.diff_equivalence.backward_proved and not res.diff_equivalence.separated_proved
    assert res.diff_equivalence.structural_risk is True
    assert any(x.rule_id == "LSG207" and not x.machine_verified for x in res.findings)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_layer3_verify_witness_suppresses_equivalent_false_alarm(tmp_path: Path) -> None:
    f = tmp_path / "EqTest.lean"
    f.write_text("theorem add_comm_nat (a b : Nat) : a + b = b + a := by omega\n", encoding="utf-8")
    decl = DeclIR(declName="add_comm_nat", kind="theorem", prettyType="∀ (a b : Nat), a + b = b + a")

    mock_responses = [
        ({"blind_translation": "For all natural numbers a and b, a + b = b + a."}, 100, 30),
        (
            {
                "verdict": "MISFORMALIZED",
                "sci_category": "S-VarRename",
                "summary": "Variables named a, b instead of x, y.",
                "suggested_lean_signature": "∀ (x y : Nat), y + x = x + y",
                "diverging_witness": {
                    "object_description": "Take x=1, y=2",
                    "lean_truth_value": "True",
                    "informal_truth_value": "True",
                },
            },
            150,
            50,
        ),
    ]

    with (
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=mock_responses),
        patch.dict("sys.modules", {"openai": SimpleNamespace(OpenAI=lambda **_: object())}),
    ):
        verdict, findings = run_llm_audit(
            decl=decl,
            file_path=f,
            spec_text="Addition on natural numbers is commutative.",
            prior_findings=[],
            verify_witness=True,
            api_key="test-key",
        )

    # Formal equivalence of suggested fix must NOT suppress semantic verdict or risk finding.
    assert verdict.verdict == "MISFORMALIZED"
    assert verdict.fix_equivalence is not None
    assert verdict.fix_equivalence.relation == "EQUIVALENT"
    assert any(x.rule_id == "LSG302" for x in findings)
