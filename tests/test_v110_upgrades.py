"""Tests for v1.1.0 upgrades:
1. Multi-Root joint audit (`--roots`) merging related declarations & shared review cone
2. FaithAlign 3-state `UNDECIDABLE` + `missing_context` + `LSG304`
3. `formal-conjectures` rules (`LSG015` empty-set `sInf S = 0`, misplaced `answer(...)`) + `ℝ≥0∞` exemption
4. LeanTrail 5-state Paper/Blueprint Coverage Engine (`lean-faith coverage` + `--export-tasks`)
5. ShadowBench `SA-Pass_soft` continuous score + mocked `lean-faith shadow-gen` kernel verification
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path
from unittest.mock import patch

import pytest
from typer.testing import CliRunner

from lean_faith.cli import app
from lean_faith.coverage import (
    audit_paper_coverage,
    export_agent_task_queue,
    render_coverage_markdown,
)
from lean_faith.equiv import check_shadow_alignment, generate_verified_shadows
from lean_faith.ir import AstSignals, DeclIR, Severity
from lean_faith.junk_registry import evaluate_junk_registry
from lean_faith.llm_auditor import run_llm_audit
from lean_faith.pipeline import AuditConfig, audit_file
from lean_faith.static_rules import evaluate_static_rules


def test_lsg015_formal_conjectures_and_ennreal_unicode_exemption() -> None:
    """LSG015 catches unguarded `sInf S = 0` & misplaced `answer(...)`; `ℝ≥0∞` exempts LSG003."""
    bad_inf = DeclIR(
        declName="Erdos.bad_inf",
        kind="theorem",
        prettyType="∀ ξ : ℝ, sInf {x : ℝ | x > 0} = 0",
        astSignals=AstSignals(usedConstants=["sInf"]),
    )
    fs = evaluate_static_rules(bad_inf)
    assert any(f.rule_id == "LSG015" and f.sci_category == "I-EmptySetInfZeroTrap" for f in fs)

    bad_ans = DeclIR(
        declName="Erdos.bad_ans",
        kind="theorem",
        prettyType="∀ n : Nat, answer(sorry) ↔ n = 0",
    )
    fs_ans = evaluate_static_rules(bad_ans)
    assert any(f.rule_id == "LSG015" and f.sci_category == "S-MisplacedAnswerMacro" for f in fs_ans)

    # Complete lattice Unicode notation `ℝ≥0∞` downgrades LSG003 to INFO (not HIGH)
    enn_decl = DeclIR(
        declName="Erdos1038.vol_inf",
        kind="theorem",
        prettyType="((229 : ℝ≥0∞) / 125) ≤ ⨅ f, volume {x | True}",
        astSignals=AstSignals(usedConstants=["sInf"]),
    )
    reg_fs = evaluate_junk_registry(enn_decl)
    assert all(f.severity == Severity.INFO for f in reg_fs)


def test_faithalign_undecidable_three_state_and_lsg304(tmp_path: Path) -> None:
    """Layer 3 supports FaithAlign `UNDECIDABLE` + `missing_context` and emits INFO `LSG304`."""
    decl = DeclIR(
        declName="ETP.eq1682_full_spectrum",
        kind="theorem",
        prettyType="HasFullSpectrum Equation1682",
    )

    def _fake_call(client, model, system_prompt, user_prompt, **kwargs):
        if "translator" in system_prompt.lower():
            return {"blind_translation": "Equation1682 satisfies opaque predicate HasFullSpectrum.", "formal_clauses": []}, 100, 30
        return {
            "clause_checks": [{"clause": "HasFullSpectrum definition", "status": "UNVERIFIABLE", "note": "Not in snippet"}],
            "verdict": "UNDECIDABLE",
            "confidence": 0.4,
            "sci_category": "H-UndecidableContextGap",
            "summary": "Cannot verify alignment without the definition of `HasFullSpectrum`.",
            "missing_context": ["HasFullSpectrum", "Equation1682"],
            "suggested_lean_signature": None,
            "diverging_witness": {"object_description": "", "lean_truth_value": "", "informal_truth_value": ""},
        }, 200, 60

    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(object(), "mock-model")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake_call),
    ):
        verdict, findings = run_llm_audit(
            decl=decl,
            file_path=tmp_path / "Main.lean",
            spec_text="Equation 1682 has full spectrum over finite magmas.",
            prior_findings=[],
            model="mock-model",
            numeric_check=False,
        )

    assert verdict.verdict == "UNDECIDABLE"
    assert verdict.missing_context == ["HasFullSpectrum", "Equation1682"]
    assert len(findings) == 1
    assert findings[0].rule_id == "LSG304"
    assert findings[0].severity == Severity.INFO
    assert "HasFullSpectrum" in (findings[0].evidence or "")


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_multi_root_joint_audit(tmp_path: Path) -> None:
    """`--roots` merges multiple related declarations into one unified audit result."""
    lean_file = tmp_path / "Joint.lean"
    lean_file.write_text(
        """
def ValidPair (a b : Nat) : Prop := b ≤ a

theorem part_one (a b : Nat) (h : ValidPair a b) : a - b + b = a := by
  unfold ValidPair at h
  omega

theorem part_two (a : Nat) : a + 0 = a := Nat.add_zero a
""".strip()
        + "\n",
        encoding="utf-8",
    )
    report = audit_file(
        lean_file,
        AuditConfig(roots=["part_one", "part_two"], run_probes=True, run_llm=False),
    )
    assert len(report.results) == 1
    r = report.results[0]
    assert r.joint_roots == ["part_one", "part_two"]
    assert "part_one" in r.pretty_type and "part_two" in r.pretty_type
    assert any(ld.name == "ValidPair" for ld in r.local_defs)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_leantrail_five_state_coverage_and_task_queue(tmp_path: Path) -> None:
    """LeanTrail coverage assigns all 5 states + TCB taint + dependency-ordered Agent task queue."""
    proj = tmp_path / "demo_proj"
    proj.mkdir()
    bp = proj / "blueprint"
    bp.mkdir()
    (bp / "blueprint-html-cache.json").write_text(
        json.dumps(
            {
                "nodes": [
                    {"id": "thm:proved", "title": "Proved Theorem", "lean": ["proved_thm"], "text": "a + 0 = a"},
                    {"id": "thm:stub", "title": "Stub Theorem", "lean": ["stub_thm"], "uses": ["thm:proved"], "text": "a + b = b + a"},
                    {"id": "thm:tcb", "title": "Axiom Tainted", "lean": ["tcb_thm"], "text": "uses custom axiom"},
                    {"id": "thm:planned", "title": "Planned Node", "lean": ["not_written_yet"], "uses": ["thm:stub"], "text": "future lemma"},
                ]
            }
        ),
        encoding="utf-8",
    )
    paper = proj / "paper.tex"
    paper.write_text(
        r"""
\begin{theorem}[Unmapped Paper Result]\label{thm:missing}
Every integer has a successor not yet in the blueprint.
\end{theorem}
""".strip()
        + "\n",
        encoding="utf-8",
    )
    (proj / "Main.lean").write_text(
        """
axiom cheat_ax : False

theorem proved_thm (a : Nat) : a + 0 = a := Nat.add_zero a
theorem stub_thm (a b : Nat) : a + b = b + a := sorry
theorem tcb_thm : 1 = 2 := False.elim cheat_ax
""".strip()
        + "\n",
        encoding="utf-8",
    )

    cov = audit_paper_coverage(proj, paper_path=paper, run_probes=False, run_llm=False)
    by_id = {it.item_id: it for it in cov.items}
    assert by_id["thm:proved"].state == "Formalized"
    assert by_id["thm:stub"].state == "Statement only"
    assert by_id["thm:tcb"].state == "Partial"
    assert by_id["thm:tcb"].tcb_tainted is True
    assert by_id["thm:planned"].state == "Blueprint only"
    assert by_id["thm:missing"].state == "Missing"

    queue = json.loads(export_agent_task_queue(cov))
    assert queue["total_tasks"] == 4
    # TCB-tainted `thm:tcb` is ready + highest priority (rank 0)
    assert queue["tasks"][0]["item_id"] == "thm:tcb"
    assert queue["tasks"][0]["ready"] is True
    # `thm:planned` depends on `thm:stub` (unmet), so ready is False
    planned_task = next(t for t in queue["tasks"] if t["item_id"] == "thm:planned")
    assert planned_task["ready"] is False
    assert planned_task["unmet_dependencies"] == ["thm:stub"]

    md = render_coverage_markdown(cov)
    assert "`[TCB_TAINTED]`" in md

    # Also exercise CLI `lean-faith coverage --export-tasks`
    tasks_out = tmp_path / "tasks.json"
    runner = CliRunner()
    res = runner.invoke(
        app,
        ["coverage", str(proj), "--paper", str(paper), "--export-tasks", str(tasks_out), "--quiet"],
    )
    assert res.exit_code == 0, res.output
    assert json.loads(tasks_out.read_text(encoding="utf-8"))["total_tasks"] == 4


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_sapass_soft_continuous_score_and_shadow_gen() -> None:
    """SA-Pass_soft returns partial credit strictly in [0, 1] (== 1.0 iff SA-Pass passes) & shadow-gen verifies."""
    # Partial pass: candidate implies shadow 0, fails shadow 1, backward fails => 1/3
    partial = check_shadow_alignment(
        candidate_prop="∀ n : Nat, n + 0 = n",
        shadow_props=[
            "∀ n : Nat, n + 0 = n",
            "∀ n : Nat, n = 0",
        ],
    )
    assert partial.sa_pass is False
    assert partial.sa_pass_soft is not None
    assert 0.0 < partial.sa_pass_soft < 1.0
    assert partial.shadow_results == [True, False]

    # Mocked LLM shadow-gen verified in REAL Lean 4 kernel!
    fake_shadows = (
        {
            "shadows": [
                "∀ x : Nat, x = 0 → x + x = 0",
                "∀ y : Nat, y + y = 0 → y = 0",
            ],
            "rationale": "Split biconditional into both directions.",
        },
        80,
        40,
    )
    with (
        patch("lean_faith.providers.ProviderLLMClient.create", return_value=(type("C", (), {"provider": "deepseek"})(), "deepseek-chat")),
        patch("lean_faith.providers.call_provider_json", return_value=fake_shadows),
    ):
        gen = generate_verified_shadows("∀ n : Nat, n = 0 ↔ n + n = 0", model="deepseek-chat")
    assert gen["complete"] is True
    assert gen["verification"]["sa_pass"] is True  # type: ignore[index]
    assert gen["verification"]["sa_pass_soft"] == 1.0  # type: ignore[index]


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_native_lean_ide_linter_emits_live_warnings(tmp_path: Path) -> None:
    """Native `lean/LeanFaithLinter.lean` compiles & emits live LSG001/LSG002 warnings on import."""
    import os
    import subprocess

    linter_src = Path("lean/LeanFaithLinter.lean").resolve()
    assert linter_src.is_file()
    shutil.copy(linter_src, tmp_path / "LeanFaithLinter.lean")

    c1 = subprocess.run(
        ["lean", "-o", "LeanFaithLinter.olean", "LeanFaithLinter.lean"],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
    )
    assert c1.returncode == 0, c1.stdout + c1.stderr

    demo = tmp_path / "Demo.lean"
    demo.write_text(
        "import LeanFaithLinter\n\n"
        "theorem bad_sub (a b : Nat) : a - b + b = a := sorry\n"
        "theorem bad_div (a b : Nat) : (a / b) * b = a := sorry\n"
        "theorem ok_sub (a b : Nat) (h : b ≤ a) : a - b + b = a := by omega\n",
        encoding="utf-8",
    )
    env = dict(os.environ)
    env["LEAN_PATH"] = str(tmp_path) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    c2 = subprocess.run(
        ["lean", "Demo.lean"],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
    )
    out = c2.stdout + c2.stderr
    assert c2.returncode == 0, out
    assert "[lean-faith LSG001]" in out and "bad_sub" in out
    assert "[lean-faith LSG002]" in out and "bad_div" in out
    assert "ok_sub" not in out

