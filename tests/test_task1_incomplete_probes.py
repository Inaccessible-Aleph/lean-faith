"""Task 1 tests: Timeouts, elaboration errors, and maxHeartbeats exhaustion MUST NEVER display PASS."""

from __future__ import annotations

import json
import shutil
from pathlib import Path
from unittest.mock import patch

import pytest
from typer.testing import CliRunner

from lean_faith.cli import app
from lean_faith.dynamic_probes import run_dynamic_probes_batch
from lean_faith.ir import (
    AuditReport,
    BinderInfoIR,
    DeclAuditResult,
    DeclIR,
    DynamicProbeSummary,
)
from lean_faith.lean_runner import LeanExecResult
from lean_faith.pipeline import AuditConfig, audit_file, build_v2_report_from_v1
from lean_faith.report import render_html, render_markdown, render_sarif, render_terminal


def _make_vac_decl(name: str) -> DeclIR:
    return DeclIR(
        declName=name,
        kind="theorem",
        usesSorry=True,
        prettyType="∀ (n : Nat), n > 10 → n < 5 → n = 42",
        conclusionPretty="n = 42",
        binders=[
            BinderInfoIR(name="n", prettyType="Nat", isProp=False, isInstance=False, binderKind="default"),
            BinderInfoIR(name="h1", prettyType="n > 10", isProp=True, isInstance=False, binderKind="default"),
            BinderInfoIR(name="h2", prettyType="n < 5", isProp=True, isInstance=False, binderKind="default"),
        ],
    )


def test_timeout_with_partial_output_bisects_and_marks_unfinished_incomplete(tmp_path: Path) -> None:
    """Mocked Lean timeout: partial `#print axioms` are harvested; timed-out singletons are INCOMPLETE."""
    lean_file = tmp_path / "Sample.lean"
    lean_file.write_text("-- stub\n", encoding="utf-8")
    d1 = _make_vac_decl("d1")
    d2 = _make_vac_decl("d2")

    call_count = 0

    def _fake_run(code: str, cwd: Path, lake_root=None, timeout_s: float = 15.0, **kwargs):
        nonlocal call_count
        call_count += 1
        # First call (chunk of both d1 & d2) times out after finishing only d1's vacuity probe
        if call_count == 1:
            return LeanExecResult(
                returncode=124,
                stdout="'_LeanFaithBatchProbes._lf_vac_0_d1' depends on axioms: [propext, Quot.sound]\n",
                stderr="[lean-faith] Timed out",
                elapsed_ms=1000,
                timed_out=True,
            )
        # Subsequent bisected calls also time out for remaining probes
        return LeanExecResult(
            returncode=124,
            stdout="",
            stderr="[lean-faith] Timed out",
            elapsed_ms=500,
            timed_out=True,
        )

    with patch("lean_faith.dynamic_probes.run_lean_snippet", side_effect=_fake_run):
        res = run_dynamic_probes_batch(
            lean_file,
            [d1, d2],
            timeout_s=5.0,
            enable_plausible=False,
            chunk_size=20,
            total_timeout_s=30.0,
        )

    # d1 harvested its vacuity hit from partial output, while its remaining probes are incomplete
    s1, f1 = res["d1"]
    assert any(f.rule_id == "LSG201" for f in f1)
    assert s1.probe_status == "incomplete"
    assert len(s1.incomplete_probes) > 0

    # d2 got NO #print axioms -> MUST be incomplete (never silently complete/PASS!)
    s2, f2 = res["d2"]
    assert not f2
    assert s2.probe_status == "incomplete"
    assert any("vacuity" in p for p in s2.incomplete_probes)
    assert call_count >= 2  # Verified bisection happened!


def test_elaboration_and_heartbeat_errors_mark_probe_incomplete(tmp_path: Path) -> None:
    """Even if Lean prints `[sorryAx]` after an elaboration error on a probe, that probe is INCOMPLETE."""
    lean_file = tmp_path / "Err.lean"
    lean_file.write_text("-- stub\n", encoding="utf-8")
    d1 = _make_vac_decl("bad_decl")

    def _fake_run(code: str, cwd: Path, lake_root=None, timeout_s: float = 15.0, **kwargs):
        lines = code.splitlines()
        out_lines = []
        for i, ln in enumerate(lines):
            if "theorem _lf_vac_0_bad_decl" in ln:
                out_lines.append(
                    f"probe.lean:{i + 1}:10: error(lean.unknownIdentifier): Unknown identifier `Foo`"
                )
                out_lines.append("'_LeanFaithBatchProbes._lf_vac_0_bad_decl' depends on axioms: [sorryAx]")
            elif ln.startswith("#print axioms "):
                pname = ln.split("#print axioms ", 1)[1].strip()
                if pname != "_lf_vac_0_bad_decl":
                    out_lines.append(f"'_LeanFaithBatchProbes.{pname}' depends on axioms: [sorryAx]")
        return LeanExecResult(
            returncode=1 if any("error(" in x for x in out_lines) else 0,
            stdout="\n".join(out_lines) + "\n",
            stderr="",
            elapsed_ms=200,
            timed_out=False,
        )

    with patch("lean_faith.dynamic_probes.run_lean_snippet", side_effect=_fake_run):
        res = run_dynamic_probes_batch(lean_file, [d1], enable_plausible=False)

    s1, _ = res["bad_decl"]
    assert s1.probe_status == "incomplete"
    assert any("vacuity" in p for p in s1.incomplete_probes)


def test_reports_never_show_pass_for_incomplete_decl() -> None:
    """Terminal, Markdown, SARIF, and HTML reports MUST display INCOMPLETE (never PASS)."""
    from io import StringIO

    from rich.console import Console

    r = DeclAuditResult(
        decl_name="slow_thm",
        file_path="Big.lean",
        lifecycle_stage="pre-proof",
        fingerprint="sha256:1234",
        pretty_type="∀ n : Nat, n = n",
        probe_status="incomplete",
        incomplete_probes=["vacuity", "falsifiability"],
        dynamic_probes=DynamicProbeSummary(
            ran=True,
            probe_status="incomplete",
            incomplete_probes=["vacuity", "falsifiability"],
            incomplete_reasons=["timeout"],
        ),
        findings=[],
    )
    report = AuditReport(target="Big.lean", results=[r])

    buf = StringIO()
    render_terminal(report, console=Console(file=buf, force_terminal=False, width=120))
    term_out = buf.getvalue()
    assert "INCOMPLETE" in term_out
    assert "PASS" not in term_out

    md = render_markdown(report)
    assert "INCOMPLETE" in md
    assert "| `slow_thm` | `pre-proof` | `INCOMPLETE` |" in md

    sarif = json.loads(render_sarif(report))
    assert any(item["ruleId"] == "LSG900" for item in sarif["runs"][0]["results"])

    html_doc = render_html(report)
    assert "INCOMPLETE" in html_doc
    assert 'data-sev="incomplete"' in html_doc


def test_cli_fail_on_incomplete_exit_code_distinct(tmp_path: Path) -> None:
    """When `--fail-on != none`, incomplete audit exits with distinct code 3; `--allow-incomplete` exits 0."""
    lean_file = tmp_path / "Incomplete.lean"
    lean_file.write_text("theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := sorry\n", encoding="utf-8")

    fake_report = AuditReport(
        target=str(lean_file),
        results=[
            DeclAuditResult(
                decl_name="t",
                file_path=str(lean_file),
                lifecycle_stage="pre-proof",
                fingerprint="sha256:abcd",
                pretty_type="∀ n : Nat, n > 10 → n < 5 → n = 42",
                probe_status="incomplete",
                incomplete_probes=["vacuity"],
            )
        ],
    )
    runner = CliRunner()
    def _fake_audit_v2(req, policy):
        return build_v2_report_from_v1(fake_report, policy, request=req), fake_report

    with patch("lean_faith.cli.audit_v2_with_v1", side_effect=_fake_audit_v2):
        # Default when --fail-on critical -> MUST fail with distinct exit code 3
        r_fail = runner.invoke(app, ["audit", str(lean_file), "--fail-on", "critical", "--quiet"])
        assert r_fail.exit_code == 3, r_fail.output

        # Explicit --allow-incomplete -> exits 0
        r_allow = runner.invoke(
            app,
            ["audit", str(lean_file), "--fail-on", "critical", "--allow-incomplete", "--quiet"],
        )
        assert r_allow.exit_code == 0, r_allow.output

        # Explicit --fail-on-incomplete even with --fail-on none -> exits 3
        r_force = runner.invoke(
            app,
            ["audit", str(lean_file), "--fail-on", "none", "--fail-on-incomplete", "--quiet"],
        )
        assert r_force.exit_code == 3, r_force.output

    # Partial report.errors alongside a passing decl MUST ALSO exit 3 (never silently exit 0!)
    partial_err_report = AuditReport(
        target=str(lean_file),
        results=[
            DeclAuditResult(
                decl_name="ok_decl",
                file_path=str(lean_file),
                lifecycle_stage="post-proof",
                fingerprint="sha256:0000",
                pretty_type="True",
                probe_status="complete",
            )
        ],
        errors=["Failed to elaborate BrokenFile.lean"],
    )
    def _fake_partial_v2(req, policy):
        return build_v2_report_from_v1(partial_err_report, policy, request=req), partial_err_report

    with patch("lean_faith.cli.audit_v2_with_v1", side_effect=_fake_partial_v2):
        r_partial = runner.invoke(app, ["audit", str(lean_file), "--fail-on", "critical", "--quiet"])
        assert r_partial.exit_code == 3, r_partial.output


def test_equiv_partial_timeout_or_missing_probe_returns_error() -> None:
    """Proactive similar-bug fix: equiv MUST return ERROR if any expected probe is missing or timed out."""
    from lean_faith.equiv import check_statement_equivalence

    partial_res = LeanExecResult(
        returncode=124,
        stdout="'_LeanFaithEquiv._fwd' depends on axioms: [propext]\n",
        stderr="[lean-faith] Timed out",
        elapsed_ms=500,
        timed_out=True,
    )
    with patch("lean_faith.equiv.run_lean_snippet", return_value=partial_res):
        eq = check_statement_equivalence("True", "True")
    assert eq.relation == "ERROR"


def test_cache_refuses_incomplete_or_skipped_verdicts(tmp_path: Path) -> None:
    """Task 1H: Incomplete probes or SKIPPED/UNSPECIFIED LLM verdicts MUST NOT be cached."""
    from lean_faith.cache import VerdictCache
    from lean_faith.ir import LLMVerdict

    cache = VerdictCache(tmp_path / "cache")
    cache.put("fp_inc", LLMVerdict(ran=True, verdict="ALIGNED"), complete=False)
    assert cache.get("fp_inc") is None

    cache.put("fp_skip", LLMVerdict(ran=False, verdict="SKIPPED"), complete=True)
    assert cache.get("fp_skip") is None

    cache.put("fp_ok", LLMVerdict(ran=True, verdict="ALIGNED"), complete=True)
    cached = cache.get("fp_ok")
    assert cached is not None and cached.verdict == "ALIGNED"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_repro_300_theorems_plus_vac_reports_lsg201_or_incomplete(tmp_path: Path) -> None:
    """Exact reproduction script from Task 1: 300 hard theorems + `vac` MUST catch LSG201 (or INCOMPLETE, never PASS)."""
    lines = []
    for i in range(300):
        lines.append(
            f"theorem t{i} (a b c d : Nat) (h1 : a < b) (h2 : b < c) "
            f"(h3 : c < d) (h4 : 0 < a) (h5 : d < 1000) : "
            f"a*b*c*d % 97 + (d - a) * (c - b) ≠ 123456789 := sorry"
        )
    lines.append("theorem vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := sorry")
    repro = tmp_path / "repro_300.lean"
    repro.write_text("\n".join(lines) + "\n", encoding="utf-8")

    report = audit_file(
        repro,
        AuditConfig(run_probes=True, run_llm=False, enable_plausible=False),
    )
    by_name = {r.decl_name: r for r in report.results}
    assert "vac" in by_name
    vac = by_name["vac"]
    has_lsg201 = any(f.rule_id == "LSG201" for f in vac.findings)
    assert has_lsg201 or vac.probe_status == "incomplete", (
        f"vac silently passed! probe_status={vac.probe_status}, findings={vac.findings}"
    )
    # Ideally chunking + olean precompilation catches LSG201 directly!
    assert has_lsg201, f"Expected chunked probes to catch LSG201 on vac, got {vac}"
