"""Regression tests for P0 (shadowing/name capture), P1 (match, --no-probes), and P2 (multi-var bounds)."""

from __future__ import annotations

import shutil
from io import StringIO
from pathlib import Path

import pytest
from rich.console import Console

from lean_faith.ir import AuditReport, DeclAuditResult, DynamicProbeSummary
from lean_faith.pipeline import AuditConfig, audit_file
from lean_faith.report import render_html, render_markdown, render_terminal


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_p0_shadowed_variable_never_captures_outer_guard(tmp_path: Path) -> None:
    """P0: Shadowed inner `a` MUST NOT inherit outer `b ≤ a` guard; must flag LSG001 (and falsify)."""
    f = tmp_path / "Shadowed.lean"
    f.write_text(
        "theorem shadowed (a b : Nat) (h : b ≤ a) (ha : 100 < a) :\n"
        "    ∀ a : Nat, 100 < a → a - b + b = a := sorry\n"
        "theorem top_shadow (a : Nat) (h : a > 10) (a : Nat) : a > 5 := sorry\n",
        encoding="utf-8",
    )
    rep = audit_file(f, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep.errors, rep.errors
    by_name = {r.decl_name: r for r in rep.results}

    sh = by_name["shadowed"]
    assert sh.probe_status == "complete", sh.dynamic_probes
    sh_rules = {f.rule_id for f in sh.findings}
    assert "LSG001" in sh_rules, f"shadowed missed LSG001! findings={sh.findings}"
    assert "LSG202" in sh_rules, f"shadowed should also be falsified (LSG202)! findings={sh.findings}"

    ts = by_name["top_shadow"]
    assert ts.probe_status == "complete", ts.dynamic_probes
    ts_rules = {f.rule_id for f in ts.findings}
    assert "LSG201" not in ts_rules, "top_shadow is NOT vacuous!"
    assert "LSG202" in ts_rules, f"top_shadow is false (inner a = 0), expected LSG202! findings={ts.findings}"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_p1_match_statements_complete_and_respect_branch_guards(tmp_path: Path) -> None:
    """P1: `match` statements must NOT fail elaboration (INCOMPLETE); `n + 1` branch guards `n - 1`."""
    f = tmp_path / "MatchCases.lean"
    f.write_text(
        "theorem match_basic (n : Nat) :\n"
        "    match n with\n"
        "    | 0 => True\n"
        "    | k + 1 => (k + 1) - 1 = k := sorry\n\n"
        "theorem match_outer_disc (n : Nat) :\n"
        "    match n with\n"
        "    | 0 => True\n"
        "    | _ + 1 => n - 1 < n := sorry\n\n"
        "theorem match_named_disc (n : Nat) :\n"
        "    match h : n with\n"
        "    | 0 => True\n"
        "    | k + 1 => n - 1 = k := sorry\n\n"
        "theorem match_false (n : Nat) :\n"
        "    match n with\n"
        "    | 0 => False\n"
        "    | k + 1 => k = k := sorry\n\n"
        "theorem match_pred_var_unguarded (n : Nat) :\n"
        "    match n with\n"
        "    | 0 => True\n"
        "    | n + 1 => n - 1 ≤ n := sorry\n",
        encoding="utf-8",
    )
    rep = audit_file(f, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep.errors, rep.errors
    by_name = {r.decl_name: r for r in rep.results}

    for name in ("match_basic", "match_outer_disc", "match_named_disc", "match_false", "match_pred_var_unguarded"):
        assert by_name[name].probe_status == "complete", (
            f"{name} was incomplete: {by_name[name].incomplete_probes} "
            f"reasons={by_name[name].dynamic_probes.incomplete_reasons}"
        )

    for clean_name in ("match_basic", "match_outer_disc", "match_named_disc"):
        rules = {f.rule_id for f in by_name[clean_name].findings}
        assert "LSG001" not in rules, f"{clean_name} false-positived LSG001: {by_name[clean_name].findings}"
        assert "LSG206" not in rules, f"{clean_name} false-positived LSG206: {by_name[clean_name].findings}"

    assert any(f.rule_id == "LSG202" for f in by_name["match_false"].findings), by_name["match_false"].findings
    # In `| n + 1 => n - 1 ≤ n`, inner `n` is the predecessor and CAN be 0 -> LSG001 IS valid!
    assert any(f.rule_id == "LSG001" for f in by_name["match_pred_var_unguarded"].findings)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_p1_no_probes_respects_direct_guards_and_never_displays_pass(tmp_path: Path) -> None:
    """P1: `--no-probes` does not false-alarm on directly guarded Nat.sub and never prints PASS."""
    f = tmp_path / "NoProbes.lean"
    f.write_text(
        "theorem guarded_prem (a b : Nat) (h : b ≤ a) : a - b + b = a := sorry\n"
        "theorem guarded_ite (a b : Nat) : if b ≤ a then a - b + b = a else True := sorry\n"
        "theorem unguarded_rev (a b : Nat) (h : a ≤ b) : a - b + b = a := sorry\n"
        "theorem shadowed_sub (a b : Nat) (h : b ≤ a) : ∀ a : Nat, a - b + b = a := sorry\n"
        "theorem skipped_vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := sorry\n",
        encoding="utf-8",
    )
    rep = audit_file(f, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    by_name = {r.decl_name: r for r in rep.results}

    assert all(f.rule_id != "LSG001" for f in by_name["guarded_prem"].findings)
    assert all(f.rule_id != "LSG001" for f in by_name["guarded_ite"].findings)
    assert any(f.rule_id == "LSG001" for f in by_name["unguarded_rev"].findings)
    assert any(f.rule_id == "LSG001" for f in by_name["shadowed_sub"].findings)

    # Skipped probes MUST NOT show PASS in Terminal, Markdown, or HTML!
    r_vac = by_name["skipped_vac"]
    assert r_vac.probe_status == "skipped"
    single_rep = AuditReport(target=str(f), results=[r_vac])

    buf = StringIO()
    render_terminal(single_rep, console=Console(file=buf, force_terminal=False, width=120))
    term_out = buf.getvalue()
    assert "PASS" not in term_out, term_out
    assert "STATIC-ONLY" in term_out or "SKIPPED" in term_out, term_out

    md = render_markdown(single_rep)
    assert "| `skipped_vac` | `pre-proof` | `PASS` |" not in md, md
    assert "STATIC-ONLY" in md or "SKIPPED" in md, md

    html_doc = render_html(single_rep)
    assert 'data-sev="pass"' not in html_doc, html_doc
    assert 'data-sev="skipped"' in html_doc, html_doc


def test_p1_report_skipped_vs_complete_pass_distinction() -> None:
    """Complete probes with 0 findings still show PASS; skipped probes show STATIC-ONLY."""
    r_complete = DeclAuditResult(
        decl_name="ok_thm",
        file_path="A.lean",
        lifecycle_stage="post-proof",
        fingerprint="sha256:1",
        pretty_type="True",
        probe_status="complete",
        dynamic_probes=DynamicProbeSummary(ran=True, probe_status="complete"),
    )
    md = render_markdown(AuditReport(target="A.lean", results=[r_complete]))
    assert "| `ok_thm` | `post-proof` | `PASS` |" in md


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_p2_multi_variable_bounded_false_theorems_caught_by_lsg202(tmp_path: Path) -> None:
    """P2: Multi-variable bounded false statements (3-var, 4-var, Int negative) MUST report LSG202."""
    f = tmp_path / "MultiVarBounds.lean"
    f.write_text(
        "theorem three_var_false (a b c : Nat) (h1 : a > 5) (h2 : b > 17) (h3 : c > 40) :\n"
        "    a + b + c < 1000 := sorry\n"
        "theorem four_var_false (a b c d : Nat) (h1 : a > 5) (h2 : b > 17) (h3 : c > 40) (h4 : d > 10) :\n"
        "    a + b + c + d < 1000 := sorry\n"
        "theorem conj_multi_false (a b c : Nat) (h : a > 5 ∧ b > 17 ∧ c > 40) :\n"
        "    a + b + c < 1000 := sorry\n"
        "theorem closed_box_false (a b c : Nat) (h1 : a > 5) (h2 : a < 500) (h3 : b > 17) (h4 : b < 500) (h5 : c > 40) (h6 : c < 500) :\n"
        "    a + b + c < 1000 := sorry\n"
        "theorem int_neg_false (x y : Int) (h1 : x < -10) (h2 : y < -20) :\n"
        "    x + y > -500 := sorry\n"
        "theorem three_var_true (a b c : Nat) (h1 : a < 10) (h2 : b < 20) (h3 : c < 30) :\n"
        "    a + b + c < 1000 := sorry\n",
        encoding="utf-8",
    )
    rep = audit_file(f, AuditConfig(run_probes=True, run_llm=False, enable_plausible=False))
    assert not rep.errors, rep.errors
    by_name = {r.decl_name: r for r in rep.results}

    for false_name in ("three_var_false", "four_var_false", "conj_multi_false", "closed_box_false", "int_neg_false"):
        f202 = [x for x in by_name[false_name].findings if x.rule_id == "LSG202"]
        assert len(f202) == 1 and f202[0].machine_verified is True, (
            f"{false_name} missed LSG202! findings={by_name[false_name].findings}"
        )

    assert all(x.rule_id != "LSG202" for x in by_name["three_var_true"].findings)
