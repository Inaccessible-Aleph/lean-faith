"""Tests for v0.9.1 P2 upgrades:
1. Lean Compass asymmetric type/value review-cone pruning & compression metrics
2. Deep `verso-blueprint` integration (`lake exe vbp query metadata`, `blueprint_node_id`, `--blueprint-out`)
3. Report rendering (Markdown, HTML, Blueprint JSON) & live multi-file Lean 4 audit wiring
"""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest
from typer.testing import CliRunner

from lean_faith.cli import app
from lean_faith.dep_slicer import _strip_theorem_proof_body, extract_review_cone
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DeclIR,
    Finding,
    ReviewConeDef,
    ReviewConeSummary,
    SCIDimension,
    Severity,
)
from lean_faith.pipeline import AuditConfig, audit_file
from lean_faith.report import render_blueprint_summary, render_html, render_markdown
from lean_faith.spec_resolver import (
    BlueprintNode,
    parse_verso_blueprint_nodes,
    query_vbp_metadata,
    resolve_spec_with_blueprint,
)


def test_strip_theorem_proof_body_handles_nested_named_args() -> None:
    """`:=` inside parenthesized binders/named args must NOT truncate the signature, while top-level `:=` must."""
    sig = "theorem foo (x : Nat := 0) (h : x = 0) : MyDef x = 0 := proof_only_helper x h"
    stripped = _strip_theorem_proof_body(sig)
    assert "MyDef x = 0" in stripped
    assert "x : Nat := 0" in stripped
    assert "proof_only_helper" not in stripped


def test_lean_compass_asymmetric_pruning_and_compression(tmp_path: Path) -> None:
    """Theorems/lemmas & proof-only helpers are pruned; semantic defs & shadowing flags are preserved."""
    defs_file = tmp_path / "Defs.lean"
    defs_file.write_text(
        """
structure CoreSpec where
  bound : Nat

def Continuous (s : CoreSpec) : Prop :=
  s.bound = 0

def proofOnlyHelper (n : Nat) : Nat := n + 1
""".strip()
        + "\n",
        encoding="utf-8",
    )

    lemmas_lines = ["import Defs", ""]
    for i in range(20):
        lemmas_lines.append(f"theorem aux_lemma_{i} (n : Nat) : n = n := rfl")
    lemmas_lines.append("")
    lemmas_lines.append(
        "theorem main_target (s : CoreSpec) (h : Continuous s) : s.bound = 0 := by\n"
        "  let _ := proofOnlyHelper s.bound\n"
        "  exact h\n"
    )
    (tmp_path / "Main.lean").write_text("\n".join(lemmas_lines), encoding="utf-8")

    code, summary = extract_review_cone(tmp_path, tmp_path, "main_target")
    assert code is not None
    assert summary is not None
    assert summary.total_project_decls == 24  # 3 defs + 20 aux lemmas + 1 main_target
    assert summary.total_project_defs == 3
    assert summary.pruned_theorem_count == 20
    assert summary.review_cone_nodes == 3  # main_target + Continuous + CoreSpec
    assert summary.compression_ratio >= 0.85

    # Proof-only helper must NOT leak into the review cone
    assert "proofOnlyHelper" not in code
    def_names = {d.name for d in summary.key_local_defs}
    assert def_names == {"Continuous", "CoreSpec"}
    continuous_entry = next(d for d in summary.key_local_defs if d.name == "Continuous")
    assert continuous_entry.shadows_standard is True
    core_entry = next(d for d in summary.key_local_defs if d.name == "CoreSpec")
    assert core_entry.shadows_standard is False


def test_parse_verso_blueprint_nodes_and_mocked_vbp_query(tmp_path: Path) -> None:
    """`lake exe vbp query metadata` with Lake stdout preamble resolves spec & blueprint_node_id."""
    (tmp_path / "lakefile.toml").write_text(
        'name = "demo"\n[[require]]\nname = "verso-blueprint"\n',
        encoding="utf-8",
    )
    lean_file = tmp_path / "Demo.lean"
    lean_file.write_text("theorem demo_thm : True := trivial\n", encoding="utf-8")

    vbp_stdout = (
        "info: building vbp...\n"
        + json.dumps(
            {
                "nodes": [
                    {
                        "id": "thm:demo",
                        "title": "Main Demo Theorem",
                        "lean": ["Demo.demo_thm"],
                        "uses": ["def:setup"],
                        "html": "<p>Every <b>valid</b> state holds trivially.</p>",
                    }
                ]
            }
        )
    )
    fake_proc = subprocess.CompletedProcess(
        args=["lake", "exe", "vbp", "query", "metadata"],
        returncode=0,
        stdout=vbp_stdout,
        stderr="",
    )

    query_vbp_metadata.cache_clear()
    try:
        with (
            patch("lean_faith.spec_resolver.shutil.which", return_value="/usr/bin/lake"),
            patch("lean_faith.spec_resolver.subprocess.run", return_value=fake_proc) as mock_run,
        ):
            decl = DeclIR(declName="Demo.demo_thm", kind="theorem", prettyType="True")
            spec_text, spec_src, node_id = resolve_spec_with_blueprint(decl, lean_file)
            assert spec_text == "Every valid state holds trivially."
            assert spec_src == "verso-blueprint:vbp"
            assert node_id == "thm:demo"
            # Second call hits lru_cache (no extra subprocess)
            resolve_spec_with_blueprint(decl, lean_file)
            assert mock_run.call_count == 1
    finally:
        query_vbp_metadata.cache_clear()

    # Also test list-format payload directly
    list_nodes = parse_verso_blueprint_nodes(
        json.dumps([{"id": "lem:a", "lean_decls": ["foo"], "statement": "Foo holds."}]),
        source="cache",
    )
    assert len(list_nodes) == 1
    assert list_nodes[0].node_id == "lem:a"
    assert list_nodes[0].matches_decl("Ns.foo")


def test_render_blueprint_summary_markdown_and_html() -> None:
    """Blueprint JSON grouping, Markdown PR comment, and HTML dashboard render P2 metadata."""
    cone = ReviewConeSummary(
        root_decl="bad_thm",
        total_project_decls=50,
        total_project_defs=10,
        pruned_theorem_count=39,
        review_cone_nodes=3,
        compression_ratio=0.94,
        key_local_defs=[
            ReviewConeDef(name="Continuous", kind="def", file="Defs.lean", depth=1, shadows_standard=True),
            ReviewConeDef(name="HelperSpec", kind="structure", file="Defs.lean", depth=2, shadows_standard=False),
        ],
    )
    res_fail = DeclAuditResult(
        decl_name="bad_thm",
        file_path="Main.lean",
        lifecycle_stage="post-proof",
        fingerprint="sha256:aaaa",
        pretty_type="∀ n : Nat, n < 0 → False",
        blueprint_node_id="thm:bad",
        review_cone=cone,
        findings=[
            Finding(
                rule_id="LSG201",
                layer="L2-probe",
                severity=Severity.CRITICAL,
                sci_dimension=SCIDimension.CONSTRAINT,
                sci_category="C-ContradictoryPremises",
                title="Contradictory premises",
                detail="Vacuously true.",
                machine_verified=True,
            )
        ],
    )
    res_unmapped = DeclAuditResult(
        decl_name="unmapped_ok",
        file_path="Main.lean",
        lifecycle_stage="post-proof",
        fingerprint="sha256:bbbb",
        pretty_type="1 + 1 = 2",
    )
    report = AuditReport(target="Main.lean", results=[res_fail, res_unmapped])
    bp_nodes = [
        BlueprintNode(
            node_id="thm:bad",
            title="Bad Theorem",
            informal_text="Should hold",
            lean_decls=("bad_thm",),
            uses=("def:core",),
            source="verso-blueprint:vbp",
        ),
        BlueprintNode(
            node_id="thm:todo",
            title="Pending Theorem",
            informal_text="Not yet audited",
            lean_decls=("todo_thm",),
            source="verso-blueprint:vbp",
        ),
    ]

    bp_json = json.loads(render_blueprint_summary(report, blueprint_nodes=bp_nodes))
    assert bp_json["total_nodes"] == 2
    assert bp_json["audited_nodes"] == 1
    assert bp_json["failing_nodes"] == 1
    by_id = {n["node_id"]: n for n in bp_json["nodes"]}
    assert by_id["thm:bad"]["status"] == "FAIL"
    assert by_id["thm:bad"]["max_severity"] == "critical"
    assert by_id["thm:todo"]["status"] == "UNAUDITED"
    assert len(bp_json["unmapped_declarations"]) == 1
    assert bp_json["unmapped_declarations"][0]["decl_name"] == "unmapped_ok"

    md = render_markdown(report)
    assert "Semantic Review Cone (Lean Compass)" in md
    assert "`3/50` nodes (`-94.0%` pruned" in md
    assert "`[SHADOWS STD]`" in md
    assert "Blueprint Node**: `thm:bad`" in md

    html_doc = render_html(report)
    assert "BP: thm:bad" in html_doc
    assert "Cone 3/50 (-94%)" in html_doc
    assert "SHADOWS STD" in html_doc


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_live_audit_and_cli_blueprint_out(tmp_path: Path) -> None:
    """Live Lean 4 audit wires blueprint_node_id, review_cone, and `--blueprint-out` end-to-end."""
    bp_dir = tmp_path / "blueprint"
    bp_dir.mkdir()
    (bp_dir / "blueprint-html-cache.json").write_text(
        json.dumps(
            {
                "nodes": [
                    {
                        "id": "thm:vacuous_demo",
                        "title": "Vacuous Demo",
                        "lean": ["vacuous_demo"],
                        "text": "Every natural number satisfies something.",
                    }
                ]
            }
        ),
        encoding="utf-8",
    )
    lean_file = tmp_path / "Sample.lean"
    lean_file.write_text(
        """
abbrev MyGuard (n : Nat) : Prop := n > 10 ∧ n < 5

theorem helper_one (x : Nat) : x = x := rfl
theorem helper_two (x : Nat) : x + 0 = x := Nat.add_zero x

theorem vacuous_demo (n : Nat) (h : MyGuard n) : n = 999 := by
  omega
""".strip()
        + "\n",
        encoding="utf-8",
    )

    report = audit_file(lean_file, AuditConfig(run_probes=True, run_llm=False))
    by_name = {r.decl_name: r for r in report.results}
    res = by_name["vacuous_demo"]
    assert res.blueprint_node_id == "thm:vacuous_demo"
    assert res.spec_source == "blueprint:blueprint-html-cache.json"
    assert res.review_cone is not None
    assert res.review_cone.pruned_theorem_count == 2
    assert any(d.name == "MyGuard" for d in res.review_cone.key_local_defs)
    assert any(f.rule_id == "LSG201" for f in res.findings)

    bp_out = tmp_path / "out" / "blueprint_summary.json"
    runner = CliRunner()
    cli_res = runner.invoke(
        app,
        [
            "audit",
            str(lean_file),
            "--decl",
            "vacuous_demo",
            "--blueprint-out",
            str(bp_out),
            "--quiet",
        ],
    )
    assert cli_res.exit_code == 0, cli_res.output
    data = json.loads(bp_out.read_text(encoding="utf-8"))
    assert data["audited_nodes"] == 1
    assert data["failing_nodes"] == 1
    assert data["nodes"][0]["node_id"] == "thm:vacuous_demo"
    assert data["nodes"][0]["status"] == "FAIL"
