"""Comprehensive tests for C1 unified explicit target & paper reference resolution."""

from __future__ import annotations

import json
from pathlib import Path
from unittest.mock import patch

import pytest

from lean_faith import mcp_server
from lean_faith.audit_result import (
    CompletenessStatus,
    TargetResolutionStatus,
    canonical_digest,
    make_declaration_ref,
)
from lean_faith.bench import (
    _evaluate_external_benchmark_item,
    _resolve_decl_lean_file,
    _resolve_decl_via_ir,
    run_mixed_benchmark,
    run_seed_benchmark,
)
from lean_faith.coverage import audit_paper_coverage
from lean_faith.dep_slicer import DeclBlock, extract_review_cone_from_blocks
from lean_faith.ecosystem import GateExecResult
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DeclIR,
    ExcludedConstIR,
    Finding,
    ProbeOutput,
    SCIDimension,
    Severity,
)
from lean_faith.joint_roots import JointRootRawRecord, _audit_joint_roots
from lean_faith.lean_runner import extract_file_ir
from lean_faith.pipeline import (
    AuditConfig,
    AuditRequest,
    _attach_external_gates,
    _run_external_gates_v2,
    audit_file,
    audit_path,
    audit_v2_with_v1,
)
from lean_faith.report import render_blueprint_summary
from lean_faith.spec_resolver import BlueprintNode, resolve_spec_with_blueprint
from lean_faith.target_resolution import (
    INCOMPLETE_BATCH_SCOPE,
    UNSUPPORTED_CROSS_FILE,
    build_member_identity_map,
    build_target_index_from_probes,
    extract_member_identities_for_joint,
    resolve_joint_targets,
    resolve_member_id_from_targets,
    resolve_targets,
)

CLEAN = "theorem target (n : Nat) : n < n+1 := by omega\n"
VAC = "theorem demo (n : Nat) (h : n > 10) (k : n < 5) : n = 42 := by omega\n"


@pytest.fixture
def source(tmp_path: Path) -> Path:
    p = tmp_path / "Test.lean"
    p.write_text(CLEAN, encoding="utf-8")
    return p


def _sample(tmp_path: Path, name: str = "demo") -> Path:
    p = tmp_path / "one.json"
    p.write_text(
        json.dumps(
            [
                dict(
                    id="p",
                    label="misformalized",
                    informal_spec="bounds",
                    decl_root=name,
                    formal_code=VAC,
                )
            ]
        ),
        encoding="utf-8",
    )
    return p


def _make_probe(decls: list[str], *, excluded: list[str] | None = None) -> ProbeOutput:
    return ProbeOutput(
        ok=True,
        leanVersion="4.24.0",
        declarations=[
            DeclIR(declName=n, kind="theorem", prettyType="∀ n : Nat, n < n + 1")
            for n in decls
        ],
        excludedConstants=[
            ExcludedConstIR(name=n, kind="theorem", reason="excluded_by_policy")
            for n in (excluded or [])
        ],
    )


# ---------------------------------------------------------------------------
# Migrated review reproduction tests (bf8f641)
# ---------------------------------------------------------------------------


def test_roots(source: Path) -> None:
    r = audit_file(source, AuditConfig(roots=["target", "Missing"], strict=True))
    assert r.errors
    assert any("Missing" in e for e in r.errors)
    assert r.results and r.results[0].joint_roots == ["target"]


def test_directory_roots(source: Path) -> None:
    r = audit_path(source.parent, AuditConfig(roots=["Missing"], strict=True))
    assert r.errors
    assert any("Missing" in e for e in r.errors)


def test_missing_target(tmp_path: Path) -> None:
    _, rows = run_mixed_benchmark(
        _sample(tmp_path, "Missing"),
        total_limit=1,
        ablation="kernel",
    )
    assert "error" in rows[0] and "outcome" not in rows[0]


@pytest.mark.parametrize("ref", ["A.ltSucc", "B.ltSucc,B.missing"])
def test_coverage(source: Path, ref: str) -> None:
    source.write_text(CLEAN.replace("target", "B.ltSucc"), encoding="utf-8")
    p = source.parent / "paper.tex"
    p.write_text("\\begin{theorem}\\lean{" + ref + "} text\\end{theorem}", encoding="utf-8")
    r = audit_paper_coverage(source, p, run_probes=True)
    assert r.items[0].state != "Formalized"
    if ref == "A.ltSucc":
        assert r.items[0].state == "Blueprint only"
        assert "A.ltSucc" in r.items[0].missing_refs
        assert "A.ltSucc" in (r.items[0].next_action or "")
    else:
        assert r.items[0].state == "Partial"
        assert "B.missing" in r.items[0].missing_refs
        assert "B.missing" in (r.items[0].next_action or "")


# ---------------------------------------------------------------------------
# Core target_resolution unit tests
# ---------------------------------------------------------------------------


def test_qualified_exact_and_short_ambiguity(tmp_path: Path) -> None:
    f = tmp_path / "Both.lean"
    f.write_text("-- stub\n", encoding="utf-8")
    idx = build_target_index_from_probes(
        tmp_path,
        {f: _make_probe(["A.ltSucc", "B.ltSucc", "Unique.onlyOne"], excluded=["Secret.hidden"])},
    )

    # Exact qualified match
    res, refs = resolve_targets(["A.ltSucc"], idx)
    assert res[0].status == TargetResolutionStatus.RESOLVED
    assert refs[0].full_name == "A.ltSucc"

    # Deleting A must never borrow B
    idx_no_a = build_target_index_from_probes(tmp_path, {f: _make_probe(["B.ltSucc"])})
    res_miss, refs_miss = resolve_targets(["A.ltSucc"], idx_no_a)
    assert res_miss[0].status == TargetResolutionStatus.MISSING
    assert refs_miss == []

    # Short name ambiguity fails closed
    res_amb, refs_amb = resolve_targets(["ltSucc"], idx)
    assert res_amb[0].status == TargetResolutionStatus.AMBIGUOUS
    assert len(res_amb[0].candidate_ids) == 2
    assert refs_amb == []

    # Unambiguous short name resolves
    res_u, refs_u = resolve_targets(["onlyOne"], idx)
    assert res_u[0].status == TargetResolutionStatus.RESOLVED
    assert refs_u[0].full_name == "Unique.onlyOne"

    # Excluded target reports EXCLUDED
    res_ex, refs_ex = resolve_targets(["Secret.hidden"], idx)
    assert res_ex[0].status == TargetResolutionStatus.EXCLUDED
    assert refs_ex == []


def test_duplicate_roots_preserved_and_deduplicated(tmp_path: Path) -> None:
    f = tmp_path / "Dup.lean"
    f.write_text("-- stub\n", encoding="utf-8")
    idx = build_target_index_from_probes(tmp_path, {f: _make_probe(["A.foo", "A.bar"])})
    jres = resolve_joint_targets(["A.foo", "A.foo", "A.bar"], idx)
    assert len(jres.resolutions) == 3
    assert all(r.status == TargetResolutionStatus.RESOLVED for r in jres.resolutions)
    assert [m.full_name for m in jres.members] == ["A.foo", "A.bar"]
    assert jres.joint_target is not None
    assert len(jres.joint_target.request_ids) == 3
    assert len(jres.joint_target.member_ids) == 2


def test_cross_file_joint_roots_and_order_invariance(tmp_path: Path) -> None:
    f1 = tmp_path / "File1.lean"
    f2 = tmp_path / "File2.lean"
    f1.write_text("theorem a1 : True := trivial\n", encoding="utf-8")
    f2.write_text("theorem b1 : True := trivial\n", encoding="utf-8")
    p1 = _make_probe(["a1"])
    p2 = _make_probe(["b1"])

    idx_12 = build_target_index_from_probes(tmp_path, {f1: p1, f2: p2})
    idx_21 = build_target_index_from_probes(tmp_path, {f2: p2, f1: p1})

    assert [e.target.target_id for e in idx_12.entries] == [e.target.target_id for e in idx_21.entries]
    assert [e.target.stable_key for e in idx_12.entries] == [e.target.stable_key for e in idx_21.entries]

    jres = resolve_joint_targets(["a1", "b1"], idx_12)
    assert jres.cross_file is True
    assert jres.error_code == UNSUPPORTED_CROSS_FILE
    assert jres.joint_target is None
    assert all(r.status == TargetResolutionStatus.ERROR for r in jres.resolutions)


def test_b3_member_identity_handoff(tmp_path: Path) -> None:
    f = tmp_path / "Joint.lean"
    f.write_text("-- stub\n", encoding="utf-8")
    probe = _make_probe(["A.one", "A.two"])
    idx = build_target_index_from_probes(tmp_path, {f: probe})
    jres = resolve_joint_targets(["A.one", "A.two"], idx)
    assert jres.joint_target is not None

    imap = build_member_identity_map(jres.members)
    ordered = extract_member_identities_for_joint(jres.joint_target, jres.members)
    assert [x.member_id for x in ordered] == list(jres.joint_target.member_ids)
    assert set(imap.keys()) == {m.target_id for m in jres.members}

    m0 = jres.members[0]
    assert resolve_member_id_from_targets(m0.target_id, [*jres.members, jres.joint_target]) == m0.target_id
    assert resolve_member_id_from_targets(m0.stable_key, jres.members) == m0.target_id
    assert resolve_member_id_from_targets("A.one", jres.members, snapshot=m0.snapshot) == m0.target_id
    # Never resolves joint pseudo-declaration
    assert resolve_member_id_from_targets(jres.joint_target.target_id, [jres.joint_target]) is None

    collector: list[JointRootRawRecord] = []
    from lean_faith.config import ProjectConfig

    _audit_joint_roots(
        f,
        probe,
        ["A.one", "A.two"],
        AuditConfig(run_probes=False, run_llm=False),
        ProjectConfig(),
        v2_collector=collector,
    )
    assert collector
    jr = collector[0]
    assert jr.member_id_by_name["A.one"] == m0.target_id
    assert jr.stable_key_by_id[m0.target_id] == m0.stable_key
    assert jr.snapshot_by_id[m0.target_id] == m0.snapshot
    assert jr.member_identity_map[m0.target_id].full_name == "A.one"


# ---------------------------------------------------------------------------
# Spec resolver, Blueprint summary, and Dep slicer tests
# ---------------------------------------------------------------------------


def test_blueprint_and_markdown_strict_matching(tmp_path: Path) -> None:
    node = BlueprintNode(node_id="thm:a", title="thm:a", informal_text="spec A", lean_decls=["A.ltSucc"])
    assert node.matches_decl("A.ltSucc", scope_decls=["A.ltSucc", "B.ltSucc"]) is True
    assert node.matches_decl("B.ltSucc", scope_decls=["A.ltSucc", "B.ltSucc"]) is False

    # Explicit blueprint tex with non-matching node must return None (not whole file)
    bp = tmp_path / "blueprint.tex"
    bp.write_text("\\begin{theorem}\\label{thm:a}\\lean{A.ltSucc}Only A\\end{theorem}\n", encoding="utf-8")
    lean_f = tmp_path / "Main.lean"
    lean_f.write_text("theorem B.ltSucc : True := trivial\n", encoding="utf-8")
    d = DeclIR(declName="B.ltSucc", kind="theorem", prettyType="True")
    spec_text, spec_src, bp_id = resolve_spec_with_blueprint(
        decl=d,
        file_path=lean_f,
        explicit_spec_path=bp,
        scope_decls=["B.ltSucc"],
    )
    assert spec_text is None and spec_src is None and bp_id is None

    # Explicit markdown spec must not match B.ltSucc when heading names A.ltSucc
    md = tmp_path / "spec.md"
    md.write_text("## A.ltSucc\nSpec for A only.\n", encoding="utf-8")
    spec_text_md, _, _ = resolve_spec_with_blueprint(
        decl=d,
        file_path=lean_f,
        explicit_spec_path=md,
        scope_decls=["B.ltSucc"],
    )
    assert spec_text_md is None

    # render_blueprint_summary must not guess node bindings when blueprint_node_id is None
    rep = AuditReport(
        target=str(lean_f),
        results=[
            DeclAuditResult(
                decl_name="B.ltSucc",
                file_path=str(lean_f),
                lifecycle_stage="post-proof",
                fingerprint="fp1",
                pretty_type="True",
                blueprint_node_id=None,
            )
        ],
    )
    bp_out = json.loads(render_blueprint_summary(rep, [node]))
    assert bp_out["audited_nodes"] == 0
    assert bp_out["nodes"][0]["status"] == "UNAUDITED"
    assert bp_out["nodes"][0]["declarations"] == []
    assert [u["decl_name"] for u in bp_out["unmapped_declarations"]] == ["B.ltSucc"]


def test_dep_slicer_no_suffix_or_hits2_guessing() -> None:
    blocks = [
        DeclBlock(
            full_name="A.ltSucc",
            short_name="ltSucc",
            kind="theorem",
            file_rel="A.lean",
            module_name="A",
            context_header="",
            code="theorem A.ltSucc : True := trivial",
        ),
        DeclBlock(
            full_name="B.ltSucc",
            short_name="ltSucc",
            kind="theorem",
            file_rel="B.lean",
            module_name="B",
            context_header="",
            code="theorem B.ltSucc : True := trivial",
        ),
    ]
    # Ambiguous short root must not return hits[:2]
    _, summary_amb = extract_review_cone_from_blocks(blocks, "ltSucc")
    assert summary_amb is None

    # Qualified request only keeps exact match
    _, summary_exact = extract_review_cone_from_blocks(blocks, "A.ltSucc")
    assert summary_exact.root_decl == "A.ltSucc"

    # Explicit resolved_targets overrides name lookup
    ref_b = make_declaration_ref(
        project="p",
        path="B.lean",
        snapshot=canonical_digest("B.lean", namespace="snap"),
        full_name="B.ltSucc",
    )
    _, summary_ref = extract_review_cone_from_blocks(blocks, "A.ltSucc", resolved_targets=[ref_b])
    assert summary_ref.root_decl == "B.ltSucc"


# ---------------------------------------------------------------------------
# MCP & External gates & V2 directory/file resolution tests
# ---------------------------------------------------------------------------


def test_mcp_rejects_missing_and_ambiguous_targets(tmp_path: Path) -> None:
    f = tmp_path / "Both.lean"
    f.write_text(
        "namespace A\ntheorem ltSucc (n : Nat) : n < n + 1 := by omega\nend A\n"
        "namespace B\ntheorem ltSucc (n : Nat) : n < n + 1 := by omega\nend B\n",
        encoding="utf-8",
    )
    with patch.object(
        mcp_server,
        "extract_file_ir",
        return_value=_make_probe(["A.ltSucc", "B.ltSucc"]),
    ):
        srv = mcp_server.build_mcp_server()
        check_vac_fn = srv._tool_manager._tools["check_vacuity_and_negation"].fn
        slice_fn = srv._tool_manager._tools["extract_spec_slice"].fn
        amb_out = json.loads(check_vac_fn(str(f), "ltSucc"))
        assert "error" in amb_out
        assert amb_out["resolution"]["status"] == "ambiguous"

        miss_out = json.loads(slice_fn(str(f), "C.ltSucc"))
        assert "error" in miss_out
        assert miss_out["resolution"]["status"] == "missing"

        ok_out = json.loads(slice_fn(str(f), "A.ltSucc"))
        assert ok_out["decl_name"] == "A.ltSucc"
        assert ok_out["target_id"]
        assert ok_out["stable_key"]
        assert ok_out["snapshot"]


def test_external_gates_leave_ambiguous_unattributed(tmp_path: Path) -> None:
    f = tmp_path / "Both.lean"
    f.write_text("-- stub\n", encoding="utf-8")
    r_a = DeclAuditResult(
        decl_name="A.ltSucc",
        file_path=str(f),
        lifecycle_stage="post-proof",
        fingerprint="fp_a",
        pretty_type="True",
    )
    r_b = DeclAuditResult(
        decl_name="B.ltSucc",
        file_path=str(f),
        lifecycle_stage="post-proof",
        fingerprint="fp_b",
        pretty_type="True",
    )
    finding = Finding(
        rule_id="EXT001",
        layer="L1-static",
        severity=Severity.HIGH,
        sci_dimension=SCIDimension.HYGIENE,
        sci_category="H-External",
        title="external issue",
        detail="detail",
        evidence="ltSucc",
    )

    # v1 path
    rep = AuditReport(target=str(f), results=[r_a.model_copy(deep=True), r_b.model_copy(deep=True)])
    with patch(
        "lean_faith.pipeline.run_axiom_audit_gate",
        return_value=([("ltSucc", finding)], "axiom-audit"),
    ):
        _attach_external_gates(rep, f, AuditConfig(with_axiom_audit=True))
    assert rep.results[0].findings == []
    assert rep.results[1].findings == []
    assert any("ltSucc" in e and "ambiguous" in e.lower() for e in rep.errors)

    # v2 path
    snap = canonical_digest("Both.lean", namespace="snap")
    t_a = make_declaration_ref(project=tmp_path.name, path="Both.lean", snapshot=snap, full_name="A.ltSucc")
    t_b = make_declaration_ref(project=tmp_path.name, path="Both.lean", snapshot=snap, full_name="B.ltSucc")
    rep_v2 = AuditReport(target=str(f), results=[r_a.model_copy(deep=True), r_b.model_copy(deep=True)])
    fake_exec = GateExecResult(
        tool="axiom-audit",
        exit_code=1,
        payload=json.dumps({"declarations": [{"name": "ltSucc", "axioms": ["badAx"]}]}),
        stderr="",
        note="axiom-audit",
    )
    with patch("lean_faith.pipeline.run_axiom_audit_gate_result", return_value=fake_exec):
        _run_external_gates_v2(
            report=rep_v2,
            target_path=f,
            cfg=AuditConfig(with_axiom_audit=True),
            scope_target_ids=[t_a.target_id, t_b.target_id],
            all_targets=[t_a, t_b],
        )
    assert rep_v2.results[0].findings == []
    assert rep_v2.results[1].findings == []
    assert any("ltSucc" in e for e in rep_v2.errors)


def test_audit_v2_cross_file_and_single_decl_resolution(tmp_path: Path) -> None:
    f1 = tmp_path / "One.lean"
    f2 = tmp_path / "Two.lean"
    f1.write_text("theorem a1 : True := trivial\n", encoding="utf-8")
    f2.write_text("theorem b1 : True := trivial\n", encoding="utf-8")

    p1 = _make_probe(["a1"])
    p2 = _make_probe(["b1"])
    with patch(
        "lean_faith.pipeline.extract_files_batch",
        return_value={f1.resolve(): p1, f2.resolve(): p2},
    ):
        v2, v1 = audit_v2_with_v1(
            AuditRequest(
                target=tmp_path,
                mode="dir",
                config=AuditConfig(roots=["a1", "b1"], run_probes=False, strict=True),
            )
        )
    assert v1.errors and any(UNSUPPORTED_CROSS_FILE in e for e in v1.errors)
    assert v2.decision.exit_code != 0
    assert any(r.status == TargetResolutionStatus.ERROR for r in v2.requested_targets)

    # Single-file ambiguous --decl
    with patch(
        "lean_faith.pipeline.extract_file_ir",
        return_value=_make_probe(["A.ltSucc", "B.ltSucc"]),
    ):
        v2_amb, v1_amb = audit_v2_with_v1(
            AuditRequest(
                target=f1,
                mode="file",
                config=AuditConfig(decl_name="ltSucc", run_probes=False, strict=True),
            )
        )
    assert v1_amb.errors and any("ambiguous" in e.lower() for e in v1_amb.errors)
    assert v2_amb.requested_targets[0].status == TargetResolutionStatus.AMBIGUOUS
    assert v2_amb.decision.exit_code != 0


# ---------------------------------------------------------------------------
# Benchmark target selection tests
# ---------------------------------------------------------------------------


def test_bench_ambiguous_and_missing_across_ablations(tmp_path: Path) -> None:
    d = tmp_path / "proj"
    d.mkdir()
    (d / "A.lean").write_text("namespace A\ntheorem ltSucc : True := trivial\nend A\n", encoding="utf-8")
    (d / "B.lean").write_text("namespace B\ntheorem ltSucc : True := trivial\nend B\n", encoding="utf-8")

    path, status, msg = _resolve_decl_lean_file(d, "ltSucc")
    assert path is None and status == "ambiguous" and msg

    path_exact, status_exact, _ = _resolve_decl_lean_file(d, "A.ltSucc")
    assert path_exact == d / "A.lean" and status_exact is None

    for abl in ("static", "kernel", "llm"):
        rec = _evaluate_external_benchmark_item(
            item={"id": "x", "label": "aligned"},
            ablation=abl,
            flag_threshold=Severity.HIGH,
            root_decl="ltSucc",
            informal_spec="spec",
            formal_code="",
            formal_sliced="",
            err_cat="aligned",
            fallback_file_path=d / "A.lean",
            formal_dir=d,
        )
        assert "error" in rec and "outcome" not in rec
        assert rec["target_status"] == "ambiguous"

    # Seed benchmark ambiguous target fails closed with no outcome
    seed_dir = tmp_path / "seed"
    seed_dir.mkdir()
    lean_f = seed_dir / "Case.lean"
    lean_f.write_text("-- stub\n", encoding="utf-8")
    manifest = seed_dir / "manifest.json"
    manifest.write_text(
        json.dumps([{"id": "s1", "file": "Case.lean", "decl": "ltSucc", "label": "aligned"}]),
        encoding="utf-8",
    )
    with patch(
        "lean_faith.bench.extract_files_batch",
        return_value={lean_f.resolve(): _make_probe(["A.ltSucc", "B.ltSucc"])},
    ):
        metrics, details = run_seed_benchmark(seed_dir, ablation="static")
    assert metrics.errors == 1
    assert details[0]["target_status"] == "ambiguous"
    assert "outcome" not in details[0]

# ---------------------------------------------------------------------------
# Acceptance-fix real-Lean regression tests (Groups 1-4)
# ---------------------------------------------------------------------------


def _make_alpha_beta_dir(tmp_path: Path) -> Path:
    d = tmp_path / "ab_proj"
    d.mkdir()
    (d / "Alpha.lean").write_text(
        "namespace A\ntheorem dup : True := trivial\ntheorem good : True := trivial\nend A\n",
        encoding="utf-8",
    )
    (d / "Beta.lean").write_text(
        "namespace B\ntheorem dup : True := trivial\nend B\n",
        encoding="utf-8",
    )
    return d


def _make_merged_ab_file(tmp_path: Path) -> Path:
    f = tmp_path / "Merged.lean"
    f.write_text(
        "namespace A\n"
        "theorem dup : True := trivial\n"
        "theorem good : True := trivial\n"
        "end A\n\n"
        "namespace B\n"
        "theorem dup : True := trivial\n"
        "end B\n",
        encoding="utf-8",
    )
    return f


def _assert_no_contract_errors(v2) -> None:
    contract_errs = [e for e in v2.errors if e.code.startswith("contract:")]
    assert not contract_errs, f"unexpected contract errors: {contract_errs}"


def test_group1_joint_roots_candidate_retention_real_lean(tmp_path: Path) -> None:
    from lean_faith.audit_result import CompletenessStatus, TargetKind

    merged = _make_merged_ab_file(tmp_path)
    proj_dir = _make_alpha_beta_dir(tmp_path)

    # Single file & directory partial ambiguity: roots=['A.good', 'dup']
    for target in (merged, proj_dir):
        v2, _ = audit_v2_with_v1(
            AuditRequest(
                target=target,
                config=AuditConfig(roots=["A.good", "dup"], run_probes=False, run_llm=False),
            )
        )
        _assert_no_contract_errors(v2)
        assert v2.decision.completeness == CompletenessStatus.INCOMPLETE
        t_by_id = {t.target_id: t for t in v2.targets}
        r0, r1 = v2.requested_targets
        assert r0.status == TargetResolutionStatus.RESOLVED
        assert r1.status == TargetResolutionStatus.AMBIGUOUS
        assert len(r1.candidate_ids) == 2
        for cid in r1.candidate_ids:
            assert cid in t_by_id
            assert all(res.target_id != cid for res in v2.results)
            assert all(cid not in chk.target_ids for chk in v2.checks)
        joint_targets = [t for t in v2.targets if t.kind == TargetKind.JOINT]
        assert len(joint_targets) == 1
        assert joint_targets[0].snapshot_complete is False
        assert joint_targets[0].member_ids == r0.matched_ids

    # Single file & directory all ambiguous: roots=['dup'] -> FATAL, no fake joint target
    for target in (merged, proj_dir):
        v2_all_amb, _ = audit_v2_with_v1(
            AuditRequest(
                target=target,
                config=AuditConfig(roots=["dup"], run_probes=False, run_llm=False),
            )
        )
        _assert_no_contract_errors(v2_all_amb)
        assert v2_all_amb.decision.completeness == CompletenessStatus.FATAL
        assert not any(t.kind == TargetKind.JOINT for t in v2_all_amb.targets)
        assert v2_all_amb.requested_targets[0].status == TargetResolutionStatus.AMBIGUOUS
        assert len(v2_all_amb.requested_targets[0].candidate_ids) == 2
        t_ids = {t.target_id for t in v2_all_amb.targets}
        assert set(v2_all_amb.requested_targets[0].candidate_ids).issubset(t_ids)
        assert any(e.code == "ambiguous_joint_root" for e in v2_all_amb.errors)

    # All missing: roots=['Ghost.good'] -> FATAL, no fake joint target
    v2_miss, _ = audit_v2_with_v1(
        AuditRequest(
            target=merged,
            config=AuditConfig(roots=["Ghost.good"], run_probes=False, run_llm=False),
        )
    )
    _assert_no_contract_errors(v2_miss)
    assert v2_miss.decision.completeness == CompletenessStatus.FATAL
    assert not any(t.kind == TargetKind.JOINT for t in v2_miss.targets)

    # Duplicate + out-of-order + ambiguous + missing on single file
    v2_mix, _ = audit_v2_with_v1(
        AuditRequest(
            target=merged,
            config=AuditConfig(
                roots=["B.dup", "A.good", "dup", "B.dup", "Ghost.good"],
                run_probes=False,
                run_llm=False,
            ),
        )
    )
    _assert_no_contract_errors(v2_mix)
    assert v2_mix.decision.completeness == CompletenessStatus.INCOMPLETE
    assert [r.requested_name for r in v2_mix.requested_targets] == [
        "B.dup",
        "A.good",
        "dup",
        "B.dup",
        "Ghost.good",
    ]
    t_by_id = {t.target_id: t for t in v2_mix.targets}
    joint_t = next(t for t in v2_mix.targets if t.kind == TargetKind.JOINT)
    assert [t_by_id[mid].full_name for mid in joint_t.member_ids] == ["B.dup", "A.good"]
    assert all(cid in t_by_id for r in v2_mix.requested_targets for cid in r.candidate_ids)

    # Excluded file in directory roots (partial and all-excluded)
    excl_dir = tmp_path / "ab_excl"
    excl_dir.mkdir()
    (excl_dir / "Alpha.lean").write_text(
        "namespace A\ntheorem good : True := trivial\nend A\n",
        encoding="utf-8",
    )
    (excl_dir / "Secret.lean").write_text(
        "namespace Excl\ntheorem secret : True := trivial\nend Excl\n",
        encoding="utf-8",
    )
    (excl_dir / "lean-faith.toml").write_text(
        '[paths]\nexclude = ["Secret.lean"]\n',
        encoding="utf-8",
    )
    v2_excl_part, _ = audit_v2_with_v1(
        AuditRequest(
            target=excl_dir,
            config=AuditConfig(roots=["A.good", "Secret.lean"], run_probes=False, run_llm=False),
        )
    )
    _assert_no_contract_errors(v2_excl_part)
    assert v2_excl_part.decision.completeness == CompletenessStatus.INCOMPLETE

    # Member identity map matches executed v2.targets declaration IDs
    from lean_faith.config import ProjectConfig
    from lean_faith.lean_runner import extract_file_ir

    probe = extract_file_ir(merged, decl_name=None, timeout_s=120.0)
    jr_list: list[JointRootRawRecord] = []
    _audit_joint_roots(
        merged,
        probe,
        ["B.dup", "A.good", "dup"],
        AuditConfig(roots=["B.dup", "A.good", "dup"], run_probes=False, run_llm=False),
        ProjectConfig(),
        v2_collector=jr_list,
    )
    assert jr_list
    jr = jr_list[0]
    assert {m.full_name for m in jr.member_identity_map.values()} == {"B.dup", "A.good"}
    assert set(jr.member_identity_map.keys()) == {m.target_id for m in jr.member_targets}
    assert {c.full_name for c in jr.candidate_targets} == {"A.dup"}
    assert set(jr.member_identity_map.keys()).isdisjoint({c.target_id for c in jr.candidate_targets})


def test_group2_directory_single_decl_and_cli_real_lean(tmp_path: Path) -> None:
    from typer.testing import CliRunner

    from lean_faith.audit_result import CompletenessStatus
    from lean_faith.cli import app

    proj = _make_alpha_beta_dir(tmp_path)

    # Ambiguous directory --decl: never executes
    v1_amb = audit_path(proj, AuditConfig(decl_name="dup", run_probes=False, run_llm=False))
    assert not v1_amb.results
    assert any("ambiguous" in e.lower() for e in v1_amb.errors)

    v2_amb, _ = audit_v2_with_v1(
        AuditRequest(target=proj, config=AuditConfig(decl_name="dup", run_probes=False, run_llm=False))
    )
    _assert_no_contract_errors(v2_amb)
    assert v2_amb.decision.completeness == CompletenessStatus.FATAL
    assert v2_amb.requested_targets[0].status == TargetResolutionStatus.AMBIGUOUS
    assert len(v2_amb.requested_targets[0].candidate_ids) == 2
    assert set(v2_amb.requested_targets[0].candidate_ids).issubset({t.target_id for t in v2_amb.targets})
    assert not v2_amb.results
    assert not any(e.code == "empty_target" for e in v2_amb.errors)
    assert any(e.code == "ambiguous_declaration" for e in v2_amb.errors)

    # Exact unique directory --decl: requested_targets populated
    v2_ok, v1_ok = audit_v2_with_v1(
        AuditRequest(target=proj, config=AuditConfig(decl_name="A.good", run_probes=False, run_llm=False))
    )
    _assert_no_contract_errors(v2_ok)
    assert v2_ok.decision.exit_code == 0
    assert [r.decl_name for r in v1_ok.results] == ["A.good"]
    assert len(v2_ok.requested_targets) == 1
    assert v2_ok.requested_targets[0].status == TargetResolutionStatus.RESOLVED
    assert v2_ok.requested_targets[0].matched_ids == [t.target_id for t in v2_ok.targets if t.full_name == "A.good"]

    # Missing directory --decl: missing_declaration, NOT empty_target
    v2_miss, v1_miss = audit_v2_with_v1(
        AuditRequest(target=proj, config=AuditConfig(decl_name="Ghost.good", run_probes=False, run_llm=False))
    )
    _assert_no_contract_errors(v2_miss)
    assert v2_miss.decision.completeness == CompletenessStatus.FATAL
    assert v2_miss.requested_targets[0].status == TargetResolutionStatus.MISSING
    assert not any(e.code == "empty_target" for e in v2_miss.errors)
    assert any(e.code == "missing_declaration" for e in v2_miss.errors)
    assert not v1_miss.results

    # Real CLI --decl invocation
    runner = CliRunner()
    out_amb = tmp_path / "cli_amb.json"
    res_amb = runner.invoke(
        app,
        ["audit", str(proj), "--decl", "dup", "--no-probes", "--no-llm", "--quiet", "--json-out", str(out_amb)],
    )
    assert res_amb.exit_code != 0
    data_amb = json.loads(out_amb.read_text(encoding="utf-8"))
    assert not data_amb["results"]
    assert any("ambiguous" in e.lower() for e in data_amb["errors"])

    out_ok = tmp_path / "cli_ok.json"
    res_ok = runner.invoke(
        app,
        ["audit", str(proj), "--decl", "A.good", "--no-probes", "--no-llm", "--quiet", "--json-out", str(out_ok)],
    )
    assert res_ok.exit_code == 0
    data_ok = json.loads(out_ok.read_text(encoding="utf-8"))
    assert [r["decl_name"] for r in data_ok["results"]] == ["A.good"]

    out_miss = tmp_path / "cli_miss.json"
    res_miss = runner.invoke(
        app,
        ["audit", str(proj), "--decl", "Ghost.good", "--no-probes", "--no-llm", "--quiet", "--json-out", str(out_miss)],
    )
    assert res_miss.exit_code != 0
    data_miss = json.loads(out_miss.read_text(encoding="utf-8"))
    assert not data_miss["results"]
    assert any("missing" in e.lower() for e in data_miss["errors"])
    assert not any("no target declarations" in e.lower() for e in data_miss["errors"])


def test_group3_spec_resolver_scope_preservation_real_lean(tmp_path: Path) -> None:
    from lean_faith.ir import LLMVerdict

    merged = _make_merged_ab_file(tmp_path)
    proj = _make_alpha_beta_dir(tmp_path)

    # Pure-lowercase ambiguous heading `## dup`
    spec_md = tmp_path / "spec.md"
    spec_md.write_text("## dup\nUNIQUE_MARKER\n", encoding="utf-8")

    # 1. Single-file whole audit must NOT fall back to whole file
    r_all = audit_file(merged, AuditConfig(spec_path=spec_md, run_probes=False, run_llm=False))
    assert r_all.results
    assert all(res.spec_text is None and res.spec_source is None for res in r_all.results)

    # 2. Single-file --decl A.dup must preserve unfiltered scope (no false unique match!)
    seen_specs: list[str | None] = []

    def _fake_llm(*, spec_text, **_kwargs):
        seen_specs.append(spec_text)
        return LLMVerdict(ran=True, verdict="ALIGNED", model="mock"), []

    with patch("lean_faith.pipeline.run_llm_audit", side_effect=_fake_llm):
        v2_sel, v1_sel = audit_v2_with_v1(
            AuditRequest(
                target=merged,
                config=AuditConfig(
                    decl_name="A.dup",
                    spec_path=spec_md,
                    run_probes=False,
                    run_llm=True,
                    use_cache=False,
                ),
            )
        )
    _assert_no_contract_errors(v2_sel)
    assert v1_sel.results[0].spec_text is None
    assert v1_sel.results[0].spec_source is None
    assert v2_sel.results[0].spec_source is None
    assert v2_sel.results[0].spec_digest is None
    assert seen_specs == [None]

    # 3. Directory full audit and --decl A.dup must preserve global scope
    r_dir_all = audit_path(proj, AuditConfig(spec_path=spec_md, run_probes=False, run_llm=False))
    assert len(r_dir_all.results) == 3
    assert all(res.spec_text is None and res.spec_source is None for res in r_dir_all.results)

    v2_dir_sel, v1_dir_sel = audit_v2_with_v1(
        AuditRequest(
            target=proj,
            config=AuditConfig(decl_name="A.dup", spec_path=spec_md, run_probes=False, run_llm=False),
        )
    )
    _assert_no_contract_errors(v2_dir_sel)
    assert v1_dir_sel.results[0].spec_text is None
    assert v1_dir_sel.results[0].spec_source is None
    assert v2_dir_sel.results[0].spec_source is None

    # 4. Qualified heading `## A.dup` resolves ONLY A.dup
    spec_qual = tmp_path / "spec_qual.md"
    spec_qual.write_text("## A.dup\nONLY_A_MARKER\n", encoding="utf-8")
    r_qual = audit_file(merged, AuditConfig(spec_path=spec_qual, run_probes=False, run_llm=False))
    by_name = {res.decl_name: res for res in r_qual.results}
    assert by_name["A.dup"].spec_text == "ONLY_A_MARKER"
    assert by_name["A.dup"].spec_source == "spec:spec_qual.md#section"
    assert by_name["B.dup"].spec_text is None

    # 5. Blueprint LaTeX `\lean{dup}` is rejected when ambiguous in unfiltered scope
    bp_tex = tmp_path / "bp.tex"
    bp_tex.write_text("\\begin{theorem}\\lean{dup}BP_MARKER\\end{theorem}\n", encoding="utf-8")
    r_bp = audit_path(proj, AuditConfig(decl_name="A.dup", spec_path=bp_tex, run_probes=False, run_llm=False))
    assert r_bp.results[0].spec_text is None and r_bp.results[0].spec_source is None

    # 6. Generic prose spec without declaration headings still falls back to whole file
    generic_md = tmp_path / "generic.md"
    generic_md.write_text("# Overview\nFor all natural numbers, truth holds.\n", encoding="utf-8")
    r_gen = audit_file(merged, AuditConfig(decl_name="A.good", spec_path=generic_md, run_probes=False, run_llm=False))
    assert r_gen.results[0].spec_source == "spec:generic.md"
    assert "For all natural numbers" in (r_gen.results[0].spec_text or "")


def test_group4_bench_real_ir_resolution(tmp_path: Path) -> None:
    def _check_dir(d: Path) -> None:
        path_amb, status_amb, msg_amb = _resolve_decl_lean_file(d, "dup")
        assert path_amb is None and status_amb == "ambiguous" and msg_amb

        with patch("lean_faith.bench.run_llm_audit", side_effect=AssertionError("LLM must not be called")):
            for abl in ("static", "kernel", "llm"):
                rec = _evaluate_external_benchmark_item(
                    item={"id": f"amb_{abl}", "label": "aligned"},
                    ablation=abl,
                    flag_threshold=Severity.HIGH,
                    root_decl="dup",
                    informal_spec="spec",
                    formal_code="",
                    formal_sliced="",
                    err_cat="aligned",
                    fallback_file_path=d,
                    formal_dir=d,
                )
                assert rec["target_status"] == "ambiguous"
                assert "outcome" not in rec
                assert "error" in rec

    # Normal filenames with @[simp], block comment, section..end, newline before name
    d1 = tmp_path / "bench_normal"
    d1.mkdir()
    alpha_src = (
        "namespace A\n"
        "section\n"
        "/- block comment\n"
        "theorem ghost : True := trivial -/\n"
        "end\n"
        "@[simp]\n"
        "theorem\n"
        "  dup : True := trivial\n"
        "theorem good : True := trivial\n"
        "end A\n"
    )
    beta_src = "namespace B\ntheorem dup : True := trivial\nend B\n"
    (d1 / "Alpha.lean").write_text(alpha_src, encoding="utf-8")
    (d1 / "Beta.lean").write_text(beta_src, encoding="utf-8")
    _check_dir(d1)

    path_good, status_good, _ = _resolve_decl_lean_file(d1, "A.good")
    assert path_good == d1 / "Alpha.lean" and status_good is None

    rec_good = _evaluate_external_benchmark_item(
        item={"id": "good_static", "label": "aligned"},
        ablation="static",
        flag_threshold=Severity.HIGH,
        root_decl="A.good",
        informal_spec="spec",
        formal_code="",
        formal_sliced="",
        err_cat="aligned",
        fallback_file_path=d1 / "Alpha.lean",
        formal_dir=d1,
    )
    assert rec_good["execution_mode"] == "lean_static"
    assert rec_good["rules_triggered"] == ["LSG008"]
    assert rec_good["outcome"] == "FP"

    # Swapped filenames: Zzz.lean defines A.dup, Aaa.lean defines B.dup
    d2 = tmp_path / "bench_swapped"
    d2.mkdir()
    (d2 / "Zzz.lean").write_text(alpha_src, encoding="utf-8")
    (d2 / "Aaa.lean").write_text(beta_src, encoding="utf-8")
    _check_dir(d2)

    # Missing target in compilable directory fails closed with no outcome
    rec_miss = _evaluate_external_benchmark_item(
        item={"id": "miss_static", "label": "aligned"},
        ablation="static",
        flag_threshold=Severity.HIGH,
        root_decl="Ghost.good",
        informal_spec="spec",
        formal_code="",
        formal_sliced="",
        err_cat="aligned",
        fallback_file_path=d1,
        formal_dir=d1,
    )
    assert rec_miss["target_status"] == "missing"
    assert "outcome" not in rec_miss

    # Safe handling when extract_files_batch raises or omits a file key
    with patch("lean_faith.bench.extract_files_batch", side_effect=RuntimeError("boom")):
        rec_exc = _evaluate_external_benchmark_item(
            item={"id": "exc_static", "label": "aligned"},
            ablation="static",
            flag_threshold=Severity.HIGH,
            root_decl="A.good",
            informal_spec="spec",
            formal_code="",
            formal_sliced="",
            err_cat="aligned",
            fallback_file_path=d1,
            formal_dir=d1,
        )
        rec_exc_replay = _evaluate_external_benchmark_item(
            item={"id": "exc_static", "label": "aligned"},
            ablation="static",
            flag_threshold=Severity.HIGH,
            root_decl="A.good",
            informal_spec="spec",
            formal_code="",
            formal_sliced="",
            err_cat="aligned",
            fallback_file_path=d1,
            formal_dir=d1,
            retention="replay_allowed",
        )
    assert rec_exc["target_status"] == "error"
    assert "outcome" not in rec_exc
    assert rec_exc["error"] == "target_error"
    assert "boom" not in rec_exc["error"]
    assert rec_exc_replay["target_status"] == "error"
    assert "outcome" not in rec_exc_replay
    assert "boom" in rec_exc_replay["error"]

    with patch(
        "lean_faith.bench.extract_files_batch",
        return_value={(d1 / "Beta.lean").resolve(): _make_probe(["B.dup"])},
    ):
        p_partial, st_partial, msg_partial = _resolve_decl_lean_file(d1, "A.good")
    assert p_partial is None and st_partial is None and msg_partial is None

    with patch(
        "lean_faith.bench.extract_files_batch",
        return_value={(d1 / "Alpha.lean").resolve(): None, (d1 / "Beta.lean").resolve(): _make_probe(["B.dup"])},
    ):
        p_none, st_none, msg_none = _resolve_decl_lean_file(d1, "A.good")
    assert p_none is None and st_none is None and msg_none is None


@pytest.mark.parametrize(
    "case_name,expect_candidate",
    [
        ("omitted_b", True),
        ("none_b", True),
        ("failed_b", True),
        ("all_omitted", False),
        ("all_none", False),
    ],
)
def test_incomplete_batch_ir_coverage_all_three_entrypoints(
    tmp_path: Path,
    case_name: str,
    expect_candidate: bool,
) -> None:
    d = tmp_path / f"incomplete_{case_name}"
    d.mkdir()
    fa = d / "A.lean"
    fb = d / "B.lean"
    fa.write_text("namespace A\ntheorem dup : True := trivial\nend A\n", encoding="utf-8")
    fb.write_text("namespace B\ntheorem dup : True := trivial\nend B\n", encoding="utf-8")

    probe_a = _make_probe(["A.dup"])
    if case_name == "omitted_b":
        batch = {fa.resolve(): probe_a}
    elif case_name == "none_b":
        batch = {fa.resolve(): probe_a, fb.resolve(): None}
    elif case_name == "failed_b":
        batch = {
            fa.resolve(): probe_a,
            fb.resolve(): ProbeOutput(ok=False, error="elab failed", declarations=[]),
        }
    elif case_name == "all_omitted":
        batch = {}
    elif case_name == "all_none":
        batch = {fa.resolve(): None, fb.resolve(): None}
    else:
        raise AssertionError(case_name)

    # 1. Benchmark resolver & evaluator across all ablations
    with patch("lean_faith.bench.extract_files_batch", return_value=batch):
        res_path, res_status, res_msg = _resolve_decl_lean_file(d, "dup")
        assert res_path is None
        assert res_status == "error"
        assert res_msg and INCOMPLETE_BATCH_SCOPE in res_msg

        with patch("lean_faith.bench.run_llm_audit", side_effect=AssertionError("LLM must not be called")):
            for abl in ("static", "kernel", "llm"):
                rec = _evaluate_external_benchmark_item(
                    item={"id": f"{case_name}_{abl}", "label": "aligned"},
                    ablation=abl,
                    flag_threshold=Severity.HIGH,
                    root_decl="dup",
                    informal_spec="spec",
                    formal_code="",
                    formal_sliced="",
                    err_cat="aligned",
                    fallback_file_path=d,
                    formal_dir=d,
                )
                assert rec["target_status"] == "error"
                assert "outcome" not in rec
                assert INCOMPLETE_BATCH_SCOPE in rec["error"]

    # 2. Directory --decl (v1 & v2)
    with patch("lean_faith.pipeline.extract_files_batch", return_value=batch):
        v1_decl = audit_path(d, AuditConfig(decl_name="dup", run_probes=False, run_llm=False))
        assert v1_decl.results == []
        assert any(INCOMPLETE_BATCH_SCOPE in e for e in v1_decl.errors)

        v2_decl, v1_decl_2 = audit_v2_with_v1(
            AuditRequest(
                target=d,
                mode="dir",
                config=AuditConfig(decl_name="dup", run_probes=False, run_llm=False),
            )
        )
        assert v1_decl_2.results == []
        assert any(INCOMPLETE_BATCH_SCOPE in e for e in v1_decl_2.errors)
        assert v2_decl.decision.completeness == CompletenessStatus.FATAL
        assert v2_decl.decision.exit_code != 0
        assert v2_decl.requested_targets[0].status == TargetResolutionStatus.ERROR
        assert v2_decl.requested_targets[0].matched_ids == []
        assert any(err.code == INCOMPLETE_BATCH_SCOPE for err in v2_decl.errors)
        assert not any(err.code.startswith("contract:") for err in v2_decl.errors)
        if expect_candidate:
            cids = v2_decl.requested_targets[0].candidate_ids
            assert len(cids) == 1
            assert cids[0] in {t.target_id for t in v2_decl.targets}
        else:
            assert v2_decl.requested_targets[0].candidate_ids == []

    # 3. Directory --roots (v1 & v2)
    with patch("lean_faith.pipeline.extract_files_batch", return_value=batch):
        v1_roots = audit_path(d, AuditConfig(roots=["dup"], run_probes=False, run_llm=False))
        assert v1_roots.results == []
        assert any(INCOMPLETE_BATCH_SCOPE in e for e in v1_roots.errors)

        v2_roots, v1_roots_2 = audit_v2_with_v1(
            AuditRequest(
                target=d,
                mode="dir",
                config=AuditConfig(roots=["dup"], run_probes=False, run_llm=False),
            )
        )
        assert v1_roots_2.results == []
        assert any(INCOMPLETE_BATCH_SCOPE in e for e in v1_roots_2.errors)
        assert v2_roots.decision.completeness == CompletenessStatus.FATAL
        assert v2_roots.decision.exit_code != 0
        assert v2_roots.requested_targets[0].status == TargetResolutionStatus.ERROR
        assert v2_roots.requested_targets[0].matched_ids == []
        assert any(err.code == INCOMPLETE_BATCH_SCOPE for err in v2_roots.errors)
        assert not any(err.code.startswith("contract:") for err in v2_roots.errors)
        if expect_candidate:
            cids = v2_roots.requested_targets[0].candidate_ids
            assert len(cids) == 1
            assert cids[0] in {t.target_id for t in v2_roots.targets}
        else:
            assert v2_roots.requested_targets[0].candidate_ids == []


def test_complete_batch_ir_controls_all_three_entrypoints(tmp_path: Path) -> None:
    d = tmp_path / "complete_ctrl"
    d.mkdir()
    fa = d / "A.lean"
    fb = d / "B.lean"
    fa.write_text(
        "namespace A\ntheorem dup : True := trivial\ntheorem good : True := trivial\nend A\n",
        encoding="utf-8",
    )
    fb.write_text("namespace B\ntheorem dup : True := trivial\nend B\n", encoding="utf-8")

    batch = {
        fa.resolve(): _make_probe(["A.dup", "A.good"]),
        fb.resolve(): _make_probe(["B.dup"]),
    }

    # Ambiguous short name `dup` when batch is complete
    with patch("lean_faith.bench.extract_files_batch", return_value=batch):
        p_amb, st_amb, msg_amb = _resolve_decl_lean_file(d, "dup")
        assert p_amb is None and st_amb == "ambiguous" and msg_amb
        with patch("lean_faith.bench.run_llm_audit", side_effect=AssertionError("LLM must not be called")):
            rec_amb = _evaluate_external_benchmark_item(
                item={"id": "ctrl_amb", "label": "aligned"},
                ablation="llm",
                flag_threshold=Severity.HIGH,
                root_decl="dup",
                informal_spec="spec",
                formal_code="",
                formal_sliced="",
                err_cat="aligned",
                fallback_file_path=d,
                formal_dir=d,
            )
            assert rec_amb["target_status"] == "ambiguous"
            assert "outcome" not in rec_amb

        # Unique qualified name `A.good` when batch is complete
        p_ok, st_ok, msg_ok = _resolve_decl_lean_file(d, "A.good")
        assert p_ok == fa.resolve() and st_ok is None and msg_ok is None

    with patch("lean_faith.pipeline.extract_files_batch", return_value=batch):
        v2_decl_amb, v1_decl_amb = audit_v2_with_v1(
            AuditRequest(
                target=d,
                mode="dir",
                config=AuditConfig(decl_name="dup", run_probes=False, run_llm=False),
            )
        )
        assert v1_decl_amb.results == []
        assert v2_decl_amb.requested_targets[0].status == TargetResolutionStatus.AMBIGUOUS
        assert len(v2_decl_amb.requested_targets[0].candidate_ids) == 2
        assert not any(err.code.startswith("contract:") for err in v2_decl_amb.errors)

        v2_roots_amb, v1_roots_amb = audit_v2_with_v1(
            AuditRequest(
                target=d,
                mode="dir",
                config=AuditConfig(roots=["dup"], run_probes=False, run_llm=False),
            )
        )
        assert v1_roots_amb.results == []
        assert v2_roots_amb.requested_targets[0].status == TargetResolutionStatus.AMBIGUOUS
        assert len(v2_roots_amb.requested_targets[0].candidate_ids) == 2
        assert not any(err.code.startswith("contract:") for err in v2_roots_amb.errors)

        v2_decl_ok, v1_decl_ok = audit_v2_with_v1(
            AuditRequest(
                target=d,
                mode="dir",
                config=AuditConfig(decl_name="A.good", run_probes=False, run_llm=False),
            )
        )
        assert v1_decl_ok.errors == []
        assert [r.decl_name for r in v1_decl_ok.results] == ["A.good"]
        assert v2_decl_ok.requested_targets[0].status == TargetResolutionStatus.RESOLVED
        assert v2_decl_ok.decision.completeness == CompletenessStatus.COMPLETE

        v2_roots_ok, v1_roots_ok = audit_v2_with_v1(
            AuditRequest(
                target=d,
                mode="dir",
                config=AuditConfig(roots=["A.good"], run_probes=False, run_llm=False),
            )
        )
        assert v1_roots_ok.errors == []
        assert len(v1_roots_ok.results) == 1
        assert v2_roots_ok.requested_targets[0].status == TargetResolutionStatus.RESOLVED
        assert v2_roots_ok.decision.completeness == CompletenessStatus.COMPLETE


def test_bench_no_embedded_formal_code_fallback_on_incomplete_dir(tmp_path: Path) -> None:
    d = tmp_path / "bench_no_fallback"
    d.mkdir()
    a_src = (
        "namespace A\n"
        "theorem dup : True := trivial\n"
        "theorem good : True := trivial\n"
        "end A\n"
    )
    b_src = "namespace B\ntheorem dup : True := trivial\nend B\n"
    fa = d / "A.lean"
    fb = d / "B.lean"
    fa.write_text(a_src, encoding="utf-8")
    fb.write_text(b_src, encoding="utf-8")

    # 1. All files return ok=False with no declarations, with compilable formal_code provided
    all_failed_batch = {
        fa.resolve(): ProbeOutput(ok=False, error="elab failed", declarations=[]),
        fb.resolve(): ProbeOutput(ok=False, error="elab failed", declarations=[]),
    }
    with patch("lean_faith.bench.extract_files_batch", return_value=all_failed_batch):
        p_ir, d_ir, res_ir, err_ir = _resolve_decl_via_ir(d, "dup")
        assert p_ir is None and d_ir is None
        assert res_ir is not None and res_ir.status == TargetResolutionStatus.ERROR
        assert err_ir and INCOMPLETE_BATCH_SCOPE in err_ir

        p_wrap, st_wrap, msg_wrap = _resolve_decl_lean_file(d, "dup")
        assert p_wrap is None and st_wrap == "error" and msg_wrap and INCOMPLETE_BATCH_SCOPE in msg_wrap

        with patch("lean_faith.bench.run_llm_audit", side_effect=AssertionError("LLM must not be called")):
            for abl in ("static", "kernel", "llm"):
                rec = _evaluate_external_benchmark_item(
                    item={"id": f"all_failed_{abl}", "label": "aligned"},
                    ablation=abl,
                    flag_threshold=Severity.CRITICAL,
                    root_decl="dup",
                    informal_spec="spec",
                    formal_code=a_src,
                    formal_sliced=a_src,
                    err_cat="aligned",
                    fallback_file_path=d,
                    formal_dir=d,
                )
                assert rec["execution_mode"] == f"lean_{abl}_error"
                assert rec["target_status"] == "error"
                assert "outcome" not in rec
                assert INCOMPLETE_BATCH_SCOPE in rec["error"]

    # 2. Only an unrelated declaration is returned while target file A.lean is omitted or None
    for case_name, partial_batch in (
        ("unmatched_omitted_a", {fb.resolve(): _make_probe(["B.other"])}),
        ("unmatched_none_a", {fa.resolve(): None, fb.resolve(): _make_probe(["B.other"])}),
    ):
        with patch("lean_faith.bench.extract_files_batch", return_value=partial_batch):
            p_ir, d_ir, res_ir, err_ir = _resolve_decl_via_ir(d, "dup")
            assert p_ir is None and d_ir is None
            assert res_ir is not None and res_ir.status == TargetResolutionStatus.ERROR
            assert err_ir and INCOMPLETE_BATCH_SCOPE in err_ir

            with patch("lean_faith.bench.run_llm_audit", side_effect=AssertionError("LLM must not be called")):
                for abl in ("static", "kernel", "llm"):
                    rec = _evaluate_external_benchmark_item(
                        item={"id": f"{case_name}_{abl}", "label": "aligned"},
                        ablation=abl,
                        flag_threshold=Severity.CRITICAL,
                        root_decl="dup",
                        informal_spec="spec",
                        formal_code=a_src,
                        formal_sliced=a_src,
                        err_cat="aligned",
                        fallback_file_path=d,
                        formal_dir=d,
                    )
                    assert rec["execution_mode"] == f"lean_{abl}_error"
                    assert rec["target_status"] == "error"
                    assert "outcome" not in rec
                    assert INCOMPLETE_BATCH_SCOPE in rec["error"]

    # 3. Legitimate embedded formal_code audit WITHOUT formal_dir still succeeds via real audit_file
    rec_embedded = _evaluate_external_benchmark_item(
        item={"id": "embedded_no_dir", "label": "aligned"},
        ablation="static",
        flag_threshold=Severity.CRITICAL,
        root_decl="A.dup",
        informal_spec="spec",
        formal_code=a_src,
        formal_sliced=a_src,
        err_cat="aligned",
        fallback_file_path=tmp_path / "embedded.lean",
        formal_dir=None,
    )
    assert rec_embedded["execution_mode"] == "lean_static"
    assert rec_embedded["outcome"] == "TN"

    # 4. Complete batch controls: ambiguous `dup` refused, unique `A.good` audited via real audit_file
    complete_batch = {
        fa.resolve(): _make_probe(["A.dup", "A.good"]),
        fb.resolve(): _make_probe(["B.dup"]),
    }
    with patch("lean_faith.bench.extract_files_batch", return_value=complete_batch):
        with patch("lean_faith.bench.run_llm_audit", side_effect=AssertionError("LLM must not be called")):
            rec_amb = _evaluate_external_benchmark_item(
                item={"id": "ctrl_complete_amb", "label": "aligned"},
                ablation="llm",
                flag_threshold=Severity.CRITICAL,
                root_decl="dup",
                informal_spec="spec",
                formal_code=a_src,
                formal_sliced=a_src,
                err_cat="aligned",
                fallback_file_path=d,
                formal_dir=d,
            )
            assert rec_amb["target_status"] == "ambiguous"
            assert "outcome" not in rec_amb

        rec_ok = _evaluate_external_benchmark_item(
            item={"id": "ctrl_complete_ok", "label": "aligned"},
            ablation="static",
            flag_threshold=Severity.CRITICAL,
            root_decl="A.good",
            informal_spec="spec",
            formal_code=a_src,
            formal_sliced=a_src,
            err_cat="aligned",
            fallback_file_path=d,
            formal_dir=d,
        )
        assert rec_ok["execution_mode"] == "lean_static"
        assert rec_ok["outcome"] == "TN"


def test_prop_axiom_compat_resolution_and_guards_real_lean(tmp_path: Path) -> None:
    d = tmp_path / "prop_ax_dir"
    d.mkdir()
    ax_file = d / "Ax.lean"
    ax_file.write_text("namespace Ns\naxiom MyProp : False\nend Ns\n", encoding="utf-8")

    real_probe = extract_file_ir(ax_file, decl_name=None, timeout_s=120.0)
    assert any(hd.kind == "prop_axiom" and hd.name == "Ns.MyProp" for hd in real_probe.definitions)
    assert any(ex.name == "Ns.MyProp" and ex.reason == "axiom_decl" for ex in real_probe.excludedConstants)

    # 1. Real IR with explicit excludedConstants MUST remain EXCLUDED (never bypass exclusion)
    for mode, target, patch_target, ret in (
        ("file", ax_file, "lean_faith.pipeline.extract_file_ir", real_probe),
        ("dir", d, "lean_faith.pipeline.extract_files_batch", {ax_file.resolve(): real_probe}),
    ):
        for req_name in ("MyProp", "Ns.MyProp"):
            with patch(patch_target, return_value=ret):
                v2_excl, v1_excl = audit_v2_with_v1(
                    AuditRequest(
                        target=target,
                        mode=mode,
                        config=AuditConfig(decl_name=req_name, run_probes=False, run_llm=False),
                    )
                )
            assert v1_excl.results == []
            assert v2_excl.requested_targets[0].status == TargetResolutionStatus.EXCLUDED
            assert v2_excl.requested_targets[0].matched_ids == []
            assert v2_excl.requested_targets[0].candidate_ids
            assert not any(err.code.startswith("contract:") for err in v2_excl.errors)

    # 2. Compatible IR (excludedConstants cleared, prop_axiom present in definitions):
    #    both single-file and directory, both short name `MyProp` and qualified `Ns.MyProp`
    compat_probe = real_probe.model_copy(update={"excludedConstants": []})
    for mode, target, patch_target, ret in (
        ("file", ax_file, "lean_faith.pipeline.extract_file_ir", compat_probe),
        ("dir", d, "lean_faith.pipeline.extract_files_batch", {ax_file.resolve(): compat_probe}),
    ):
        for req_name in ("MyProp", "Ns.MyProp"):
            with patch(patch_target, return_value=ret):
                v2, v1 = audit_v2_with_v1(
                    AuditRequest(
                        target=target,
                        mode=mode,
                        config=AuditConfig(decl_name=req_name, run_probes=False, run_llm=False),
                    )
                )
            assert any(
                r.decl_name == "Ns.MyProp" and any(f.rule_id == "LSG009" for f in r.findings)
                for r in v1.results
            )
            assert v2.decision.completeness == CompletenessStatus.COMPLETE
            assert v2.decision.max_severity == Severity.CRITICAL
            assert v2.decision.threshold_hit is False
            assert v2.decision.exit_code == 0
            # With explicit fail_on threshold, actual CRITICAL risk triggers exit code 1
            with patch(patch_target, return_value=ret):
                v2_fail, _ = audit_v2_with_v1(
                    AuditRequest(
                        target=target,
                        mode=mode,
                        config=AuditConfig(decl_name=req_name, run_probes=False, run_llm=False),
                    ),
                    policy=v2.policy.model_copy(update={"fail_on": Severity.HIGH}),
                )
            assert v2_fail.decision.completeness == CompletenessStatus.COMPLETE
            assert v2_fail.decision.max_severity == Severity.CRITICAL
            assert v2_fail.decision.threshold_hit is True
            assert v2_fail.decision.exit_code == 1
            assert not any(err.code.startswith("contract:") for err in v2.errors)
            rt = v2.requested_targets[0]
            assert rt.status == TargetResolutionStatus.RESOLVED
            assert len(rt.matched_ids) == 1
            matched_tid = rt.matched_ids[0]
            assert matched_tid in {t.target_id for t in v2.targets}
            assert any(res.target_id == matched_tid for res in v2.results)
            assert any(f.rule_id == "LSG009" and matched_tid in f.target_ids for f in v2.findings)

        # Qualified exact mismatch stays MISSING (fatal/2)
        with patch(patch_target, return_value=ret):
            v2_miss, v1_miss = audit_v2_with_v1(
                AuditRequest(
                    target=target,
                    mode=mode,
                    config=AuditConfig(decl_name="Wrong.MyProp", run_probes=False, run_llm=False),
                )
            )
        assert v1_miss.results == []
        assert v2_miss.requested_targets[0].status == TargetResolutionStatus.MISSING
        assert v2_miss.requested_targets[0].matched_ids == []
        assert v2_miss.decision.completeness == CompletenessStatus.FATAL
        assert v2_miss.decision.exit_code == 2

    # 3. Single-file short-name ambiguity between two prop_axiom definitions
    amb_single_probe = ProbeOutput(
        ok=True,
        leanVersion=real_probe.leanVersion,
        definitions=[
            next(hd for hd in real_probe.definitions if hd.kind == "prop_axiom").model_copy(update={"name": "A.MyProp"}),
            next(hd for hd in real_probe.definitions if hd.kind == "prop_axiom").model_copy(update={"name": "B.MyProp"}),
        ],
    )
    with patch("lean_faith.pipeline.extract_file_ir", return_value=amb_single_probe):
        v2_amb_f, v1_amb_f = audit_v2_with_v1(
            AuditRequest(
                target=ax_file,
                mode="file",
                config=AuditConfig(decl_name="MyProp", run_probes=False, run_llm=False),
            )
        )
    assert v1_amb_f.results == []
    assert v2_amb_f.requested_targets[0].status == TargetResolutionStatus.AMBIGUOUS
    assert v2_amb_f.requested_targets[0].matched_ids == []
    assert len(v2_amb_f.requested_targets[0].candidate_ids) == 2
    assert set(v2_amb_f.requested_targets[0].candidate_ids) <= {t.target_id for t in v2_amb_f.targets}
    assert not any(err.code.startswith("contract:") for err in v2_amb_f.errors)

    # 4. Multi-file directory ambiguity (same full name & short name across files)
    d_multi = tmp_path / "prop_ax_multi"
    d_multi.mkdir()
    fa = d_multi / "A.lean"
    fb = d_multi / "B.lean"
    fa.write_text("namespace Ns\naxiom MyProp : False\nend Ns\n", encoding="utf-8")
    fb.write_text("namespace Ns\naxiom MyProp : False\nend Ns\n", encoding="utf-8")
    same_full_batch = {
        fa.resolve(): compat_probe,
        fb.resolve(): compat_probe,
    }
    with patch("lean_faith.pipeline.extract_files_batch", return_value=same_full_batch):
        for req_name in ("Ns.MyProp", "MyProp"):
            v2_amb_d, v1_amb_d = audit_v2_with_v1(
                AuditRequest(
                    target=d_multi,
                    mode="dir",
                    config=AuditConfig(decl_name=req_name, run_probes=False, run_llm=False),
                )
            )
            assert v1_amb_d.results == []
            assert v2_amb_d.requested_targets[0].status == TargetResolutionStatus.AMBIGUOUS
            assert v2_amb_d.requested_targets[0].matched_ids == []
            assert len(v2_amb_d.requested_targets[0].candidate_ids) == 2
            assert set(v2_amb_d.requested_targets[0].candidate_ids) <= {t.target_id for t in v2_amb_d.targets}
            assert not any(err.code.startswith("contract:") for err in v2_amb_d.errors)

        # Path-qualified request disambiguates cleanly
        v2_pq, v1_pq = audit_v2_with_v1(
            AuditRequest(
                target=d_multi,
                mode="dir",
                config=AuditConfig(decl_name="A.lean::Ns.MyProp", run_probes=False, run_llm=False),
            ),
            policy=v2_amb_d.policy.model_copy(update={"fail_on": Severity.HIGH}),
        )
        assert v2_pq.decision.completeness == CompletenessStatus.COMPLETE
        assert v2_pq.decision.max_severity == Severity.CRITICAL
        assert v2_pq.decision.threshold_hit is True
        assert v2_pq.decision.exit_code == 1
        assert v2_pq.requested_targets[0].status == TargetResolutionStatus.RESOLVED
        assert v2_pq.requested_targets[0].matched_ids == [v2_pq.results[0].target_id]
        assert any(f.rule_id == "LSG009" for r in v1_pq.results for f in r.findings)

    # 5. Incomplete batch IR in directory mode MUST fail closed with incomplete_batch_scope
    for partial_batch in (
        {fa.resolve(): compat_probe},
        {fa.resolve(): compat_probe, fb.resolve(): None},
        {fa.resolve(): compat_probe, fb.resolve(): ProbeOutput(ok=False, error="elab failed")},
    ):
        with patch("lean_faith.pipeline.extract_files_batch", return_value=partial_batch):
            v2_inc, v1_inc = audit_v2_with_v1(
                AuditRequest(
                    target=d_multi,
                    mode="dir",
                    config=AuditConfig(decl_name="Ns.MyProp", run_probes=False, run_llm=False),
                )
            )
        assert v1_inc.results == []
        assert v2_inc.requested_targets[0].status == TargetResolutionStatus.ERROR
        assert v2_inc.requested_targets[0].matched_ids == []
        assert any(err.code == INCOMPLETE_BATCH_SCOPE for err in v2_inc.errors)
        assert not any(err.code.startswith("contract:") for err in v2_inc.errors)
        assert v2_inc.decision.completeness == CompletenessStatus.FATAL
