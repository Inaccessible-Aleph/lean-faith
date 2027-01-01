"""E1 cross-channel report parity tests for CLI, JSON v1/v2, terminal, Markdown,
SARIF, HTML, Blueprint, MCP, Coverage, and GitHub Action contracts.

Includes real Lean 4.34.1 + temp Git repo + local LLM stub integration tests for:
- C2 double snapshot + B3 relation evidence + structural risk + single diff-pair partial failure
- Joint-root cold/hot cache replay and B1 timeout revocation
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import pytest
from rich.console import Console
from typer.testing import CliRunner

from lean_faith import __version__
from lean_faith.audit_policy import decide_report, resolve_effective_policy
from lean_faith.audit_result import (
    AlignmentStatus,
    AuditFacts,
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckStatus,
    Claim,
    ClaimDirection,
    ClaimKind,
    CompletenessStatus,
    Diagnostic,
    DiagnosticImpact,
    DispositionAction,
    EmptyReason,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    ExternalDetail,
    ExternalParseStatus,
    FindingV2,
    ModelDetail,
    ModelStage,
    ModelVerdict,
    ObservationDetail,
    ProofDetail,
    ProofReceipt,
    Provenance,
    ProvenanceScope,
    RetentionPolicy,
    Suppression,
    TargetRef,
    TargetResolution,
    TargetResolutionStatus,
    TargetResult,
    Usage,
    VerificationStatus,
    canonical_digest,
    dump_audit_report_v2,
    make_declaration_ref,
    make_diff_pair_ref,
    parse_audit_report_v2,
)
from lean_faith.cli import app
from lean_faith.coverage import (
    CoverageReport,
    consume,
    render_coverage_markdown,
    render_coverage_terminal,
)
from lean_faith.equiv import _collect_diff_kernel_receipts as orig_collect
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DivergingWitness,
    EquivalenceResult,
    Finding,
    LLMVerdict,
    SCIDimension,
    Severity,
)
from lean_faith.mcp_server import build_mcp_server
from lean_faith.pipeline import AuditConfig, AuditRequest, audit_v2_with_v1
from lean_faith.report import (
    render_blueprint_summary,
    render_html,
    render_markdown,
    render_sarif,
    render_terminal,
)
from lean_faith.report_compat import (
    extract_display_status,
    import_v2_readonly,
    parse_output_format,
    project_legacy_v1_readonly,
    project_v1,
)
from lean_faith.report_compat import render as render_compat
from lean_faith.spec_resolver import BlueprintNode
from lean_faith.witness_lifter import _persist_proof_artifact as orig_persist

# ---------------------------------------------------------------------------
# Helpers (canonical v2 identity + deterministic digests)
# ---------------------------------------------------------------------------

EXPECTED_V1_REPORT_KEYS = [
    "tool",
    "version",
    "lean_version",
    "target",
    "results",
    "excluded_constants",
    "skipped_unchanged_decls",
    "external_gate_notes",
    "errors",
]

EXPECTED_V1_RESULT_KEYS = [
    "decl_name",
    "file_path",
    "lifecycle_stage",
    "fingerprint",
    "pretty_type",
    "joint_roots",
    "spec_source",
    "spec_text",
    "blueprint_node_id",
    "local_defs",
    "review_cone",
    "probe_status",
    "incomplete_probes",
    "dynamic_probes",
    "diff_equivalence",
    "llm_verdict",
    "findings",
    "suppressed_rules",
]

EXPECTED_MCP_TOOLS = [
    {
        "name": "audit_declaration",
        "required": ["file_path"],
        "properties": [
            "file_path",
            "decl_name",
            "roots",
            "spec_text",
            "use_llm",
            "dealias",
            "verify_witness",
        ],
    },
    {
        "name": "check_vacuity_and_negation",
        "required": ["file_path", "decl_name"],
        "properties": ["file_path", "decl_name"],
    },
    {
        "name": "extract_spec_slice",
        "required": ["file_path", "decl_name"],
        "properties": ["file_path", "decl_name", "dealias", "max_chars"],
    },
    {
        "name": "check_equivalence",
        "required": ["candidate_prop"],
        "properties": ["candidate_prop", "reference_prop", "shadows", "context_file"],
    },
    {
        "name": "audit_project_diff",
        "required": ["repo_path"],
        "properties": ["repo_path", "base_ref"],
    },
    {
        "name": "audit_paper_coverage",
        "required": ["target_path"],
        "properties": ["target_path", "paper_path", "include_task_queue"],
    },
]


def _d(label: str) -> str:
    return canonical_digest({"e1_fixture": label})


def _prov(
    *,
    scope: ProvenanceScope = ProvenanceScope.CONFIGURED,
    retention: RetentionPolicy = RetentionPolicy.REPLAY_ALLOWED,
    git_base: str | None = None,
) -> Provenance:
    return Provenance(
        tool_version=__version__,
        python_version="3.12.10",
        lean_version="4.34.1",
        lake_version="5.0.0",
        git_base=git_base,
        merge_base=_d("merge_base") if git_base else None,
        head=_d("head") if git_base else None,
        config_digest=_d("cfg"),
        rules_digest=_d("rules"),
        proof_policy_digest=_d("proof_policy"),
        scope=scope,
        retention=retention,
    )


def _decl_target(
    full_name: str,
    path: str = "Main.lean",
    *,
    snap_label: str = "v1",
) -> TargetRef:
    return make_declaration_ref(
        project="proj",
        path=path,
        full_name=full_name,
        snapshot=_d(f"snap:{full_name}:{snap_label}"),
        type_digest=_d(f"type:{full_name}:{snap_label}"),
    )


def _receipt(
    formal_target_id: str,
    *,
    label: str = "r1",
    env_label: str = "env1",
    axioms: list[str] | None = None,
    replay_ok: bool = True,
) -> ProofReceipt:
    return ProofReceipt(
        formal_target_id=formal_target_id,
        goal_digest=_d(f"goal:{label}"),
        term_type_digest=_d(f"term:{label}"),
        environment_digest=_d(f"env:{env_label}"),
        policy_digest=_d("proof_policy"),
        axioms=axioms if axioms is not None else ["propext"],
        defeq=True,
        closed=True,
        acyclic=True,
        axioms_complete=True,
        replay_ok=replay_ok,
    )


def _build_facts(
    *,
    run_id: str = "run_e1",
    scope: ProvenanceScope = ProvenanceScope.CONFIGURED,
    retention: RetentionPolicy = RetentionPolicy.REPLAY_ALLOWED,
    git_base: str | None = None,
    targets: list[TargetRef] | None = None,
    requested_targets: list[TargetResolution] | None = None,
    checks: list[CheckRun] | None = None,
    evidence: list[Evidence] | None = None,
    findings: list[FindingV2] | None = None,
    results: list[TargetResult] | None = None,
    errors: list[Diagnostic] | None = None,
    empty_reason: EmptyReason | None = None,
    alignment_by_tid: dict[str, AlignmentStatus] | None = None,
    blueprint_by_tid: dict[str, str] | None = None,
) -> AuditFacts:
    t = targets if targets is not None else [_decl_target("Foo.thm")]
    chk_list = checks or []
    fnd_list = findings or []
    r = (
        requested_targets
        if requested_targets is not None
        else (
            [
                TargetResolution(
                    request_id="req_1",
                    requested_name=t[0].full_name or "Foo.thm",
                    status=TargetResolutionStatus.RESOLVED,
                    matched_ids=[t[0].target_id],
                )
            ]
            if t and empty_reason is None
            else []
        )
    )
    if results is not None:
        res = results
    else:
        res = []
        for x in t:
            cids = [c.check_id for c in chk_list if x.target_id in c.target_ids]
            fids = [f.finding_id for f in fnd_list if x.target_id in f.target_ids]
            res.append(
                TargetResult(
                    target_id=x.target_id,
                    check_ids=cids,
                    finding_ids=fids,
                    blueprint_node_id=(blueprint_by_tid or {}).get(x.target_id),
                    alignment=(alignment_by_tid or {}).get(
                        x.target_id, AlignmentStatus.NOT_REQUESTED
                    ),
                )
            )
    return AuditFacts(
        run_id=run_id,
        provenance=_prov(scope=scope, retention=retention, git_base=git_base),
        requested_targets=r,
        targets=t,
        checks=chk_list,
        evidence=evidence or [],
        findings=fnd_list,
        results=res,
        errors=errors or [],
        empty_reason=empty_reason,
    )


def _render_terminal_text(v1: AuditReport, v2) -> str:
    buf = StringIO()
    con = Console(file=buf, force_terminal=False, width=120)
    render_terminal(v1, console=con, report_v2=v2)
    return buf.getvalue()


def _mcp_tool_schemas(server) -> list[dict[str, object]]:
    out = []
    for name, tool in sorted(server._tool_manager._tools.items()):
        params = tool.parameters or {}
        out.append(
            {
                "name": name,
                "required": list(params.get("required", [])),
                "properties": list((params.get("properties") or {}).keys()),
            }
        )
    return sorted(out, key=lambda x: str(x["name"]))


def _init_git_diff_repo(root: Path) -> Path:
    def _git(*args: str) -> None:
        subprocess.run(["git", *args], cwd=root, check=True, capture_output=True, text=True)

    root.mkdir(parents=True, exist_ok=True)
    _git("init")
    _git("config", "user.email", "test@example.com")
    _git("config", "user.name", "Test User")
    (root / "Main.lean").write_text(
        "theorem change (n : Nat) : n + 0 = n := by omega\n"
        "theorem weaker : False := by sorry\n"
        "theorem stronger : True := trivial\n",
        encoding="utf-8",
    )
    _git("add", "Main.lean")
    _git("commit", "-m", "base")
    (root / "Main.lean").write_text(
        "theorem change : True := by trivial\n"
        "theorem weaker : True := trivial\n"
        "theorem stronger : False := by sorry\n",
        encoding="utf-8",
    )
    _git("add", "Main.lean")
    _git("commit", "-m", "head")
    return root


# ---------------------------------------------------------------------------
# 1. Snapshots: v1/v2 JSON keys, MCP 6-tool schema & stdio handshake
# ---------------------------------------------------------------------------


def test_format_selector_and_v1_v2_snapshots() -> None:
    assert parse_output_format(None) == "v1"
    assert parse_output_format("v1") == "v1"
    assert parse_output_format(" V2 ") == "v2"
    with pytest.raises(ValueError, match="Unsupported output format"):
        parse_output_format("yaml")

    t1 = _decl_target("Alpha.ok")
    chk = CheckRun(
        check_id="c1",
        check_kind="probe.vacuity",
        target_ids=[t1.target_id],
        layer=CheckLayer.L2_PROBE,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
    )
    facts = _build_facts(targets=[t1], checks=[chk])
    v2 = decide_report(facts, resolve_effective_policy(command="audit"))

    raw_v2 = dump_audit_report_v2(v2)
    reparsed = parse_audit_report_v2(raw_v2, trust_mode="live_verifier")
    assert reparsed.schema_version == "2.0"

    v1 = project_v1(v2)
    dumped = v1.model_dump(mode="json")
    assert list(dumped.keys()) == EXPECTED_V1_REPORT_KEYS
    assert len(dumped["results"]) == 1
    assert list(dumped["results"][0].keys()) == EXPECTED_V1_RESULT_KEYS
    assert dumped["results"][0]["probe_status"] == "complete"


@pytest.mark.slow
def test_mcp_six_tools_schema_compatible_in_v1_and_v2_modes() -> None:
    expected = sorted(EXPECTED_MCP_TOOLS, key=lambda x: str(x["name"]))
    for mode in ("v1", "v2"):
        srv = build_mcp_server(output_format=mode)
        assert _mcp_tool_schemas(srv) == expected

    with pytest.raises(ValueError, match="Unsupported output format"):
        build_mcp_server(output_format="xml")


@pytest.mark.parametrize("fmt", ["v1", "v2"])
@pytest.mark.slow
def test_mcp_stdio_handshake_preserves_six_tools(fmt: str) -> None:
    cmd = [sys.executable, "-c", "from lean_faith.cli import app; app()", "mcp", "--format", fmt]
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
    )
    try:
        assert proc.stdin is not None and proc.stdout is not None
        init_req = {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": {"name": "parity-test", "version": "1.0.0"},
            },
        }
        proc.stdin.write(json.dumps(init_req) + "\n")
        proc.stdin.flush()
        init_line = proc.stdout.readline()
        assert init_line, f"MCP exited early: {proc.stderr.read() if proc.stderr else ''}"
        assert "result" in json.loads(init_line)

        notif = {"jsonrpc": "2.0", "method": "notifications/initialized"}
        list_req = {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}}
        proc.stdin.write(json.dumps(notif) + "\n" + json.dumps(list_req) + "\n")
        proc.stdin.flush()
        list_resp = json.loads(proc.stdout.readline())
        got = sorted(
            [
                {
                    "name": t["name"],
                    "required": list(t.get("inputSchema", {}).get("required", [])),
                    "properties": list((t.get("inputSchema", {}).get("properties") or {}).keys()),
                }
                for t in list_resp["result"]["tools"]
            ],
            key=lambda x: str(x["name"]),
        )
        assert got == sorted(EXPECTED_MCP_TOOLS, key=lambda x: str(x["name"]))
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()


# ---------------------------------------------------------------------------
# 2. Pure parity: exit codes, purity, non-L2 incomplete, SARIF, legacy, diff
# ---------------------------------------------------------------------------


def test_exit_code_matrix_and_format_switch_invariance(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    lean_file = tmp_path / "Sample.lean"
    lean_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")

    t1 = _decl_target("Sample.bad", path="Sample.lean")
    ev_obs = Evidence(
        id="ev_obs",
        check_id="c_l2",
        target_ids=[t1.target_id],
        kind=EvidenceKind.OBSERVATION,
        claim=Claim(kind=ClaimKind.OBSERVED_FACT, statement="uses sorryAx", subject_ids=[t1.target_id]),
        context_digest=_d("ctx_obs"),
        verification=VerificationStatus.OBSERVED,
        detail=ObservationDetail(predicate="uses_sorry", version="1", input_digest=_d("in_obs")),
    )
    chk_l2 = CheckRun(
        check_id="c_l2",
        check_kind="probe.vacuity",
        target_ids=[t1.target_id],
        layer=CheckLayer.L2_PROBE,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
        evidence_ids=["ev_obs"],
    )
    chk_w_to = CheckRun(
        check_id="c_w",
        check_kind="verify.negation",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.INCOMPLETE,
        execution_source=ExecutionSource.LIVE,
        reason_code="timeout",
        reasons=["witness verifier timed out"],
        attempts=1,
    )
    f_crit = FindingV2(
        finding_id="f_crit",
        check_id="c_l2",
        rule_id="LSG017",
        layer=CheckLayer.L2_PROBE,
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-Sorry",
        title="Uses sorry",
        detail="body contains sorry",
        target_ids=[t1.target_id],
        evidence_ids=["ev_obs"],
        claim_kind=ClaimKind.OBSERVED_FACT,
    )

    crit_timeout_facts = _build_facts(
        targets=[t1],
        checks=[chk_l2, chk_w_to],
        evidence=[ev_obs],
        findings=[f_crit],
    )
    inc_only_facts = _build_facts(targets=[t1], checks=[chk_l2, chk_w_to], evidence=[ev_obs])
    clean_facts = _build_facts(targets=[t1], checks=[chk_l2], evidence=[ev_obs])
    fatal_facts = _build_facts(
        targets=[],
        requested_targets=[],
        results=[],
        errors=[
            Diagnostic(
                code="invalid_git_base",
                message="unknown base ref",
                impact=DiagnosticImpact.FATAL,
            )
        ],
    )
    no_changes_facts = _build_facts(
        git_base="HEAD~1",
        targets=[],
        requested_targets=[],
        results=[],
        empty_reason=EmptyReason.NO_CHANGES,
    )
    allowed_empty_facts = _build_facts(
        targets=[],
        requested_targets=[],
        results=[],
        empty_reason=EmptyReason.ALLOWED_EMPTY,
    )

    cases = [
        (clean_facts, resolve_effective_policy(command="audit"), 0, CompletenessStatus.COMPLETE),
        (inc_only_facts, resolve_effective_policy(command="audit"), 0, CompletenessStatus.INCOMPLETE),
        (
            inc_only_facts,
            resolve_effective_policy(command="audit", fail_on="none", fail_on_incomplete=True),
            3,
            CompletenessStatus.INCOMPLETE,
        ),
        (inc_only_facts, resolve_effective_policy(command="diff"), 3, CompletenessStatus.INCOMPLETE),
        (
            inc_only_facts,
            resolve_effective_policy(command="diff", fail_on_incomplete=False),
            0,
            CompletenessStatus.INCOMPLETE,
        ),
        (
            crit_timeout_facts,
            resolve_effective_policy(command="audit", fail_on="critical"),
            1,
            CompletenessStatus.INCOMPLETE,
        ),
        (fatal_facts, resolve_effective_policy(command="audit"), 2, CompletenessStatus.FATAL),
        (no_changes_facts, resolve_effective_policy(command="diff"), 0, CompletenessStatus.NO_CHANGES),
        (
            allowed_empty_facts,
            resolve_effective_policy(command="audit", allow_empty=True),
            0,
            CompletenessStatus.COMPLETE,
        ),
    ]
    for facts, pol, exp_code, exp_comp in cases:
        v2 = decide_report(facts, pol)
        assert v2.decision.exit_code == exp_code
        assert v2.decision.completeness == exp_comp
        before = v2.model_dump(mode="json")
        v1 = project_v1(v2)
        assert v2.model_dump(mode="json") == before  # strictly non-mutating
        if v1.results and facts is inc_only_facts:
            assert v1.results[0].probe_status == "complete"  # L2 only!
            assert any("verify.negation" in e or "timeout" in e for e in v1.errors)

    # CLI switching --format v1 vs --format v2 MUST yield identical exit codes.
    runner = CliRunner()
    for label, facts, extra_args, exp_exit in [
        ("inc_default", inc_only_facts, ["--fail-on", "none"], 0),
        ("inc_force", inc_only_facts, ["--fail-on", "none", "--fail-on-incomplete"], 3),
        ("crit_to", crit_timeout_facts, ["--fail-on", "critical"], 1),
        ("fatal", fatal_facts, ["--fail-on", "none"], 2),
    ]:

        def _fake(req, policy, _f=facts):
            rep_v2 = decide_report(_f, policy)
            return rep_v2, project_v1(rep_v2)

        monkeypatch.setattr("lean_faith.cli.audit_v2_with_v1", _fake)
        codes = []
        for fmt in ("v1", "v2"):
            jout = tmp_path / f"{label}_{fmt}.json"
            sout = tmp_path / f"{label}_{fmt}.sarif"
            res = runner.invoke(
                app,
                [
                    "audit",
                    str(lean_file),
                    "--format",
                    fmt,
                    "--json-out",
                    str(jout),
                    "--sarif-out",
                    str(sout),
                    *extra_args,
                    "-q",
                ],
            )
            codes.append(res.exit_code)
            assert res.exit_code == exp_exit, f"{label}/{fmt}: {res.output}"
            if fmt == "v2":
                assert parse_audit_report_v2(jout.read_text(encoding="utf-8"), trust_mode="live_verifier")
            else:
                payload = json.loads(jout.read_text(encoding="utf-8"))
                assert list(payload.keys()) == EXPECTED_V1_REPORT_KEYS
            sarif = json.loads(sout.read_text(encoding="utf-8"))
            assert sarif["version"] == "2.1.0"
            assert sarif["runs"][0]["tool"]["driver"]["name"] == "lean-faith"
        assert codes[0] == codes[1] == exp_exit

    assert runner.invoke(app, ["audit", str(lean_file), "--format", "bogus"]).exit_code == 2


def test_cross_channel_parity_non_l2_incomplete_and_static_only_and_abstention() -> None:
    # A. Non-L2 incomplete (L3-witness timeout) + effective risk finding -> ALL channels agree.
    t1 = _decl_target("Mod.thm", path="Mod.lean")
    ev_m = Evidence(
        id="ev_m",
        check_id="c_llm_r",
        target_ids=[t1.target_id],
        kind=EvidenceKind.MODEL,
        claim=Claim(kind=ClaimKind.RISK, statement="LLM flagged potential semantic drift", subject_ids=[t1.target_id]),
        context_digest=_d("ctx_m"),
        verification=VerificationStatus.UNKNOWN,
        detail=ModelDetail(stage=ModelStage.JUDGE, verdict=ModelVerdict.MISFORMALIZED, request_digest=_d("req_m")),
    )
    chk_l2 = CheckRun(
        check_id="c_l2",
        check_kind="probe.vacuity",
        target_ids=[t1.target_id],
        layer=CheckLayer.L2_PROBE,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
    )
    chk_llm_r = CheckRun(
        check_id="c_llm_r",
        check_kind="llm.judge",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_LLM,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
        evidence_ids=["ev_m"],
    )
    chk_w = CheckRun(
        check_id="c_w",
        check_kind="verify.negation",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.INCOMPLETE,
        execution_source=ExecutionSource.LIVE,
        reason_code="timeout",
        reasons=["Lean witness check timed out"],
        attempts=1,
    )
    f_risk = FindingV2(
        finding_id="f_risk",
        check_id="c_llm_r",
        rule_id="LSG302",
        layer=CheckLayer.L3_LLM,
        severity=Severity.HIGH,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-Drift",
        title="Potential semantic drift",
        detail="LLM flagged drift; witness verification timed out.",
        target_ids=[t1.target_id],
        evidence_ids=["ev_m"],
        claim_kind=ClaimKind.RISK,
    )
    v2 = decide_report(
        _build_facts(
            targets=[t1],
            checks=[chk_l2, chk_llm_r, chk_w],
            evidence=[ev_m],
            findings=[f_risk],
            alignment_by_tid={t1.target_id: AlignmentStatus.MISFORMALIZED},
            blueprint_by_tid={t1.target_id: "thm:mod_thm"},
        ),
        resolve_effective_policy(command="audit", fail_on="critical"),
    )
    v1 = project_v1(v2)
    assert v1.results[0].probe_status == "complete"  # L2 only!
    assert v1.results[0].findings[0].machine_verified is False
    assert any("timeout" in e for e in v1.errors)

    term = _render_terminal_text(v1, v2)
    md = render_markdown(v1, report_v2=v2)
    sarif = json.loads(render_sarif(v1, report_v2=v2))
    html = render_html(v1, report_v2=v2)
    bp = json.loads(
        render_blueprint_summary(
            v1,
            blueprint_nodes=[
                BlueprintNode(
                    node_id="thm:mod_thm",
                    title="Mod theorem",
                    informal_text="mod thm",
                    lean_decls=("Mod.thm",),
                )
            ],
            report_v2=v2,
        )
    )

    assert "INCOMPLETE" in term and "PASS" not in term
    assert "INCOMPLETE" in md and "LSG302" in md
    sarif_rules = {r["ruleId"] for r in sarif["runs"][0]["results"]}
    assert {"LSG302", "LSG900"}.issubset(sarif_rules)
    assert sarif["runs"][0]["properties"]["completeness"] == "incomplete"
    assert sarif["runs"][0]["properties"]["exit_code"] == 3
    assert "LSG302" in html and "INCOMPLETE" in html
    assert bp["completeness"] == "incomplete"
    assert bp["nodes"][0]["node_id"] == "thm:mod_thm"
    assert render_compat(v2, "sarif") == render_sarif(v1, report_v2=v2)
    assert json.loads(render_compat(v2, "v2"))["schema_version"] == "2.0"

    # B. STATIC_ONLY scope is displayed explicitly across channels.
    v2_static = decide_report(
        _build_facts(scope=ProvenanceScope.STATIC_ONLY, targets=[t1], checks=[]),
        resolve_effective_policy(command="audit"),
    )
    v1_static = project_v1(v2_static)
    assert extract_display_status(v2_static)["scope"] == "STATIC_ONLY"
    term_static = _render_terminal_text(v1_static, v2_static)
    assert "STATIC_ONLY" in term_static or "STATIC-ONLY" in term_static
    assert "STATIC" in render_markdown(v1_static, report_v2=v2_static)
    assert json.loads(render_sarif(v1_static, report_v2=v2_static))["runs"][0]["properties"]["scope"] == "STATIC_ONLY"

    # C. Legal abstention + cache hit preserves historical tokens and 0 new tokens.
    ev_llm = Evidence(
        id="ev_llm",
        check_id="c_llm",
        target_ids=[t1.target_id],
        kind=EvidenceKind.MODEL,
        claim=Claim(kind=ClaimKind.ALIGNMENT, statement="undecidable", subject_ids=[t1.target_id]),
        context_digest=_d("ctx_llm"),
        verification=VerificationStatus.UNKNOWN,
        detail=ModelDetail(stage=ModelStage.JUDGE, verdict=ModelVerdict.UNDECIDABLE, request_digest=_d("req_llm")),
    )
    chk_cache = CheckRun(
        check_id="c_llm",
        check_kind="llm.judge",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_LLM,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.CACHE,
        reason_code="abstained",
        attempts=0,
        usage=Usage(new_input=0, new_output=0, historical_input=120, historical_output=30),
        evidence_ids=["ev_llm"],
    )
    v2_abs = decide_report(
        _build_facts(
            targets=[t1],
            checks=[chk_cache],
            evidence=[ev_llm],
            alignment_by_tid={t1.target_id: AlignmentStatus.ABSTAINED},
        ),
        resolve_effective_policy(command="audit"),
    )
    v1_abs = project_v1(v2_abs)
    assert v1_abs.results[0].llm_verdict.verdict == "UNDECIDABLE"
    assert v1_abs.results[0].llm_verdict.stage_status == "abstained"
    assert v1_abs.results[0].llm_verdict.cached is True
    assert v1_abs.results[0].llm_verdict.prompt_tokens == 0
    assert v1_abs.results[0].llm_verdict.historical_prompt_tokens == 120
    assert extract_display_status(v2_abs)["alignment"] == "abstained"


def test_legacy_unverified_readonly_and_external_bad_json_and_cache_reverify_failure() -> None:
    # 1. Legacy v1 report read-only stripping (non-mutating).
    raw_v1 = AuditReport(
        target="Old.lean",
        results=[
            DeclAuditResult(
                decl_name="old_thm",
                file_path="Old.lean",
                lifecycle_stage="post-proof",
                fingerprint="fp1",
                pretty_type="True",
                probe_status="complete",
                diff_equivalence=EquivalenceResult(
                    relation="WEAKER",
                    backward_proved=True,
                    separated_proved=True,
                    backward_qualified=True,
                    separation_qualified=True,
                ),
                llm_verdict=LLMVerdict(
                    ran=True,
                    verdict="MISFORMALIZED",
                    diverging_witness=DivergingWitness(object_description="x=0", kernel_verified=True),
                ),
                findings=[
                    Finding(
                        rule_id="LSG301",
                        layer="L3-witness",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-Old",
                        title="Old refutation",
                        detail="claimed verified",
                        machine_verified=True,
                    )
                ],
            )
        ],
    )
    orig_json = raw_v1.model_dump(mode="json")
    stripped = project_legacy_v1_readonly(raw_v1)
    assert raw_v1.model_dump(mode="json") == orig_json
    assert stripped.results[0].findings[0].machine_verified is False
    assert stripped.results[0].llm_verdict.diverging_witness is not None
    assert stripped.results[0].llm_verdict.diverging_witness.kernel_verified is False
    assert stripped.results[0].diff_equivalence is not None
    assert stripped.results[0].diff_equivalence.relation == "INCOMPARABLE"
    assert stripped.results[0].diff_equivalence.backward_proved is False
    assert any("legacy_unverified" in e for e in stripped.errors)

    # 2. Imported v2 report strips live certifications.
    t1 = _decl_target("Mod.t", path="Mod.lean")
    ev_k = Evidence(
        id="ev_k",
        check_id="ck",
        target_ids=[t1.target_id],
        kind=EvidenceKind.KERNEL,
        claim=Claim(
            kind=ClaimKind.NEGATION,
            statement="¬P",
            goal_digest=_d("goal:r1"),
            subject_ids=[t1.target_id],
        ),
        context_digest=_d("ctx_k"),
        verification=VerificationStatus.VERIFIED,
        artifact_ref="artifacts/neg_proof.lean",
        artifact_digest=_d("art:neg"),
        proof=_receipt(t1.target_id),
        detail=ProofDetail(obligation="negation"),
    )
    chk_k = CheckRun(
        check_id="ck",
        check_kind="verify.negation",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
        evidence_ids=["ev_k"],
    )
    f_301 = FindingV2(
        finding_id="f_301",
        check_id="ck",
        rule_id="LSG301",
        layer=CheckLayer.L3_WITNESS,
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-Refute",
        title="Kernel-certified refutation",
        detail="negation proved",
        target_ids=[t1.target_id],
        evidence_ids=["ev_k"],
        claim_kind=ClaimKind.NEGATION,
    )
    live_v2 = decide_report(
        _build_facts(targets=[t1], checks=[chk_k], evidence=[ev_k], findings=[f_301]),
        resolve_effective_policy(command="audit", fail_on="critical"),
    )
    assert project_v1(live_v2).results[0].findings[0].machine_verified is True
    imported_v2 = import_v2_readonly(dump_audit_report_v2(live_v2))
    assert extract_display_status(imported_v2)["legacy_unverified"] is True
    imp_v1 = project_v1(imported_v2)
    assert all(not f.machine_verified for f in imp_v1.results[0].findings)
    assert not any(f.rule_id == "LSG301" for f in imp_v1.results[0].findings)

    # 3. External gate bad JSON (`parse_status=invalid`) & cache re-verify failure.
    ev_ext = Evidence(
        id="ev_ext",
        check_id="c_ext",
        target_ids=[t1.target_id],
        kind=EvidenceKind.EXTERNAL,
        claim=Claim(kind=ClaimKind.RISK, statement="external parse failed", subject_ids=[t1.target_id]),
        context_digest=_d("ctx_ext"),
        verification=VerificationStatus.UNKNOWN,
        detail=ExternalDetail(tool="axiom-audit", parse_status=ExternalParseStatus.INVALID, exit_code=0),
    )
    chk_ext = CheckRun(
        check_id="c_ext",
        check_kind="external.axiom_audit",
        target_ids=[t1.target_id],
        layer=CheckLayer.L1_STATIC,
        required=True,
        status=CheckStatus.INCOMPLETE,
        execution_source=ExecutionSource.LIVE,
        reason_code="external_invalid_json",
        reasons=["axiom-audit returned malformed JSON"],
        attempts=1,
        evidence_ids=["ev_ext"],
    )
    chk_reverify_fail = CheckRun(
        check_id="c_rv",
        check_kind="verify.negation",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.INCOMPLETE,
        execution_source=ExecutionSource.LIVE,
        reason_code="cache_reverify_failed",
        reasons=["cached proof failed replay"],
        attempts=1,
    )
    v2_ext = decide_report(
        _build_facts(targets=[t1], checks=[chk_ext, chk_reverify_fail], evidence=[ev_ext]),
        resolve_effective_policy(command="diff"),
    )
    assert v2_ext.decision.exit_code == 3
    v1_ext = project_v1(v2_ext)
    assert v1_ext.results[0].probe_status == "skipped"
    sarif_ext = json.loads(render_sarif(v1_ext, report_v2=v2_ext))
    assert "LSG900" in {r["ruleId"] for r in sarif_ext["runs"][0]["results"]}
    assert "INCOMPLETE" in render_markdown(v1_ext, report_v2=v2_ext)


def test_suppression_duplicate_and_diff_v1_fallback_parity() -> None:
    t1 = _decl_target("Mod.s", path="Mod.lean")
    ev_obs = Evidence(
        id="ev_o",
        check_id="c_l1",
        target_ids=[t1.target_id],
        kind=EvidenceKind.OBSERVATION,
        claim=Claim(kind=ClaimKind.OBSERVED_FACT, statement="style warn", subject_ids=[t1.target_id]),
        context_digest=_d("ctx_o"),
        verification=VerificationStatus.OBSERVED,
        detail=ObservationDetail(predicate="style_warn", version="1", input_digest=_d("in_o")),
    )
    chk_l1 = CheckRun(
        check_id="c_l1",
        check_kind="static.rules",
        target_ids=[t1.target_id],
        layer=CheckLayer.L1_STATIC,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
        evidence_ids=["ev_o"],
    )
    f_sup = FindingV2(
        finding_id="f_sup_1",
        check_id="c_l1",
        rule_id="LSG010",
        layer=CheckLayer.L1_STATIC,
        severity=Severity.WARN,
        sci_dimension=SCIDimension.HYGIENE,
        sci_category="S-Style",
        title="Suppressible warning",
        detail="d1",
        target_ids=[t1.target_id],
        evidence_ids=["ev_o"],
        claim_kind=ClaimKind.OBSERVED_FACT,
    )
    f_dup = FindingV2(
        finding_id="f_sup_2",
        check_id="c_l1",
        rule_id="LSG010",
        layer=CheckLayer.L1_STATIC,
        severity=Severity.WARN,
        sci_dimension=SCIDimension.HYGIENE,
        sci_category="S-Style",
        title="Suppressible warning",
        detail="d1",
        target_ids=[t1.target_id],
        evidence_ids=["ev_o"],
        claim_kind=ClaimKind.OBSERVED_FACT,
    )
    f_nonsup = FindingV2(
        finding_id="f_nonsup",
        check_id="c_l1",
        rule_id="LSG017",
        layer=CheckLayer.L1_STATIC,
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-TCB",
        title="Non-suppressible TCB issue",
        detail="axiom bypass",
        target_ids=[t1.target_id],
        evidence_ids=["ev_o"],
        claim_kind=ClaimKind.OBSERVED_FACT,
    )
    pol = resolve_effective_policy(
        command="audit",
        fail_on="critical",
        suppressions=[
            Suppression(target_id=t1.target_id, rule_id="LSG010", source="cli", reason="accepted"),
            Suppression(target_id=t1.target_id, rule_id="LSG017", source="cli", reason="attempt deny"),
        ],
    )
    v2 = decide_report(
        _build_facts(targets=[t1], checks=[chk_l1], evidence=[ev_obs], findings=[f_sup, f_dup, f_nonsup]),
        pol,
    )
    actions = {d.finding_id: d.action for d in v2.decision.dispositions}
    assert actions["f_sup_1"] == DispositionAction.SUPPRESS
    assert actions["f_sup_2"] == DispositionAction.DUPLICATE
    assert actions["f_nonsup"] == DispositionAction.DENY_SUPPRESSION
    v1 = project_v1(v2)
    assert [f.rule_id for f in v1.results[0].findings] == ["LSG017"]
    assert "LSG010" in v1.results[0].suppressed_rules
    sarif = json.loads(render_sarif(v1, report_v2=v2))
    assert {r["ruleId"] for r in sarif["runs"][0]["results"]} == {"LSG017"}

    # Diff v1 fallback: one-way implication only -> INCOMPARABLE (no fabricated proof)
    tb = _decl_target("Mod.d", path="Mod.lean", snap_label="base")
    th = _decl_target("Mod.d", path="Mod.lean", snap_label="head")
    tp = make_diff_pair_ref(project="proj", base=tb, head=th)
    ev_fwd = Evidence(
        id="ev_fwd",
        check_id="c_diff",
        target_ids=[tp.target_id],
        kind=EvidenceKind.RELATION,
        claim=Claim(
            kind=ClaimKind.IMPLICATION,
            direction=ClaimDirection.HEAD_TO_BASE,
            statement="head -> base",
            goal_digest=_d("goal:fwd"),
            subject_ids=[tp.target_id],
        ),
        context_digest=_d("ctx_fwd"),
        verification=VerificationStatus.VERIFIED,
        artifact_ref="artifacts/fwd.lean",
        artifact_digest=_d("art:fwd"),
        proof=_receipt(tp.target_id, label="fwd"),
        detail=ProofDetail(obligation="implication"),
    )
    chk_diff = CheckRun(
        check_id="c_diff",
        check_kind="diff.equiv",
        target_ids=[tp.target_id],
        layer=CheckLayer.L2_PROBE,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
        evidence_ids=["ev_fwd"],
    )
    v2_oneway = decide_report(
        _build_facts(
            git_base="HEAD~1",
            targets=[tb, th, tp],
            requested_targets=[
                TargetResolution(
                    request_id="req_diff",
                    requested_name="Mod.d",
                    status=TargetResolutionStatus.RESOLVED,
                    matched_ids=[tp.target_id],
                )
            ],
            checks=[chk_diff],
            evidence=[ev_fwd],
        ),
        resolve_effective_policy(command="diff"),
    )
    v1_oneway = project_v1(v2_oneway)
    eq = next(r.diff_equivalence for r in v1_oneway.results if r.diff_equivalence is not None)
    assert eq.relation == "INCOMPARABLE"
    assert eq.forward_proved is True
    assert eq.backward_proved is False
    assert eq.separated_proved is False
    assert "forward implication" in eq.note.lower()

    # Diff v1 fallback: evidence_conflict (contradictory proofs downgraded to unknown) -> INCOMPARABLE + all False
    ev_fwd_u = ev_fwd.model_copy(update={"verification": VerificationStatus.UNKNOWN})
    ev_bwd_u = ev_fwd.model_copy(
        update={
            "id": "ev_bwd",
            "verification": VerificationStatus.UNKNOWN,
            "claim": Claim(
                kind=ClaimKind.IMPLICATION,
                direction=ClaimDirection.BASE_TO_HEAD,
                statement="base -> head",
                goal_digest=_d("goal:bwd"),
                subject_ids=[tp.target_id],
            ),
            "artifact_ref": "artifacts/bwd.lean",
            "artifact_digest": _d("art:bwd"),
            "proof": _receipt(tp.target_id, label="bwd"),
        }
    )
    ev_sep_u = ev_fwd.model_copy(
        update={
            "id": "ev_sep",
            "verification": VerificationStatus.UNKNOWN,
            "claim": Claim(
                kind=ClaimKind.SEPARATION,
                statement="not (head <-> base)",
                goal_digest=_d("goal:sep"),
                subject_ids=[tp.target_id],
            ),
            "artifact_ref": "artifacts/sep.lean",
            "artifact_digest": _d("art:sep"),
            "proof": _receipt(tp.target_id, label="sep"),
        }
    )
    chk_conflict = chk_diff.model_copy(
        update={
            "status": CheckStatus.INCOMPLETE,
            "reason_code": "evidence_conflict",
            "reasons": ["contradictory proofs"],
            "evidence_ids": ["ev_fwd", "ev_bwd", "ev_sep"],
        }
    )
    v2_conf = decide_report(
        _build_facts(
            git_base="HEAD~1",
            targets=[tb, th, tp],
            requested_targets=[
                TargetResolution(
                    request_id="req_diff",
                    requested_name="Mod.d",
                    status=TargetResolutionStatus.RESOLVED,
                    matched_ids=[tp.target_id],
                )
            ],
            checks=[chk_conflict],
            evidence=[ev_fwd_u, ev_bwd_u, ev_sep_u],
        ),
        resolve_effective_policy(command="diff"),
    )
    eq_c = next(r.diff_equivalence for r in project_v1(v2_conf).results if r.diff_equivalence is not None)
    assert eq_c.relation == "INCOMPARABLE"
    assert eq_c.evidence_conflict is True
    assert not eq_c.forward_proved and not eq_c.backward_proved and not eq_c.separated_proved


def test_coverage_consume_downgrades_non_l2_incomplete_and_legacy_unverified(tmp_path: Path) -> None:
    lean_file = tmp_path / "Cov.lean"
    lean_file.write_text(
        "/-- blueprint:thm:a -/\ntheorem thm_a : True := trivial\n",
        encoding="utf-8",
    )
    paper_file = tmp_path / "paper.tex"
    paper_file.write_text(
        "\\begin{theorem}\\label{thm:a}\\lean{Cov.thm_a} Trivial truth.\\end{theorem}\n",
        encoding="utf-8",
    )
    t1 = _decl_target("Cov.thm_a", path="Cov.lean")
    chk_w = CheckRun(
        check_id="cw",
        check_kind="verify.negation",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.INCOMPLETE,
        execution_source=ExecutionSource.LIVE,
        reason_code="timeout",
        reasons=["timeout"],
        attempts=1,
    )
    v2_inc = decide_report(
        _build_facts(targets=[t1], checks=[chk_w]),
        resolve_effective_policy(command="audit", fail_on="none"),
    )
    cov = consume(v2_inc, lean_file, paper_path=paper_file)
    assert isinstance(cov, CoverageReport)
    assert cov.completeness == "incomplete"
    assert cov.request_ok is True
    assert cov.exit_code == 0
    assert cov.items
    assert cov.items[0].state == "Partial"
    md = render_coverage_markdown(cov)
    assert "Completeness" in md and "incomplete" in md
    buf = StringIO()
    render_coverage_terminal(cov, console=Console(file=buf, force_terminal=False, width=120))
    assert "incomplete" in buf.getvalue().lower()

    ev_k = Evidence(
        id="ev_cov_k",
        check_id="ck_cov",
        target_ids=[t1.target_id],
        kind=EvidenceKind.KERNEL,
        claim=Claim(
            kind=ClaimKind.NEGATION,
            statement="¬P",
            goal_digest=_d("goal:r1"),
            subject_ids=[t1.target_id],
        ),
        context_digest=_d("ctx_cov_k"),
        verification=VerificationStatus.VERIFIED,
        artifact_ref="artifacts/cov.lean",
        artifact_digest=_d("art:cov"),
        proof=_receipt(t1.target_id),
        detail=ProofDetail(obligation="negation"),
    )
    chk_k = CheckRun(
        check_id="ck_cov",
        check_kind="verify.negation",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=1,
        evidence_ids=["ev_cov_k"],
    )
    v2_leg = import_v2_readonly(
        dump_audit_report_v2(
            decide_report(
                _build_facts(targets=[t1], checks=[chk_k], evidence=[ev_k]),
                resolve_effective_policy(command="audit"),
            )
        )
    )
    cov_leg = consume(v2_leg, lean_file, paper_path=paper_file)
    assert cov_leg.legacy_unverified is True
    assert cov_leg.items[0].state == "Partial"


def test_action_yml_contract_exposes_format_and_outputs_without_masking_exit_code() -> None:
    action_text = Path("action.yml").read_text(encoding="utf-8")
    for required_input in (
        "format:",
        "json-output:",
        "html-output:",
        "blueprint-output:",
        "sarif-output:",
        "markdown-output:",
    ):
        assert required_input in action_text
    for required_output in (
        "json-file:",
        "html-file:",
        "blueprint-file:",
        "sarif-file:",
        "markdown-file:",
    ):
        assert required_output in action_text
    assert 'ARGS+=(--format "${{ inputs.format }}")' in action_text
    assert 'ARGS+=(--json-out "${{ inputs.json-output }}")' in action_text
    assert 'ARGS+=(--html-out "${{ inputs.html-output }}")' in action_text
    assert 'ARGS+=(--blueprint-out "${{ inputs.blueprint-output }}")' in action_text
    run_lines = [ln.strip() for ln in action_text.splitlines() if "uv tool run" in ln and "lean-faith" in ln]
    assert len(run_lines) == 1
    assert "|| true" not in run_lines[0]
    assert not re.search(r";\s*exit\s+0", run_lines[0])


def test_blueprint_never_guesses_unbound_node() -> None:
    v1 = AuditReport(
        target="Test.lean",
        results=[
            DeclAuditResult(
                decl_name="thm_a",
                file_path="Test.lean",
                lifecycle_stage="post-proof",
                fingerprint="fp",
                pretty_type="True",
                blueprint_node_id=None,
                probe_status="skipped",
            )
        ],
    )
    bp = json.loads(
        render_blueprint_summary(
            v1,
            blueprint_nodes=[
                BlueprintNode(
                    node_id="thm:a",
                    title="A",
                    informal_text="a",
                    lean_decls=("thm_a",),
                )
            ],
        )
    )
    assert bp["nodes"][0]["status"] == "UNAUDITED"
    assert bp["nodes"][0]["finding_count"] == 0
    assert len(bp["unmapped_declarations"]) == 1
    assert bp["unmapped_declarations"][0]["decl_name"] == "thm_a"


# ---------------------------------------------------------------------------
# 3. Real Lean 4.34.1 + temp Git repo + local LLM stub integration tests
# ---------------------------------------------------------------------------


@pytest.mark.skipif(
    shutil.which("git") is None or shutil.which("lean") is None,
    reason="git or lean binary not available",
)
@pytest.mark.slow
def test_real_lean_c2_b3_diff_partial_failure_and_cli_parity(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo = _init_git_diff_repo(tmp_path / "diff_repo")

    def _drop_weaker_sep(*args, **kwargs):
        env_d, recs, snips = orig_collect(*args, **kwargs)
        recs2 = {k: dict(v) for k, v in recs.items()}
        if "weaker" in recs2 and "SEPARATION" in recs2["weaker"]:
            del recs2["weaker"]["SEPARATION"]
        return env_d, recs2, snips

    req_clean = AuditRequest(
        mode="diff",
        target=repo,
        repo_dir=repo,
        git_base="HEAD~1",
        config=AuditConfig(
            run_probes=False,
            run_llm=False,
            use_cache=False,
            check_diff_equiv=True,
            cache_dir=tmp_path / "clean_cache",
            retention=RetentionPolicy.REPLAY_ALLOWED,
        ),
    )
    clean_v2, clean_v1 = audit_v2_with_v1(req_clean, resolve_effective_policy(command="diff"))
    assert not any(e.code.startswith("contract:") for e in clean_v2.errors)
    clean_proj = project_v1(clean_v2, base_v1=clean_v1)
    by_name_clean = {r.decl_name: r for r in clean_proj.results}
    assert by_name_clean["weaker"].diff_equivalence is not None
    assert by_name_clean["weaker"].diff_equivalence.relation == "WEAKER"
    assert by_name_clean["stronger"].diff_equivalence is not None
    assert by_name_clean["stronger"].diff_equivalence.relation == "STRONGER"
    assert any(f.rule_id == "LSG207" and f.severity == Severity.CRITICAL for f in by_name_clean["change"].findings)

    monkeypatch.setattr("lean_faith.equiv._collect_diff_kernel_receipts", _drop_weaker_sep)
    monkeypatch.setattr("lean_faith.pipeline._persist_proof_artifact", orig_persist)
    runner = CliRunner()
    for tag, extra_flags, exp_code in [
        ("crit", ["--fail-on", "critical"], 1),
        ("inc3", ["--fail-on", "none", "--fail-on-incomplete"], 3),
    ]:
        exits = []
        for fmt in ("v1", "v2"):
            jout = tmp_path / f"diff_{tag}_{fmt}.json"
            mdout = tmp_path / f"diff_{tag}_{fmt}.md"
            sout = tmp_path / f"diff_{tag}_{fmt}.sarif"
            hout = tmp_path / f"diff_{tag}_{fmt}.html"
            bpout = tmp_path / f"diff_{tag}_{fmt}.bp.json"
            res = runner.invoke(
                app,
                [
                    "diff",
                    "--base",
                    "HEAD~1",
                    "--repo",
                    str(repo),
                    "--no-llm",
                    "--format",
                    fmt,
                    "--json-out",
                    str(jout),
                    "--markdown-out",
                    str(mdout),
                    "--sarif-out",
                    str(sout),
                    "--html-out",
                    str(hout),
                    "--blueprint-out",
                    str(bpout),
                    *extra_flags,
                    "-q",
                ],
            )
            exits.append(res.exit_code)
            assert res.exit_code == exp_code, f"{tag}/{fmt}: {res.output}"
            if fmt == "v2":
                v2_doc = parse_audit_report_v2(jout.read_text(encoding="utf-8"), trust_mode="live_verifier")
                assert not any(e.code.startswith("contract:") for e in v2_doc.errors)
                assert v2_doc.decision.exit_code == exp_code
                assert v2_doc.decision.completeness == CompletenessStatus.INCOMPLETE
            else:
                v1_doc = AuditReport.model_validate_json(jout.read_text(encoding="utf-8"))
                by_nm = {r.decl_name: r for r in v1_doc.results}
                assert by_nm["weaker"].diff_equivalence is not None
                assert by_nm["weaker"].diff_equivalence.relation == "INCOMPARABLE"
                f_w = next(f for f in by_nm["weaker"].findings if f.rule_id == "LSG207")
                assert f_w.machine_verified is False and "strictly" not in f_w.title.lower()
                f_s = next(f for f in by_nm["stronger"].findings if f.rule_id == "LSG207")
                assert f_s.machine_verified is True
                assert any("[diff:incomplete]" in e for e in v1_doc.errors)

            sarif = json.loads(sout.read_text(encoding="utf-8"))
            sarif_rules = {r["ruleId"] for r in sarif["runs"][0]["results"]}
            assert {"LSG207", "LSG900"}.issubset(sarif_rules)
            assert sarif["runs"][0]["properties"]["exit_code"] == exp_code
            assert "INCOMPLETE" in mdout.read_text(encoding="utf-8")
            assert "LSG207" in hout.read_text(encoding="utf-8")
            bp = json.loads(bpout.read_text(encoding="utf-8"))
            assert bp["completeness"] == "incomplete"
        assert exits == [exp_code, exp_code]


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_real_lean_joint_root_cold_hot_timeout_parity(tmp_path: Path) -> None:
    lean_file = tmp_path / "Joint.lean"
    lean_file.write_text(
        "theorem partA (n : Nat) : n < n + 1 := by omega\n"
        "theorem partB (a b : Nat) : a - b + b = a := by sorry\n",
        encoding="utf-8",
    )
    cache_dir = tmp_path / "joint_cache"
    policy = resolve_effective_policy(command="audit", fail_on="high", fail_on_incomplete=True)
    cfg = AuditConfig(
        roots=["partA", "partB"],
        run_probes=False,
        run_llm=True,
        verify_witness=True,
        use_cache=True,
        cache_dir=cache_dir,
        retention=RetentionPolicy.REPLAY_ALLOWED,
        inline_spec="partA: n < n+1; partB: a - b + b = a over integers",
    )

    def _responses():
        return [
            ({"blind_translation": "partA says n < n+1; partB says a - b + b = a"}, 100, 20),
            (
                {
                    "verdict": "MISFORMALIZED",
                    "sci_category": "S-NatSubTruncation",
                    "summary": "partB fails on Nat because subtraction truncates at 0.",
                    "diverging_witness": {
                        "object_description": "partB at a = 0, b = 1",
                        "lean_truth_value": "False",
                        "informal_truth_value": "True",
                        "optional_lean_example": "example : ¬ (∀ a b : Nat, a - b + b = a) := by intro h; have := h 0 1; omega",
                    },
                },
                200,
                40,
            ),
        ]

    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")),
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=_responses()) as call_mock,
    ):
        cold_v2, cold_v1 = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg), policy)
        assert call_mock.call_count == 2
        cold_proj = project_v1(cold_v2, base_v1=cold_v1)
        assert cold_proj.results[0].llm_verdict.candidate_member == "partB"
        assert cold_proj.results[0].llm_verdict.diverging_witness is not None
        assert cold_proj.results[0].llm_verdict.diverging_witness.kernel_verified is True
        f301_cold = next(f for f in cold_proj.results[0].findings if f.rule_id == "LSG301")
        assert f301_cold.machine_verified is True
        assert "partB" in (f301_cold.evidence or "") or "partB" in f301_cold.detail

        call_mock.reset_mock()
        call_mock.side_effect = AssertionError("hot replay must not call LLM")
        hot_v2, hot_v1 = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg), policy)
        assert call_mock.call_count == 0
        hot_proj = project_v1(hot_v2, base_v1=hot_v1)
        assert hot_proj.results[0].llm_verdict.cached is True
        assert hot_proj.results[0].llm_verdict.prompt_tokens == 0
        assert hot_proj.results[0].llm_verdict.historical_prompt_tokens == 300
        assert any(f.rule_id == "LSG301" and f.machine_verified for f in hot_proj.results[0].findings)

        def _fake_timeout(*, decl, file_path, witness, target_ref=None, check_id=None, **kwargs):
            tid = target_ref.target_id if target_ref is not None else f"decl:{decl.declName}"
            cid = check_id or f"chk_verify_{tid}"
            eid = f"ev_{cid}_timeout"
            ctx = canonical_digest({"tid": tid}, namespace="check_ctx")
            batch = CheckBatch(
                checks=[
                    CheckRun(
                        check_id=cid,
                        check_kind="verify.negation",
                        target_ids=[tid],
                        layer=CheckLayer.L3_WITNESS,
                        required=True,
                        status=CheckStatus.INCOMPLETE,
                        execution_source=ExecutionSource.LIVE,
                        reason_code="timeout",
                        reasons=["Lean verification timed out"],
                        attempts=1,
                        evidence_ids=[eid],
                    )
                ],
                evidence=[
                    Evidence(
                        id=eid,
                        check_id=cid,
                        target_ids=[tid],
                        kind=EvidenceKind.KERNEL,
                        claim=Claim(kind=ClaimKind.NEGATION, statement="Verification timed out", subject_ids=[tid]),
                        context_digest=ctx,
                        verification=VerificationStatus.UNKNOWN,
                        detail=ProofDetail(obligation="negation", failure_code="timeout"),
                    )
                ],
            )
            return batch, False, "Verification timed out", None

        with patch("lean_faith.llm_auditor.verify_witness_with_receipt", side_effect=_fake_timeout):
            to_v2, to_v1 = audit_v2_with_v1(AuditRequest(target=lean_file, config=cfg), policy)

        assert call_mock.call_count == 0
        assert to_v2.decision.completeness == CompletenessStatus.INCOMPLETE
        assert to_v2.decision.exit_code == 1
        to_proj = project_v1(to_v2, base_v1=to_v1)
        assert to_proj.results[0].probe_status == "skipped"
        assert not any(f.rule_id == "LSG301" for f in to_proj.results[0].findings)
        f302 = next(f for f in to_proj.results[0].findings if f.rule_id == "LSG302")
        assert f302.machine_verified is False
        assert to_proj.results[0].llm_verdict.diverging_witness is not None
        assert to_proj.results[0].llm_verdict.diverging_witness.kernel_verified is False

        sarif = json.loads(render_sarif(to_proj, report_v2=to_v2))
        assert {"LSG302", "LSG900"}.issubset({r["ruleId"] for r in sarif["runs"][0]["results"]})
        assert "INCOMPLETE" in _render_terminal_text(to_proj, to_v2)
        assert "INCOMPLETE" in render_markdown(to_proj, report_v2=to_v2)
        assert "INCOMPLETE" in render_html(to_proj, report_v2=to_v2)
        assert json.loads(render_blueprint_summary(to_proj, report_v2=to_v2))["completeness"] == "incomplete"


# ---------------------------------------------------------------------------
# 4. E1 acceptance-fix regressions
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_external_gate_ambiguous_unmatched_and_exact_scope_parity(tmp_path: Path) -> None:
    """Ambiguous/unmatched external findings stay on a dedicated scope row across all outputs."""
    import asyncio

    from lean_faith.ecosystem import GateExecResult

    def _run_both(order: tuple[str, str], payload_rows: list[dict[str, object]], tag: str):
        src = tmp_path / f"Both_{tag}.lean"
        defs = {
            "A.ltSucc": "theorem A.ltSucc : True := trivial\n",
            "B.ltSucc": "theorem B.ltSucc : True := trivial\n",
        }
        src.write_text(defs[order[0]] + defs[order[1]], encoding="utf-8")
        gate = GateExecResult(
            tool="axiom-audit",
            exit_code=1,
            payload=json.dumps(payload_rows),
        )
        req = AuditRequest(
            target=src,
            config=AuditConfig(
                run_probes=False,
                run_llm=False,
                with_axiom_audit=True,
                use_cache=False,
                cache_dir=tmp_path / f"ext_cache_{tag}",
            ),
        )
        policy = resolve_effective_policy(command="audit", fail_on="high")
        with patch("lean_faith.pipeline.run_axiom_audit_gate_result", return_value=gate):
            v2, v1 = audit_v2_with_v1(req, policy)
        # Feed the exact same sealed (v2, v1) through MCP audit_declaration serialization
        # (audit_declaration's fixed v1 signature does not expose with_axiom_audit).
        srv = build_mcp_server(output_format="v1")
        with patch("lean_faith.mcp_server.audit_v2_with_v1", return_value=(v2, v1)):
            mcp_res = asyncio.run(
                srv.call_tool(
                    "audit_declaration",
                    {"file_path": str(src)},
                )
            )
        content = mcp_res[0] if isinstance(mcp_res, list) else mcp_res[0][0]
        mcp_payload = json.loads(content.text)
        return src, v2, v1, mcp_payload

    def _check_unattributed(order: tuple[str, str], decl_hit: str, expected_reason: str, tag: str):
        src, v2, v1, mcp_payload = _run_both(
            order,
            [{"declaration": decl_hit, "axioms": ["badAx"]}],
            tag,
        )
        assert any(d.code == expected_reason for d in v2.errors)
        # Original v1 had no attribution on either declaration row.
        orig_by_name = {r.decl_name: r for r in v1.results}
        assert not any(f.rule_id == "EXT-AXIOM" for f in orig_by_name["A.ltSucc"].findings)
        assert not any(f.rule_id == "EXT-AXIOM" for f in orig_by_name["B.ltSucc"].findings)

        for label, proj in (("with_base", project_v1(v2, base_v1=v1)), ("no_base", project_v1(v2))):
            by_name = {r.decl_name: r for r in proj.results}
            assert not any(f.rule_id == "EXT-AXIOM" for f in by_name["A.ltSucc"].findings), label
            assert not any(f.rule_id == "EXT-AXIOM" for f in by_name["B.ltSucc"].findings), label
            scope_row = by_name["<scope:external.axiom_audit>"]
            assert scope_row.file_path == ""
            ext_f = [f for f in scope_row.findings if f.rule_id == "EXT-AXIOM"]
            assert len(ext_f) == 1
            assert ext_f[0].severity == Severity.CRITICAL
            assert ext_f[0].machine_verified is False
            assert expected_reason in (ext_f[0].evidence or "") or expected_reason in ext_f[0].detail

        proj = project_v1(v2, base_v1=v1)
        sarif = json.loads(render_sarif(proj, report_v2=v2))
        ext_sarif = [r for r in sarif["runs"][0]["results"] if r["ruleId"] == "EXT-AXIOM"]
        assert len(ext_sarif) == 1
        assert "physicalLocation" not in ext_sarif[0]["locations"][0]
        assert ext_sarif[0]["locations"][0]["logicalLocations"][0]["kind"] == "scope"
        assert ext_sarif[0]["properties"]["declaration"] is None
        assert ext_sarif[0]["properties"]["unattributed"] is True
        assert ext_sarif[0]["properties"]["unattributed_reason"] == expected_reason
        assert ext_sarif[0]["properties"]["scope"] == "external.axiom_audit"

        md = render_markdown(proj, report_v2=v2)
        assert "SCOPE / UNATTRIBUTED" in md
        assert expected_reason in md

        bp = json.loads(
            render_blueprint_summary(
                proj,
                blueprint_nodes=[
                    BlueprintNode(node_id="thm:a", title="A", informal_text="a", lean_decls=("A.ltSucc",)),
                    BlueprintNode(node_id="thm:b", title="B", informal_text="b", lean_decls=("B.ltSucc",)),
                ],
                report_v2=v2,
            )
        )
        assert all(n["finding_count"] == 0 for n in bp["nodes"])
        scope_unmapped = [u for u in bp["unmapped_declarations"] if u["decl_name"] == "<scope:external.axiom_audit>"]
        assert len(scope_unmapped) == 1
        assert scope_unmapped[0]["unattributed"] is True
        assert scope_unmapped[0]["unattributed_reason"] == expected_reason

        # MCP audit_declaration returns the same scoped unattributed row.
        mcp_by_name = {r["decl_name"]: r for r in mcp_payload["results"]}
        assert not any(f["rule_id"] == "EXT-AXIOM" for f in mcp_by_name["A.ltSucc"]["findings"])
        assert not any(f["rule_id"] == "EXT-AXIOM" for f in mcp_by_name["B.ltSucc"]["findings"])
        assert mcp_by_name["<scope:external.axiom_audit>"]["file_path"] == ""
        mcp_ext = [f for f in mcp_by_name["<scope:external.axiom_audit>"]["findings"] if f["rule_id"] == "EXT-AXIOM"]
        assert len(mcp_ext) == 1 and mcp_ext[0]["machine_verified"] is False
        assert expected_reason in (mcp_ext[0].get("evidence") or "")
        return proj.decision if hasattr(proj, "decision") else v2.decision

    # Ambiguous short name: order-invariant
    d_amb_1 = _check_unattributed(("A.ltSucc", "B.ltSucc"), "ltSucc", "external_ambiguous_target", "amb1")
    d_amb_2 = _check_unattributed(("B.ltSucc", "A.ltSucc"), "ltSucc", "external_ambiguous_target", "amb2")
    assert d_amb_1.max_severity == d_amb_2.max_severity == Severity.CRITICAL
    assert d_amb_1.exit_code == d_amb_2.exit_code

    # Unmatched name: order-invariant
    d_unm_1 = _check_unattributed(("A.ltSucc", "B.ltSucc"), "C.ltSucc", "external_unmatched_target", "unm1")
    d_unm_2 = _check_unattributed(("B.ltSucc", "A.ltSucc"), "C.ltSucc", "external_unmatched_target", "unm2")
    assert d_unm_1.max_severity == d_unm_2.max_severity == Severity.CRITICAL
    assert d_unm_1.exit_code == d_unm_2.exit_code

    # Control: exact hit B.ltSucc (alone and alongside unmatched C.ltSucc) stays ONLY on B.ltSucc.
    _, v2_exact, v1_exact, _ = _run_both(
        ("A.ltSucc", "B.ltSucc"),
        [{"declaration": "B.ltSucc", "axioms": ["badAx"]}],
        "exact",
    )
    exact_by_name = {r.decl_name: r for r in project_v1(v2_exact, base_v1=v1_exact).results}
    assert "<scope:external.axiom_audit>" not in exact_by_name
    assert not any(f.rule_id == "EXT-AXIOM" for f in exact_by_name["A.ltSucc"].findings)
    assert any(f.rule_id == "EXT-AXIOM" and f.machine_verified for f in exact_by_name["B.ltSucc"].findings)

    _, v2_mix, v1_mix, _ = _run_both(
        ("A.ltSucc", "B.ltSucc"),
        [
            {"declaration": "B.ltSucc", "axioms": ["badAx"]},
            {"declaration": "C.ltSucc", "axioms": ["badAx"]},
        ],
        "mixed",
    )
    mix_by_name = {r.decl_name: r for r in project_v1(v2_mix, base_v1=v1_mix).results}
    assert not any(f.rule_id == "EXT-AXIOM" for f in mix_by_name["A.ltSucc"].findings)
    assert any(f.rule_id == "EXT-AXIOM" and f.machine_verified for f in mix_by_name["B.ltSucc"].findings)
    assert any(
        f.rule_id == "EXT-AXIOM" and not f.machine_verified and "external_unmatched_target" in (f.evidence or "")
        for f in mix_by_name["<scope:external.axiom_audit>"].findings
    )


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_numeric_check_usage_projection_cold_hot_single_and_joint(tmp_path: Path) -> None:
    """Compatibility projection sums unique L3-llm + numeric.falsify calls/tokens with cold/hot parity."""
    src = tmp_path / "NumTest.lean"
    src.write_text(
        "def Real.exp (x : Nat) := x\n"
        "def f1 (x : Nat) := Real.exp x\n"
        "def f2 (x : Nat) := f1 x\n"
        "theorem claim (x : Nat) : f2 x = f1 x \u2227 f1 x = Real.exp x := by constructor <;> rfl\n"
        "theorem other : True := trivial\n",
        encoding="utf-8",
    )

    def _run(*, roots: list[str] | None, decl_name: str | None, use_cache: bool, cache_dir: Path, resps):
        seq = list(resps)
        calls = {"n": 0}

        def _fake(_c, **_kw):
            idx = calls["n"]
            calls["n"] += 1
            return seq[idx]

        cfg = AuditConfig(
            run_probes=False,
            run_llm=True,
            numeric_check=True,
            use_cache=use_cache,
            cache_dir=cache_dir,
            retention=RetentionPolicy.REPLAY_ALLOWED if use_cache else RetentionPolicy.DIGEST_ONLY,
            inline_spec="identity",
            model="fake-model",
            roots=roots or [],
            decl_name=decl_name,
        )
        policy = resolve_effective_policy(command="audit", fail_on="high", fail_on_incomplete=True)
        with (
            patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(object(), "fake-model")),
            patch("lean_faith.llm_auditor._call_openai_json", side_effect=_fake),
        ):
            return audit_v2_with_v1(AuditRequest(target=src, config=cfg), policy)

    cold_resps = [
        ({"blind_translation": "identity"}, 10, 5),
        ({"verdict": "ALIGNED", "summary": "ok"}, 20, 6),
        ({"evaluable": False, "reason": "symbolic_only"}, 30, 7),
    ]
    hot_resps = [({"evaluable": False, "reason": "symbolic_only"}, 30, 7)]

    for label, roots, decl_name in (
        ("single", None, "claim"),
        ("joint", ["claim", "other"], None),
    ):
        cdir = tmp_path / f"num_{label}"
        v2_c, v1_c = _run(roots=roots, decl_name=decl_name, use_cache=True, cache_dir=cdir, resps=cold_resps)
        for p_mode, proj in (("with_base", project_v1(v2_c, base_v1=v1_c)), ("no_base", project_v1(v2_c))):
            lv = proj.results[0].llm_verdict
            assert (lv.model_calls, lv.prompt_tokens, lv.completion_tokens) == (3, 60, 18), (label, p_mode, lv)
            assert lv.cached is False
            assert lv.historical_prompt_tokens is None and lv.historical_completion_tokens is None

        v2_h, v1_h = _run(roots=roots, decl_name=decl_name, use_cache=True, cache_dir=cdir, resps=hot_resps)
        for p_mode, proj in (("with_base", project_v1(v2_h, base_v1=v1_h)), ("no_base", project_v1(v2_h))):
            lv = proj.results[0].llm_verdict
            assert (lv.model_calls, lv.prompt_tokens, lv.completion_tokens) == (1, 30, 7), (label, p_mode, lv)
            assert lv.cached is False
            assert (lv.historical_prompt_tokens, lv.historical_completion_tokens) == (30, 11), (label, p_mode, lv)

    # Pure cache hit with unknown historical usage + Lean witness attempts excluded + dedup by check_id.
    t1 = _decl_target("Mod.u", path="Mod.lean")
    chk_cache_unknown = CheckRun(
        check_id="c_llm_u",
        check_kind="llm.audit",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_LLM,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.CACHE,
        attempts=0,
        usage=Usage(new_input=0, new_output=0, historical_input=None, historical_output=None),
    )
    chk_lean = CheckRun(
        check_id="c_wit_u",
        check_kind="verify.negation",
        target_ids=[t1.target_id],
        layer=CheckLayer.L3_WITNESS,
        required=True,
        status=CheckStatus.COMPLETED,
        execution_source=ExecutionSource.LIVE,
        attempts=5,
    )
    v2_unk = decide_report(
        _build_facts(targets=[t1], checks=[chk_cache_unknown, chk_lean]),
        resolve_effective_policy(command="audit"),
    )
    lv_unk = project_v1(v2_unk).results[0].llm_verdict
    assert lv_unk.cached is True
    assert lv_unk.model_calls == 0
    assert (lv_unk.prompt_tokens, lv_unk.completion_tokens) == (0, 0)
    assert lv_unk.historical_prompt_tokens is None
    assert lv_unk.historical_completion_tokens is None


def test_historical_import_wire_validation_base_isolation_and_provenance() -> None:
    """Enforce A1 wire contract on import, strip certs in all import paths, isolate base_v1."""
    from test_result_contract import (
        build_joint_second_member_candidate_fixture,
        build_minimal_complete_report,
    )

    from lean_faith.audit_result import ContractValidationError

    minimal = build_minimal_complete_report()
    raw_dict = json.loads(dump_audit_report_v2(minimal))

    # 3a. Missing nullable wire key rejected identically to A1.
    missing_empty = dict(raw_dict)
    del missing_empty["empty_reason"]
    with pytest.raises(ContractValidationError):
        parse_audit_report_v2(json.dumps(missing_empty))
    with pytest.raises(ContractValidationError):
        import_v2_readonly(json.dumps(missing_empty))

    # 3a. Major version 9.0 raises ContractValidationError (never raw ValidationError).
    bad_ver = dict(raw_dict)
    bad_ver["schema_version"] = "9.0"
    with pytest.raises(ContractValidationError):
        import_v2_readonly(json.dumps(bad_ver))

    # 3a. Duplicate keys & non-finite numbers rejected.
    dup_json = '{"schema_version":"2.0","schema_version":"2.0"}'
    with pytest.raises(ContractValidationError):
        import_v2_readonly(dup_json)
    with pytest.raises(ContractValidationError):
        import_v2_readonly({"schema_version": "2.0", "bad": float("nan")})

    # 3c. Clean historical v2 report without verified evidence still gets legacy_unverified=True.
    imp_clean = import_v2_readonly(dump_audit_report_v2(minimal))
    assert extract_display_status(imp_clean)["legacy_unverified"] is True
    assert imp_clean.decision.completeness == CompletenessStatus.COMPLETE
    assert imp_clean.decision.exit_code == 0
    assert any("legacy_unverified" in e for e in project_v1(imp_clean).errors)

    # 3b. base_v1 injected diff_equivalence / fix_equivalence MUST NOT be copied without v2 proof.
    base_clean = project_v1(minimal)
    forged_eq = EquivalenceResult(
        relation="WEAKER",
        backward_proved=True,
        separated_proved=True,
        backward_qualified=True,
        separation_qualified=True,
    )
    poisoned_row = base_clean.results[0].model_copy(
        update={
            "diff_equivalence": forged_eq,
            "llm_verdict": base_clean.results[0].llm_verdict.model_copy(
                update={"ran": True, "verdict": "MISFORMALIZED", "fix_equivalence": forged_eq}
            ),
        }
    )
    poisoned_base = base_clean.model_copy(update={"results": [poisoned_row]})
    proj_poison = project_v1(minimal, base_v1=poisoned_base)
    assert proj_poison.results[0].diff_equivalence is None
    assert proj_poison.results[0].llm_verdict.fix_equivalence is None

    # 3c. project_v1(report, imported=True) strips LSG301 & certified wording without mutating caller.
    joint_done, _cand = build_joint_second_member_candidate_fixture(verify_status=CheckStatus.COMPLETED)
    before_dump = joint_done.model_dump(mode="json")
    live_proj = project_v1(joint_done)
    assert any(f.rule_id == "LSG301" and f.machine_verified for f in live_proj.results[0].findings)

    imp_proj = project_v1(joint_done, imported=True)
    assert joint_done.model_dump(mode="json") == before_dump
    assert not any(f.rule_id == "LSG301" for f in imp_proj.results[0].findings)
    assert not any("verified negation" in f.title.lower() for f in imp_proj.results[0].findings)
    assert any("legacy_unverified" in e for e in imp_proj.errors)
    if imp_proj.results[0].llm_verdict.diverging_witness is not None:
        assert imp_proj.results[0].llm_verdict.diverging_witness.kernel_verified is False

    # 3c. project_legacy_v1_readonly neutralizes certified-style titles.
    raw_v1 = AuditReport(
        target="Old.lean",
        results=[
            DeclAuditResult(
                decl_name="old_t",
                file_path="Old.lean",
                lifecycle_stage="post-proof",
                fingerprint="fp",
                pretty_type="True",
                probe_status="complete",
                findings=[
                    Finding(
                        rule_id="LSG301",
                        layer="L3-witness",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-Refute",
                        title="Verified negation of target",
                        detail="claimed verified",
                        machine_verified=True,
                    ),
                    Finding(
                        rule_id="LSG207",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-Diff",
                        title="Head is strictly weaker than base",
                        detail="claimed weaker",
                        machine_verified=True,
                    ),
                ],
            )
        ],
    )
    raw_v1_before = raw_v1.model_dump(mode="json")
    leg = project_legacy_v1_readonly(raw_v1)
    assert raw_v1.model_dump(mode="json") == raw_v1_before
    assert all(not f.machine_verified for f in leg.results[0].findings)
    assert "verified negation" not in leg.results[0].findings[0].title.lower()
    assert "strictly" not in leg.results[0].findings[1].title.lower()
    assert any("legacy_unverified" in e for e in leg.errors)


def test_mcp_check_vacuity_and_negation_skipped_and_partial_extraction(tmp_path: Path) -> None:
    """MCP check_vacuity_and_negation must expose skipped probes and partial extraction."""
    import asyncio

    from lean_faith.ir import DeclIR, DynamicProbeSummary, ProbeOutput

    lean_file = tmp_path / "Demo.lean"
    lean_file.write_text("theorem t : True := trivial\n", encoding="utf-8")
    mock_decl = DeclIR(declName="Demo.t", kind="theorem", prettyType="True")
    expected_v1_keys = {
        "ok",
        "status",
        "probe_status",
        "incomplete_probes",
        "incomplete_reasons",
        "decl_name",
        "probes",
        "findings",
    }

    cases = [
        (
            "skipped",
            ProbeOutput(ok=True, declarations=[mock_decl]),
            DynamicProbeSummary(ran=False, probe_status="skipped"),
            False,
            "INCOMPLETE",
            "incomplete",
            "STATIC_ONLY",
            "dynamic_probes",
        ),
        (
            "partial_extract",
            ProbeOutput(ok=False, error="partial extraction", declarations=[mock_decl]),
            DynamicProbeSummary(ran=True, probe_status="complete", vacuity_checked=True),
            False,
            "ERROR",
            "incomplete",
            "CONFIGURED",
            "extract",
        ),
        (
            "complete_control",
            ProbeOutput(ok=True, declarations=[mock_decl]),
            DynamicProbeSummary(ran=True, probe_status="complete", vacuity_checked=True),
            True,
            "COMPLETE",
            "complete",
            "CONFIGURED",
            None,
        ),
    ]

    for fmt in ("v1", "v2"):
        srv = build_mcp_server(output_format=fmt)
        for _label, probe_out, summary, exp_ok, exp_status, exp_comp, exp_scope, exp_inc_probe in cases:
            with (
                patch("lean_faith.mcp_server.extract_file_ir", return_value=probe_out),
                patch("lean_faith.mcp_server.run_dynamic_probes", return_value=(summary, [])),
            ):
                res_list = asyncio.run(
                    srv.call_tool(
                        "check_vacuity_and_negation",
                        {"file_path": str(lean_file), "decl_name": "Demo.t"},
                    )
                )
            content = res_list[0] if isinstance(res_list, list) else res_list[0][0]
            payload = json.loads(content.text)
            assert payload["ok"] is exp_ok
            assert payload["status"] == exp_status
            if exp_inc_probe is not None:
                assert exp_inc_probe in payload["incomplete_probes"]
                assert payload["incomplete_reasons"]
            if fmt == "v1":
                assert set(payload.keys()) == expected_v1_keys
            else:
                assert payload["completeness"] == exp_comp
                assert payload["scope"] == exp_scope


def test_diff_equivalence_rejects_cross_env_and_cross_context_and_clears_sa_pass() -> None:
    """Addendum regression: reject cross-env/cross-context proofs, revoke LSG207 certs, clear SA fields."""
    from test_result_contract import build_diff_pair_samples

    from lean_faith.audit_result import (
        Disposition,
        assert_valid_audit_report_v2,
        recompute_decision_from_dispositions,
    )
    from lean_faith.report_compat import _derive_diff_equivalence_from_v2, _strip_equiv_cert

    _, sample_sep = build_diff_pair_samples()
    pair = next(t for t in sample_sep.targets if t.kind.value == "diff_pair")
    base_sep_ev = sample_sep.evidence[0]
    base_sep_fnd = sample_sep.findings[0]
    base_env = base_sep_ev.proof.environment_digest
    other_env = _d("env_other_lean")
    base_ctx = base_sep_ev.context_digest
    other_ctx = _d("ctx_other_diff")

    def _mk_rel_ev(
        eid: str,
        claim_kind: ClaimKind,
        direction: ClaimDirection,
        *,
        env_digest: str = base_env,
        ctx_digest: str = base_ctx,
        statement: str,
        target_ids: list[str] | None = None,
    ) -> Evidence:
        goal_d = _d(f"goal:{eid}")
        proof = base_sep_ev.proof.model_copy(
            update={
                "goal_digest": goal_d,
                "environment_digest": env_digest,
                "proof_term_digest": _d(f"term:{eid}"),
                "checker_digest": _d(f"checker:{eid}"),
            }
        )
        tids = list(target_ids) if target_ids is not None else [pair.target_id]
        return base_sep_ev.model_copy(
            update={
                "id": eid,
                "check_id": "chk_diff_equiv",
                "target_ids": tids,
                "context_digest": ctx_digest,
                "claim": Claim(
                    kind=claim_kind,
                    direction=direction,
                    statement=statement,
                    goal_digest=goal_d,
                    subject_ids=tids,
                ),
                "artifact_ref": f"artifacts/{eid}.lean",
                "artifact_digest": _d(f"art:{eid}"),
                "proof": proof,
                "detail": ProofDetail(obligation=statement),
            }
        )

    def _build_report(
        evs: list[Evidence],
        *,
        findings: list[FindingV2] | None = None,
        reason_code: str | None = None,
        status: CheckStatus = CheckStatus.COMPLETED,
    ):
        fnds = list(findings) if findings is not None else []
        chk = CheckRun(
            check_id="chk_diff_equiv",
            check_kind="diff.equiv",
            target_ids=[pair.target_id],
            layer=CheckLayer.L2_PROBE,
            required=True,
            status=status,
            execution_source=ExecutionSource.LIVE,
            reason_code=reason_code,
            reasons=[reason_code] if reason_code else [],
            attempts=1,
            evidence_ids=[ev.id for ev in evs],
        )
        tr = TargetResult(
            target_id=pair.target_id,
            check_ids=[chk.check_id],
            finding_ids=[f.finding_id for f in fnds],
            alignment=AlignmentStatus.NOT_REQUESTED,
        )
        disps = [
            Disposition(
                finding_id=f.finding_id,
                action=DispositionAction.KEEP,
                effective_severity=f.severity,
            )
            for f in fnds
        ]
        facts = AuditFacts(
            run_id=sample_sep.run_id,
            provenance=sample_sep.provenance,
            requested_targets=list(sample_sep.requested_targets),
            targets=list(sample_sep.targets),
            checks=[chk],
            evidence=evs,
            findings=fnds,
            results=[tr],
            errors=list(sample_sep.errors),
        )
        dec = recompute_decision_from_dispositions(facts, sample_sep.policy, disps)
        return sample_sep.model_copy(
            update={
                "checks": [chk],
                "evidence": evs,
                "findings": fnds,
                "results": [tr],
                "decision": dec,
            }
        )

    stale_base_v1 = AuditReport(
        target="src/Spec.lean",
        results=[
            DeclAuditResult(
                decl_name="Spec.thm",
                file_path="src/Spec.lean",
                lifecycle_stage="post-proof",
                fingerprint=pair.snapshot,
                pretty_type="True",
                probe_status="complete",
                diff_equivalence=EquivalenceResult(
                    relation="EQUIVALENT",
                    forward_proved=True,
                    backward_proved=True,
                    sa_pass=True,
                    sa_pass_soft=1.0,
                    shadow_results=[True],
                ),
            )
        ],
    )

    # 1. EQUIVALENT pair: same env+ctx positive vs split_env / split_ctx negative (both orders)
    ev_fwd_same = _mk_rel_ev("ev_fwd", ClaimKind.IMPLICATION, ClaimDirection.HEAD_TO_BASE, statement="H -> B")
    ev_bwd_same = _mk_rel_ev("ev_bwd", ClaimKind.IMPLICATION, ClaimDirection.BASE_TO_HEAD, statement="B -> H")
    ev_bwd_split_env = _mk_rel_ev(
        "ev_bwd", ClaimKind.IMPLICATION, ClaimDirection.BASE_TO_HEAD, env_digest=other_env, statement="B -> H"
    )
    ev_bwd_split_ctx = _mk_rel_ev(
        "ev_bwd", ClaimKind.IMPLICATION, ClaimDirection.BASE_TO_HEAD, ctx_digest=other_ctx, statement="B -> H"
    )

    for order in ([ev_fwd_same, ev_bwd_same], [ev_bwd_same, ev_fwd_same]):
        rep = _build_report(order)
        assert_valid_audit_report_v2(rep, trust_mode="live_verifier")
        eq = project_v1(rep, base_v1=stale_base_v1).results[0].diff_equivalence
        assert eq is not None
        assert eq.relation == "EQUIVALENT"
        assert eq.forward_proved and eq.backward_proved
        assert eq.forward_qualified and eq.backward_qualified
        assert eq.environment_digest == base_env
        assert eq.sa_pass is None and eq.sa_pass_soft is None and eq.shadow_results == []

    for label, ev_list in (
        ("split_env", [ev_fwd_same, ev_bwd_split_env]),
        ("split_env_rev", [ev_bwd_split_env, ev_fwd_same]),
        ("split_ctx", [ev_fwd_same, ev_bwd_split_ctx]),
        ("split_ctx_rev", [ev_bwd_split_ctx, ev_fwd_same]),
    ):
        rep = _build_report(ev_list)
        assert_valid_audit_report_v2(rep, trust_mode="live_verifier")
        eq = project_v1(rep, base_v1=stale_base_v1).results[0].diff_equivalence
        assert eq is not None, label
        assert eq.relation == "INCOMPARABLE", label
        assert not (eq.forward_proved or eq.backward_proved or eq.separated_proved), label
        assert not (eq.forward_qualified or eq.backward_qualified or eq.separation_qualified), label
        assert eq.environment_digest is None, label
        assert eq.direction_receipts == {}, label
        assert eq.direction_proof_receipts == {}, label
        assert eq.sa_pass is None and eq.sa_pass_soft is None and eq.shadow_results == [], label

    # 2. Strict WEAKER / STRONGER: same env+ctx positive vs split_env/split_ctx negative + LSG207 revocation
    for rel_name, dir_ev, sep_title in (
        ("WEAKER", ev_bwd_same, "Modified theorem statement is strictly weaker than base (LSG207)"),
        ("STRONGER", ev_fwd_same, "Modified theorem statement is strictly stronger than base (LSG207)"),
    ):
        ev_sep_same = _mk_rel_ev("ev_sep", ClaimKind.SEPARATION, ClaimDirection.NONE, statement="not (H <-> B)")
        ev_sep_split_env = _mk_rel_ev(
            "ev_sep", ClaimKind.SEPARATION, ClaimDirection.NONE, env_digest=other_env, statement="not (H <-> B)"
        )
        ev_sep_split_ctx = _mk_rel_ev(
            "ev_sep", ClaimKind.SEPARATION, ClaimDirection.NONE, ctx_digest=other_ctx, statement="not (H <-> B)"
        )
        f_sep_strict = base_sep_fnd.model_copy(
            update={"check_id": "chk_diff_equiv", "evidence_ids": ["ev_sep"], "title": sep_title}
        )
        for order in ([dir_ev, ev_sep_same], [ev_sep_same, dir_ev]):
            rep = _build_report(order, findings=[f_sep_strict])
            proj = project_v1(rep, base_v1=stale_base_v1)
            eq = proj.results[0].diff_equivalence
            assert eq is not None and eq.relation == rel_name
            assert proj.results[0].findings[0].machine_verified is True
            assert "strictly" in proj.results[0].findings[0].title.lower()

        for label, order in (
            (f"{rel_name}_split_env", [dir_ev, ev_sep_split_env]),
            (f"{rel_name}_split_env_rev", [ev_sep_split_env, dir_ev]),
            (f"{rel_name}_split_ctx", [dir_ev, ev_sep_split_ctx]),
            (f"{rel_name}_split_ctx_rev", [ev_sep_split_ctx, dir_ev]),
        ):
            rep = _build_report(order, findings=[f_sep_strict])
            proj = project_v1(rep, base_v1=stale_base_v1)
            eq = proj.results[0].diff_equivalence
            assert eq is not None, label
            assert eq.relation == "INCOMPARABLE", label
            assert not (eq.forward_proved or eq.backward_proved or eq.separated_proved), label
            assert not (eq.forward_qualified or eq.backward_qualified or eq.separation_qualified), label
            assert eq.direction_receipts == {} and eq.direction_proof_receipts == {}, label
            assert eq.environment_digest is None, label
            assert proj.results[0].findings[0].machine_verified is False, label
            assert "strictly" not in proj.results[0].findings[0].title.lower(), label

    # 3. Conflict & _strip_equiv_cert clear stale SA fields without mutating input
    stale_eq = EquivalenceResult(
        relation="EQUIVALENT",
        forward_proved=True,
        backward_proved=True,
        separated_proved=False,
        forward_qualified=True,
        backward_qualified=True,
        sa_pass=True,
        sa_pass_soft=1.0,
        shadow_results=[True],
        direction_receipts={"HEAD_TO_BASE": ["propext"]},
        direction_proof_receipts={"HEAD_TO_BASE": {"axioms": ["propext"]}},
        forward_axioms=["propext"],
        backward_axioms=["propext"],
        separation_axioms=["propext"],
        environment_digest=base_env,
    )
    stale_eq_before = stale_eq.model_dump(mode="json")
    stripped = _strip_equiv_cert(stale_eq)
    assert stale_eq.model_dump(mode="json") == stale_eq_before
    assert stripped.relation == "INCOMPARABLE"
    assert stripped.sa_pass is None
    assert stripped.sa_pass_soft is None
    assert stripped.shadow_results == []
    assert stripped.direction_receipts == {}
    assert stripped.direction_proof_receipts == {}
    assert stripped.forward_axioms is None
    assert stripped.backward_axioms is None
    assert stripped.separation_axioms is None
    assert stripped.environment_digest is None
    assert "legacy_unverified" in stripped.note

    ev_sep_same = _mk_rel_ev("ev_sep", ClaimKind.SEPARATION, ClaimDirection.NONE, statement="not (H <-> B)")
    for order in ([ev_fwd_same, ev_bwd_same, ev_sep_same], [ev_sep_same, ev_bwd_same, ev_fwd_same]):
        rep_conf = _build_report(order, reason_code="evidence_conflict", status=CheckStatus.INCOMPLETE)
        eq_conf = _derive_diff_equivalence_from_v2(
            pair,
            rep_conf.checks,
            {ev.id: ev for ev in rep_conf.evidence},
            {c.check_id: c for c in rep_conf.checks},
            rep_conf.findings,
            base_equiv=stale_eq,
            allow_live_cert=True,
        )
        assert eq_conf.relation == "INCOMPARABLE"
        assert eq_conf.evidence_conflict is True
        assert eq_conf.sa_pass is None
        assert eq_conf.sa_pass_soft is None
        assert eq_conf.shadow_results == []
        assert eq_conf.direction_receipts == {}
        assert eq_conf.direction_proof_receipts == {}
        assert eq_conf.environment_digest is None


def test_llm_verdict_ignores_per_finding_model_detail_and_preserves_primary() -> None:
    """Addendum regression: per-finding ModelDetail (LSG302/303/304) must not overwrite primary verdict/digest."""
    from lean_faith.pipeline import _llm_result_to_check_batch
    from lean_faith.report_compat import _derive_llm_verdict_from_v2

    t1 = _decl_target("Mod.thm_llm", path="Mod.lean")
    ctx_d = _d("ctx_llm_primary")

    def _mk_finding(rule_id: str) -> Finding:
        return Finding(
            rule_id=rule_id,
            layer="L3-llm",
            severity=Severity.HIGH if rule_id in {"LSG302", "LSG303"} else Severity.WARN,
            sci_dimension=SCIDimension.SEMANTIC,
            sci_category="S-ModelFinding",
            title=f"Finding {rule_id}",
            detail=f"detail for {rule_id}",
            machine_verified=False,
        )

    cases = [
        ("UNDECIDABLE", "LSG302", "abstained", "no_majority", AlignmentStatus.ABSTAINED),
        ("SUSPICIOUS", "LSG303", "completed", None, AlignmentStatus.SUSPICIOUS),
        ("UNDECIDABLE", "LSG304", "abstained", "ambiguous", AlignmentStatus.ABSTAINED),
        ("MISFORMALIZED", "LSG302", "completed", None, AlignmentStatus.MISFORMALIZED),
    ]

    for idx, (verdict_str, rule_id, exp_stage, abstain_reason, exp_align) in enumerate(cases):
        req_d = _d(f"req_primary_{idx}")
        llm_v = LLMVerdict(
            ran=True,
            verdict=verdict_str,  # type: ignore[arg-type]
            stage_status="abstained" if verdict_str == "UNDECIDABLE" else "completed",
            abstain_reason=abstain_reason,
            request_digest=req_d,
            candidate_ids=["cand_b"],
            prompt_tokens=100,
            completion_tokens=20,
            model_calls=1,
            summary=f"primary={verdict_str}",
        )
        batch = _llm_result_to_check_batch(
            check_id=f"llm_{idx}",
            target_id=t1.target_id,
            verdict=llm_v,
            findings=[_mk_finding(rule_id)],
            required=True,
            cached=False,
            context_digest=ctx_d,
        )
        chk = batch.checks[0]
        assert len(chk.evidence_ids) == 2  # primary verdict + per-finding ModelDetail

        for reversed_order in (False, True):
            chk_ord = (
                chk.model_copy(update={"evidence_ids": list(reversed(chk.evidence_ids))})
                if reversed_order
                else chk
            )
            ev_list = list(reversed(batch.evidence)) if reversed_order else list(batch.evidence)
            ev_by_id = {ev.id: ev for ev in ev_list}
            f_eids = {eid for f in batch.findings for eid in f.evidence_ids}

            direct = _derive_llm_verdict_from_v2(
                t1,
                TargetResult(
                    target_id=t1.target_id,
                    check_ids=[chk_ord.check_id],
                    finding_ids=[f.finding_id for f in batch.findings],
                    alignment=exp_align,
                ),
                [chk_ord],
                ev_by_id,
                {chk_ord.check_id: chk_ord},
                {t1.target_id: t1},
                finding_evidence_ids=f_eids,
            )
            assert direct.verdict == verdict_str
            assert direct.stage_status == exp_stage
            assert direct.request_digest == req_d
            assert direct.candidate_ids == ["cand_b"]

            v2 = decide_report(
                _build_facts(
                    targets=[t1],
                    checks=[chk_ord],
                    evidence=ev_list,
                    findings=list(batch.findings),
                    alignment_by_tid={t1.target_id: exp_align},
                ),
                resolve_effective_policy(command="audit"),
            )
            proj_v = project_v1(v2).results[0].llm_verdict
            assert proj_v.verdict == verdict_str
            assert proj_v.stage_status == exp_stage
            assert proj_v.request_digest == req_d
            assert proj_v.candidate_ids == ["cand_b"]
