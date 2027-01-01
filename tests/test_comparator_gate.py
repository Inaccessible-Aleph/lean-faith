"""Lake comparator process failures must never become proof violations."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from unittest.mock import patch

import pytest
from typer.testing import CliRunner

from lean_faith import cli
from lean_faith.audit_result import CheckStatus, VerificationStatus
from lean_faith.ecosystem import (
    GateExecResult,
    GateScope,
    parse_comparator_output,
    parse_gate,
    run_comparator_gate_result,
)
from lean_faith.ir import DeclIR, ProbeOutput

START_ERROR = "error: `lake comparator` has no sandbox for this platform."
MISMATCH = "Challenge and solution theorem statement do not match: 'plusZero'"


def _report(failure: str = "", version: str = "0.2.0") -> str:
    # Lake 4.37 emits one comparison, 4.38 emits a map of comparers.
    def step(name: str, message: str = "") -> dict:
        state = "failure" if failure == name else "success"
        if (failure == "compare" and name == "axioms") or (failure in ("compare", "axioms") and name == "kernel"):
            state = "skipped"
        return {"judgement": state, "output": {"str": {"string": message if state == "failure" else ""}}}

    compare = step("compare", MISMATCH)
    return json.dumps({
        "version": version,
        "sandboxed": True,
        "judgement": "failure" if failure else "accepted",
        "report": {
            "resolve_dependencies": step("resolve"),
            "build_challenge": step("challenge"),
            "export_challenge": step("export_challenge"),
            "build_solution": step("build", MISMATCH),
            "export_solution": step("export"),
            "compare_statements": compare if version == "0.1.0" else {"comparator": compare},
            "check_axioms": step("axioms", "Illegal axiom detected: 'bad'"),
            "kernel_reports": {"Lean default": step("kernel", "Lean default exited with 1")},
        },
    })


def _scope(stderr: str = "") -> GateScope:
    return GateScope(check_id="chk_ext_comparator", tool="comparator", target_ids=["t1"], stderr=stderr)


@pytest.mark.parametrize(("code", "output", "err"), [
    (2, "", START_ERROR),
    (2, _report("compare"), "malformed configuration"),
    (1, _report("build"), ""),
    (1, _report("export"), ""),
    (1, _report("resolve"), ""),
    (1, _report(), ""),
    (0, _report("compare"), ""),
    (0, _report().replace('"success"', '"skipped"', 1), ""),
    (0, _report().replace('"kernel_reports"', '"missing"'), ""),
    (0, _report().replace('"accepted"', '"failure", "judgement": "accepted"'), ""),
    (0, '{"judgement":"accepted"}', ""),
    (0, "", ""),
    (1, "{truncated", ""),
    (1, "", "error: build failed"),
    (1, "", "error: unknown executable 'comparator'"),
    (1, _report("kernel").replace("Lean default exited with 1", "Error while interacting with Lean default kernel"), ""),
    (1, _report("compare").replace(MISMATCH, "failed to read export"), ""),
    (127, "mismatch", ""),
])
def test_no_verdict_is_incomplete(code: int, output: str, err: str) -> None:
    batch = parse_gate(code, output, _scope(err))
    assert not batch.findings and batch.errors
    assert batch.checks[0].status == CheckStatus.INCOMPLETE
    assert batch.evidence[0].verification == VerificationStatus.UNKNOWN
    assert batch.evidence[0].detail.return_code == code
    assert parse_comparator_output(output, err, code) == []


@pytest.mark.parametrize("version", ["0.1.0", "0.2.0"])
@pytest.mark.parametrize("failure", ["", "compare", "axioms", "kernel"])
def test_completed_comparator_verdicts(version: str, failure: str) -> None:
    payload = _report(failure, version)
    code = int(bool(failure))
    batch = parse_gate(code, payload.encode(), _scope())
    assert batch.checks[0].status == CheckStatus.COMPLETED
    assert batch.evidence[0].verification == VerificationStatus.OBSERVED
    assert not batch.errors
    assert len(batch.findings) == len(parse_comparator_output(payload, "", code)) == code
    if failure:
        assert batch.findings[0].rule_id == "EXT-COMPARATOR"
        assert batch.findings[0].severity == "critical"
        assert "build_challenge" not in batch.findings[0].detail


@pytest.mark.parametrize("fmt", ["v1", "v2"])
@pytest.mark.parametrize(("code", "payload", "expected"), [
    (0, _report(), 0), (1, _report("compare"), 1), (2, "", 3), (1, _report("build"), 3),
])
def test_cli_comparator_decision(tmp_path: Path, fmt: str, code: int, payload: str, expected: int) -> None:
    src = tmp_path / "Solution.lean"
    src.write_text("theorem plusZero (n : Nat) : n + 0 = n := rfl\n", encoding="utf-8")
    out = tmp_path / "audit.json"
    sarif = tmp_path / "audit.sarif"
    probe = ProbeOutput(ok=True, leanVersion="4.38.0-rc2", declarations=[
        DeclIR(declName="plusZero", kind="theorem", prettyType="∀ n : Nat, n + 0 = n"),
    ])
    raw = GateExecResult("comparator", code, payload, stderr=START_ERROR if code == 2 else "")
    with (
        patch("lean_faith.pipeline.extract_file_ir", return_value=probe),
        patch("lean_faith.pipeline.run_comparator_gate_result", return_value=raw) as run,
    ):
        result = CliRunner().invoke(cli.app, [
            "audit", str(src), "--comparator-config", str(tmp_path / "challenge.json"),
            "--no-llm", "--no-probes", "--no-cache", "--no-numeric-check", "--fail-on", "high",
            "--format", fmt, "--json-out", str(out), "--sarif-out", str(sarif), "--quiet",
        ])
    run.assert_called_once()
    assert result.exit_code == expected, (result.output, result.exception)
    report = json.loads(out.read_bytes())
    assert ("EXT-COMPARATOR" in json.dumps(report)) == (expected == 1)
    assert bool(report["errors"]) == (expected == 3)
    results = json.loads(sarif.read_bytes())["runs"][0]["results"]
    assert [r["ruleId"] for r in results] == {0: [], 1: ["EXT-COMPARATOR"], 3: ["LSG900"]}[expected]
    if expected == 3:
        assert results[0]["level"] == "warning"
        assert len(report["errors"]) == 1
    if fmt == "v2":
        assert report["decision"]["completeness"] == ("incomplete" if expected == 3 else "complete")
        assert report["decision"]["threshold_hit"] == (expected == 1)
    elif expected == 1:
        hits = [r for r in report["results"] if r["findings"]]
        assert [r["decl_name"] for r in hits] == ["<scope:external.comparator>"]
        assert hits[0]["findings"][0]["machine_verified"] is False


def test_kernel_process_and_launch_error_are_distinct() -> None:
    data = json.loads(_report("kernel"))
    proc = {"stdout": "", "stderr": ""}
    data["report"]["kernel_reports"]["Lean default"]["output"] = {"proc": proc}
    assert parse_gate(1, json.dumps(data), _scope()).findings
    proc["stderr"] = "bwrap: cannot create namespace"
    failed = parse_gate(1, json.dumps(data), _scope())
    assert not failed.findings and failed.checks[0].status == CheckStatus.INCOMPLETE


@pytest.mark.parametrize(("help_text", "output", "expected"), [
    ("lake comparator --json", _report(), ["comparator", "--json"]),
    ("lake comparator --paranoid", "Your solution is okay!", ["comparator"]),
    ("Lake version 5.0 (Lean version 4.34.1)", "All checks passed.", ["exe", "comparator"]),
])
def test_lake_command_and_single_scoped_batch(tmp_path: Path, help_text: str, output: str, expected: list[str]) -> None:
    cfg = tmp_path / "config.json"
    cfg.write_text("{}", encoding="utf-8")
    with (
        patch("lean_faith.ecosystem.shutil.which", return_value="lake"),
        patch("lean_faith.ecosystem.subprocess.run", side_effect=[
            subprocess.CompletedProcess([], 0, help_text, ""),
            subprocess.CompletedProcess([], 0, output, ""),
        ]) as run,
    ):
        result = run_comparator_gate_result(cfg, tmp_path, target_ids=["one", "two"])
    assert run.call_count == 2
    assert run.call_args_list[0].args[0] == ["lake", "help", "comparator"]
    cmd = run.call_args.args[0]
    assert [s for s in cmd[1:] if str(cfg) not in s] == expected
    assert run.call_args.kwargs["stdin"] == subprocess.DEVNULL
    assert result.batch and result.batch.checks[0].target_ids == ["one", "two"]
    assert result.batch.checks[0].status == CheckStatus.COMPLETED
    assert "PASS" in result.note


def test_no_downgrade_of_requested_protocol(tmp_path: Path) -> None:
    cfg = tmp_path / "config.json"
    cfg.write_text("{}", encoding="utf-8")
    with (
        patch("lean_faith.ecosystem.shutil.which", return_value="lake"),
        patch("lean_faith.ecosystem.subprocess.run", side_effect=[
            subprocess.CompletedProcess([], 0, "lake comparator --json", ""),
            subprocess.CompletedProcess([], 0, "ok", ""),
            subprocess.CompletedProcess([], 0, "Lake version 5.0", ""),
        ]) as run,
    ):
        result = run_comparator_gate_result(cfg, tmp_path)
        assert result.batch and result.batch.checks[0].status == CheckStatus.INCOMPLETE
        unsupported = run_comparator_gate_result(cfg, tmp_path, paranoid=True)
        assert unsupported.run_error and "paranoid" in unsupported.run_error
        assert run.call_count == 3


@pytest.fixture
def lake_project(tmp_path: Path) -> Path:
    if not shutil.which("lake"):
        pytest.skip("Lake not installed")
    help_text = subprocess.run(["lake", "help", "comparator"], capture_output=True, timeout=20, check=True)
    if b"lake comparator" not in help_text.stdout:
        pytest.skip("Lake predates the built-in comparator")
    (tmp_path / "lakefile.toml").write_text(
        'name = "LocalCheck"\n[[lean_lib]]\nname = "Challenge"\n[[lean_lib]]\nname = "Solution"\n',
        encoding="utf-8",
    )
    (tmp_path / "lake-manifest.json").write_text(json.dumps({
        "version": "1.3.0", "packagesDir": ".lake/packages", "packages": [],
        "name": "LocalCheck", "lakeDir": ".lake", "fixedToolchain": False,
    }), encoding="utf-8")
    for module in ["Challenge", "Solution"]:
        (tmp_path / f"{module}.lean").write_text(
            "theorem plusZero (n : Nat) : n + 0 = n := rfl\n", encoding="utf-8",
        )
    config = tmp_path / "challenge.json"
    config.write_text(json.dumps({
        "challenge_module": "Challenge", "solution_module": "Solution",
        "theorem_names": ["plusZero"], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }), encoding="utf-8")
    return config


@pytest.mark.external
@pytest.mark.slow
def test_real_lake_platform_startup(lake_project: Path) -> None:
    if sys.platform != "win32":
        lake_project.write_text("{invalid", encoding="utf-8")
    result = run_comparator_gate_result(lake_project, lake_project.parent)
    assert result.exit_code == 2
    assert result.batch and result.batch.checks[0].reason_code == "startup_failed"
    assert "INCOMPLETE" in result.note and not result.batch.findings
    if sys.platform == "win32":
        assert "sandbox" in result.note
    assert "violation" not in result.note


@pytest.mark.skipif(sys.platform not in ("linux", "darwin"), reason="Lake needs a supported sandbox")
@pytest.mark.external
@pytest.mark.parametrize("case", ["accepted", "mismatch", "axiom", "build"])
@pytest.mark.slow
def test_real_sandboxed_comparator(lake_project: Path, case: str) -> None:
    if sys.platform == "linux":
        bwrap = shutil.which(os.environ.get("COMPARATOR_BWRAP", "bwrap"))
        if not bwrap or os.geteuid() == 0:
            pytest.skip("Linux comparator requires bubblewrap and an unprivileged user")
        test = subprocess.run([bwrap, "--ro-bind", "/", "/", "--unshare-net", "true"], capture_output=True, timeout=10)
        if test.returncode:
            pytest.skip(f"bubblewrap unavailable: {test.stderr[:150]!r}")
    if case == "axiom":
        lake_project.with_name("Solution.lean").write_text(
            "axiom bad (n : Nat) : n + 0 = n\ntheorem plusZero (n : Nat) : n + 0 = n := bad n\n",
            encoding="utf-8",
        )
    elif case != "accepted":
        rhs = "n + 1" if case == "mismatch" else "n"
        lake_project.with_name("Solution.lean").write_text(
            f"theorem plusZero (n : Nat) : n + 1 = {rhs} := rfl\n", encoding="utf-8",
        )
    result = run_comparator_gate_result(lake_project, lake_project.parent)
    assert result.exit_code == (0 if case == "accepted" else 1), result.note
    assert result.batch and len(result.batch.findings) == int(case in ("mismatch", "axiom")), result.note
    status = CheckStatus.INCOMPLETE if case == "build" else CheckStatus.COMPLETED
    assert result.batch.checks[0].status == status, result.note
