"""Stage 1 regression tests:
1. MCP server dependency compatibility (mcp<2) + real stdio JSON-RPC handshake enumerating all 6 tools
2. Seed benchmark CLI `--flag-on` threshold propagation (`warn` vs `high`)
3. External benchmark (`mixed` & `leanreviewbench`) real Lean `static` vs `kernel` ablation execution
4. External benchmark CLI `--ablation all` running multiple layers instead of collapsing to `llm`
5. Version & documentation synchronization checks
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from io import StringIO
from pathlib import Path

import pytest
from rich.console import Console
from typer.testing import CliRunner

import lean_faith
from lean_faith.bench import run_leanreviewbench_full, run_mixed_benchmark
from lean_faith.cli import app


@pytest.mark.slow
def test_mcp_server_build_and_stdio_handshake_enumerates_six_tools() -> None:
    """P0: `lean-faith mcp` must start cleanly and enumerate all 6 read-only tools over stdio JSON-RPC."""
    from lean_faith import mcp_server

    server = mcp_server.build_mcp_server()
    assert server is not None

    expected_tools = {
        "audit_declaration",
        "check_vacuity_and_negation",
        "extract_spec_slice",
        "check_equivalence",
        "audit_project_diff",
        "audit_paper_coverage",
    }

    proc = subprocess.Popen(
        [sys.executable, "-c", "from lean_faith.cli import app; app()", "mcp"],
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
                "clientInfo": {"name": "pytest-mcp-client", "version": "1.0.0"},
            },
        }
        proc.stdin.write(json.dumps(init_req) + "\n")
        proc.stdin.flush()

        init_line = proc.stdout.readline()
        assert init_line, f"MCP server exited before initialize reply; stderr={proc.stderr.read() if proc.stderr else ''}"
        init_resp = json.loads(init_line)
        assert init_resp.get("id") == 1
        assert "result" in init_resp, f"Unexpected initialize response: {init_resp}"

        notif = {"jsonrpc": "2.0", "method": "notifications/initialized"}
        list_req = {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}}
        proc.stdin.write(json.dumps(notif) + "\n" + json.dumps(list_req) + "\n")
        proc.stdin.flush()

        list_line = proc.stdout.readline()
        assert list_line, "MCP server did not respond to tools/list"
        list_resp = json.loads(list_line)
        assert list_resp.get("id") == 2
        tools = list_resp["result"]["tools"]
        tool_names = {t["name"] for t in tools}
        assert tool_names == expected_tools, f"Expected {expected_tools}, got {tool_names}"
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_seed_bench_cli_respects_flag_on_high(tmp_path: Path) -> None:
    """P1: `lean-faith bench --dataset seed --ablation static --flag-on high` must NOT flag warn-only cases."""
    runner = CliRunner()
    out_warn = tmp_path / "seed_warn.json"
    out_high = tmp_path / "seed_high.json"

    res_warn = runner.invoke(
        app,
        ["bench", "--dataset", "seed", "--ablation", "static", "--flag-on", "warn", "--out", str(out_warn)],
    )
    assert res_warn.exit_code == 0, res_warn.output

    res_high = runner.invoke(
        app,
        ["bench", "--dataset", "seed", "--ablation", "static", "--flag-on", "high", "--out", str(out_high)],
    )
    assert res_high.exit_code == 0, res_high.output

    data_warn = json.loads(out_warn.read_text(encoding="utf-8"))
    data_high = json.loads(out_high.read_text(encoding="utf-8"))

    # Under --flag-on high, NO case whose max_severity is only "warn" may be counted as flagged.
    warn_only_flagged = [
        d for d in data_high["details"] if d.get("flagged") and d.get("max_severity") == "warn"
    ]
    assert warn_only_flagged == [], f"Warn-only cases were erroneously flagged under --flag-on high: {warn_only_flagged}"
    assert data_high["metrics"]["tp"] < data_warn["metrics"]["tp"]


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_mixed_kernel_ablation_runs_real_lean_probes_and_catches_lsg201(tmp_path: Path) -> None:
    """P0: `mixed` + `kernel` must run real Lean extraction + Layer 2 probes and catch LSG201."""
    sample_path = tmp_path / "custom_mixed.json"
    items = [
        {
            "id": "mix_contra_1",
            "source": "custom/contra",
            "dataset": "custom",
            "decl_root": "bad_contra",
            "label": "misformalized",
            "sci_gold": "vacuity",
            "informal_spec": "If n > 10 and n < 5 then n = 42.",
            "formal_code": "theorem bad_contra (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega\n",
        },
        {
            "id": "mix_aligned_1",
            "source": "custom/aligned",
            "dataset": "custom",
            "decl_root": "good_add_pos",
            "label": "aligned",
            "sci_gold": "aligned",
            "informal_spec": "If a > 0 and b > 0 then a + b > 1.",
            "formal_code": "theorem good_add_pos (a b : Nat) (ha : a > 0) (hb : b > 0) : a + b > 1 := by omega\n",
        },
    ]
    sample_path.write_text(json.dumps(items, indent=2), encoding="utf-8")

    con = Console(file=StringIO(), force_terminal=False)
    m_static, d_static = run_mixed_benchmark(
        sample_path=sample_path, total_limit=2, ablation="static", console=con
    )
    m_kernel, d_kernel = run_mixed_benchmark(
        sample_path=sample_path, total_limit=2, ablation="kernel", console=con
    )
    assert m_static is not None and m_kernel is not None

    # Static misses contradictory premises; kernel runs Layer 2 probes and catches LSG201!
    assert m_static.tp == 0 and m_static.fn == 1 and m_static.tn == 1 and m_static.fp == 0
    assert m_kernel.tp == 1 and m_kernel.fn == 0 and m_kernel.tn == 1 and m_kernel.fp == 0

    contra_k = next(d for d in d_kernel if d["id"] == "mix_contra_1")
    assert contra_k["verdict"] == "KERNEL_FLAGGED"
    assert "LSG201" in contra_k["sci_pred"]
    assert contra_k.get("execution_mode") == "lean_kernel"

    aligned_k = next(d for d in d_kernel if d["id"] == "mix_aligned_1")
    assert aligned_k["verdict"] == "KERNEL_CLEAN"

    # Uncompilable snippet in kernel mode MUST record an error rather than silently returning CLEAN.
    bad_elab_path = tmp_path / "bad_elab.json"
    bad_elab_path.write_text(
        json.dumps(
            [
                {
                    "id": "mix_uncompilable",
                    "source": "custom/broken",
                    "dataset": "custom",
                    "decl_root": "missing_dep",
                    "label": "misformalized",
                    "informal_spec": "Broken import test",
                    "formal_code": "import NonExistentFakePackageXYZ\ntheorem missing_dep : True := trivial\n",
                }
            ]
        ),
        encoding="utf-8",
    )
    m_err, d_err = run_mixed_benchmark(
        sample_path=bad_elab_path, total_limit=1, ablation="kernel", console=con
    )
    assert m_err is not None
    assert m_err.errors == 1
    assert m_err.tn == 0 and m_err.fn == 0
    assert "error" in d_err[0]


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_leanreviewbench_kernel_ablation_runs_real_lean_probes(tmp_path: Path) -> None:
    """P0: `leanreviewbench` + `kernel` must run real Lean probes on project formal files."""
    repo = tmp_path / "LRB"
    ds = repo / "datasets" / "mini"
    (ds / "projects" / "case1" / "formal").mkdir(parents=True)
    (ds / "projects" / "case2" / "formal").mkdir(parents=True)

    (ds / "index.csv").write_text(
        "id,root,status,mismatch_type\n"
        "case1,bad_lrb,misaligned,vacuity\n"
        "case2,good_lrb,aligned,\n",
        encoding="utf-8",
    )
    (ds / "projects" / "case1" / "informal.jsonl").write_text(
        json.dumps({"text": "If n > 10 and n < 5 then n = 42."}) + "\n", encoding="utf-8"
    )
    (ds / "projects" / "case1" / "formal" / "Main.lean").write_text(
        "theorem bad_lrb (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega\n",
        encoding="utf-8",
    )
    (ds / "projects" / "case2" / "informal.jsonl").write_text(
        json.dumps({"text": "If a > 0 and b > 0 then a + b > 1."}) + "\n", encoding="utf-8"
    )
    (ds / "projects" / "case2" / "formal" / "Main.lean").write_text(
        "theorem good_lrb (a b : Nat) (ha : a > 0) (hb : b > 0) : a + b > 1 := by omega\n",
        encoding="utf-8",
    )

    con = Console(file=StringIO(), force_terminal=False)
    m_static, _ = run_leanreviewbench_full(repo_dir=repo, ablation="static", workers=1, console=con)
    m_kernel, d_kernel = run_leanreviewbench_full(repo_dir=repo, ablation="kernel", workers=1, console=con)

    assert m_static.tp == 0 and m_static.fn == 1 and m_static.tn == 1
    assert m_kernel.tp == 1 and m_kernel.fn == 0 and m_kernel.tn == 1 and m_kernel.fp == 0
    bad_k = next(d for d in d_kernel if d["id"] == "lrb_mini_case1")
    assert "LSG201" in bad_k["sci_pred"]
    assert bad_k["verdict"] == "KERNEL_FLAGGED"


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_external_bench_cli_ablation_all_runs_static_and_kernel(tmp_path: Path) -> None:
    """P0: `--dataset mixed --ablation all --no-llm` must run BOTH `static` and `kernel` sequentially."""
    sample_path = tmp_path / "mini_mixed.json"
    sample_path.write_text(
        json.dumps(
            [
                {
                    "id": "m1",
                    "source": "custom/m1",
                    "dataset": "custom",
                    "decl_root": "bad_contra",
                    "label": "misformalized",
                    "informal_spec": "Contradictory premises",
                    "formal_code": "theorem bad_contra (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega\n",
                },
                {
                    "id": "m2",
                    "source": "custom/m2",
                    "dataset": "custom",
                    "decl_root": "good_add_pos",
                    "label": "aligned",
                    "informal_spec": "Sum of positive naturals",
                    "formal_code": "theorem good_add_pos (a b : Nat) (ha : a > 0) (hb : b > 0) : a + b > 1 := by omega\n",
                },
            ]
        ),
        encoding="utf-8",
    )
    out_path = tmp_path / "ablation_out.json"
    runner = CliRunner()
    res = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "mixed",
            "--ablation",
            "all",
            "--no-llm",
            "--limit",
            "2",
            "--sample-file",
            str(sample_path),
            "--out",
            str(out_path),
        ],
    )
    assert res.exit_code == 0, res.output
    payload = json.loads(out_path.read_text(encoding="utf-8"))
    assert "ablation" in payload
    assert set(payload["ablation"].keys()) == {"static", "kernel"}
    assert payload["ablation"]["static"]["metrics"]["tp"] == 0
    assert payload["ablation"]["kernel"]["metrics"]["tp"] == 1


def test_docs_and_linter_package_versions_are_synced() -> None:
    """P1: `lean/lakefile.toml` version and `mcp_server` docstring must stay in sync with package."""
    from lean_faith import mcp_server

    root = Path(__file__).resolve().parent.parent
    lakefile = (root / "lean" / "lakefile.toml").read_text(encoding="utf-8")
    assert f'version = "{lean_faith.__version__}"' in lakefile

    doc = mcp_server.__doc__ or ""
    assert "six" in doc.lower()
    assert "audit_paper_coverage" in doc
