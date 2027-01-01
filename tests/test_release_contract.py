"""Release, CI workflow, migration docs, historical comparability, and cross-reference contract tests."""

from __future__ import annotations

import ast
import copy
import csv
import hashlib
import json
import os
import re
import textwrap
from importlib import resources
from pathlib import Path
from typing import Any

import pytest
from typer.main import get_command
from typer.testing import CliRunner

from lean_faith import __version__
from lean_faith.bench_checkpoint import CanonicalBenchRun
from lean_faith.bench_manifest import compute_cases_digest, resolve_bench_modes
from lean_faith.bench_metrics import (
    _validate_and_join_canonical_run,
    compare_canonical_runs,
)
from lean_faith.cli import _resolve_seed_cases_dir, app

ROOT = Path(__file__).resolve().parent.parent
ROUND1_CSLIB_ENV = "LEAN_FAITH_CSLIB_ROUND1_JSON"
ROUND1_CSLIB_SHA256 = "41cec1f811e963219b9dc5048ed86c7b9cfb765778f279faa4fec2eb15d348ab"


def test_published_mathlib_controls_keep_all_frozen_pairs() -> None:
    data = ROOT / "docs/benchmarks/v1.2.0/mathlib-45"
    manifest = json.loads((data / "manifest.json").read_bytes())
    summary = json.loads((data / "summary.json").read_bytes())
    cases = [json.loads(row) for row in (data / "cases.jsonl").read_bytes().splitlines()]
    with (data / "ledger.csv").open(encoding="utf-8") as stream:
        ledger = list(csv.DictReader(stream))
    assert compute_cases_digest(cases) == manifest["cases_digest"] == summary["cases_digest"]
    assert len(ledger) == len(cases) == len({row["pair_key"] for row in ledger}) == 45
    for row, case in zip(ledger, cases, strict=True):
        assert row["path"] == case["case_id"] and row["pair_key"] == case["pair_key"]
        assert case["input_verified"] and case["reusable"]
        assert "sha256:" + row["source_sha256"] == case["execution_files"][0]["sha256"]
    for mode in ("static", "kernel"):
        assert all(re.fullmatch(r"[a-f0-9]{64}", row[mode + "_sha256"]) for row in ledger)
        counts = summary["arms"][mode]
        assert sum(counts.values()) == 45
        assert all(sum(row[mode] == state for row in ledger) == n for state, n in counts.items())
    assert sum(r["kernel"] == r["static"] == "scored" for r in ledger) == summary["shared"] == 44


def _extract_release_block(begin_marker: str, end_marker: str) -> str:
    rel_text = (ROOT / ".github" / "workflows" / "release.yml").read_text(encoding="utf-8")
    pattern = rf"{re.escape(begin_marker)}\r?\n(.*?)\r?\n\s*{re.escape(end_marker)}"
    match = re.search(pattern, rel_text, re.DOTALL)
    assert match is not None, f"Markers not found in release.yml: {begin_marker} .. {end_marker}"
    return textwrap.dedent(match.group(1))


def _load_release_helper(begin_marker: str, end_marker: str, symbol_name: str) -> Any:
    code = _extract_release_block(begin_marker, end_marker)
    ns: dict[str, Any] = {
        "ntpath": __import__("ntpath"),
        "os": __import__("os"),
        "posixpath": __import__("posixpath"),
        "sys": __import__("sys"),
    }
    exec(compile(code, ".github/workflows/release.yml", "exec"), ns)
    assert symbol_name in ns, f"{symbol_name} missing from release.yml block"
    return ns[symbol_name]


def _make_valid_isolated_seed_payload() -> dict[str, Any]:
    return {
        "protocol_version": "2.0",
        "canonical_summary": {
            "summary_allowed": True,
            "is_preview": False,
            "rejection_reasons": [],
            "main_table": {
                "n": 26,
                "state_counts": {
                    "fallback": 0,
                    "incomplete": 0,
                    "abstain": 0,
                    "scored": 26,
                    "error": 0,
                },
                "state_sum_ok": True,
                "scored": 26,
                "confusion_matrix": {"tp": 16, "fp": 0, "tn": 10, "fn": 0},
                "confusion_sum_ok": True,
                "usage": {
                    "new_input": 0,
                    "new_output": 0,
                    "total_new_tokens": 0,
                    "avg_new_tokens_per_case": 0.0,
                    "model_calls": 0,
                    "historical_input": None,
                    "historical_output": None,
                },
            },
        },
        "metrics": {
            "total": 26,
            "tp": 16,
            "tn": 10,
            "fp": 0,
            "fn": 0,
            "errors": 0,
            "total_tokens": 0,
        },
    }


def _make_empty_canonical_run() -> CanonicalBenchRun:
    return CanonicalBenchRun(
        protocol_version="2.0",
        dataset="cslib_round1_summary",
        dataset_kind="heldout",
        mode="kernel",
        experiment_key="exp-summary-only",
        cases_digest=None,
        flag_threshold="warn",
        retention="digest_only",
        replay_allowed=False,
        results=[],
        summary_allowed=True,
    )


def test_ci_workflow_preserves_matrix_and_adds_lean_438_compat_offline() -> None:
    """CI must keep the 4 Ubuntu/Windows matrix entries, add Lean 4.38.0-rc2 compat, and stay offline."""
    ci_text = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")

    # Preserve existing Ubuntu + Windows matrix entries
    for entry in (
        'python-version: "3.11"',
        'lean-toolchain: "leanprover/lean4:v4.33.1"',
        'lean-toolchain: "leanprover/lean4:v4.34.1"',
        'lean-toolchain: "leanprover/lean4:stable"',
        "os: windows-latest",
    ):
        assert entry in ci_text, f"Missing existing CI matrix entry: {entry}"

    # Pinned Lean 4.38.0-rc2 compatibility job
    assert "lean-438-compat:" in ci_text
    assert 'ELAN_TOOLCHAIN: "leanprover/lean4:v4.38.0-rc2"' in ci_text
    assert 'elan toolchain install "leanprover/lean4:v4.38.0-rc2"' in ci_text

    # Frozen lockfile & offline stub guard
    assert "uv sync --frozen --extra dev" in ci_text
    assert "uv run --frozen ruff check src tests benchmarks" in ci_text
    assert "uv run --frozen pytest -ra" in ci_text
    assert 'OPENAI_API_KEY: ""' in ci_text
    assert 'DEEPSEEK_API_KEY: ""' in ci_text
    assert 'ANTHROPIC_API_KEY: ""' in ci_text
    assert 'GEMINI_API_KEY: ""' in ci_text
    assert 'OPENROUTER_API_KEY: ""' in ci_text
    assert ci_text.count('OPENCODE_API_KEY: ""') >= 2

    # Action smoke test stays offline and checks v2 JSON + SARIF
    assert "action-smoke:" in ci_text
    assert 'no-llm: "true"' in ci_text
    assert "format: v2" in ci_text
    assert "LSG201" in ci_text


def test_release_workflow_isolates_wheel_verification_without_local_seed_copy() -> None:
    """Release workflow must preserve least-privilege permissions and verify the wheel in isolation."""
    rel_text = (ROOT / ".github" / "workflows" / "release.yml").read_text(encoding="utf-8")
    assert 'OPENCODE_API_KEY: ""' in rel_text.split("  verify-wheel:", 1)[1].split("    steps:", 1)[0]

    # Least-privilege top-level permissions preserved
    assert "\npermissions: {}\n" in rel_text
    for job in ("build:", "verify-wheel:", "github-release:", "pypi-publish:"):
        assert job in rel_text

    # Must not dereference symlinked venv Python executables to system bin/
    assert "Path(sys.executable).resolve().parent" not in rel_text
    assert "resolve_venv_cli(sys.prefix, sys.executable)" in rel_text
    assert "assert_isolated_venv_paths(" in rel_text
    assert "assert_isolated_seed_payload(payload)" in rel_text

    # Isolated wheel check must NOT borrow repo src/ or copy benchmarks/seed_cases/
    assert "cp -r benchmarks/seed_cases" not in rel_text
    assert "cp -r /tmp/seed_cases" not in rel_text
    assert "cli=cli," in rel_text
    assert "pkg_path=pkg_path," in rel_text
    assert "extract_path=extract_path," in rel_text
    assert "seed_dir=seed_dir," in rel_text

    # Must verify Extract.lean, 6 MCP tools, 26 seed cases, D3 summary, exit codes (0/1/2), and SARIF 2.1.0
    for needle in (
        "lean_probe/Extract.lean",
        "_seed_cases",
        "audit_declaration",
        "check_vacuity_and_negation",
        "extract_spec_slice",
        "check_equivalence",
        "audit_project_diff",
        "audit_paper_coverage",
        'cs["summary_allowed"] is True',
        'usage["model_calls"] == 0',
        'm["total"] == 26',
        "r0.returncode == 0",
        "r1.returncode == 1",
        "r2.returncode == 2",
        '== "2.1.0"',
        "LSG201",
    ):
        assert needle in rel_text, f"release.yml verify-wheel missing check: {needle}"


def test_release_workflow_resolve_venv_cli_avoids_symlink_escape_cross_platform() -> None:
    """Embedded venv CLI resolver must stay inside sys.prefix for both POSIX symlinks and Windows Scripts/."""
    resolve_venv_cli = _load_release_helper(
        "# BEGIN_VENV_CLI_RESOLVER",
        "# END_VENV_CLI_RESOLVER",
        "resolve_venv_cli",
    )

    # 1. POSIX symlink simulation: /tmp/verify-venv/bin/python -> /opt/python/bin/python3.12
    # Both venv CLI and system CLI exist; must pick the venv CLI.
    posix_files = {
        "/tmp/verify-venv/bin/lean-faith",
        "/opt/python/bin/lean-faith",
    }
    assert (
        resolve_venv_cli(
            "/tmp/verify-venv",
            "/tmp/verify-venv/bin/python",
            exists_fn=posix_files.__contains__,
            is_windows=False,
        )
        == "/tmp/verify-venv/bin/lean-faith"
    )

    # 2. POSIX symlink simulation where venv CLI is missing while system CLI exists: must fail closed.
    with pytest.raises(FileNotFoundError):
        resolve_venv_cli(
            "/tmp/verify-venv",
            "/tmp/verify-venv/bin/python",
            exists_fn={"/opt/python/bin/lean-faith"}.__contains__,
            is_windows=False,
        )

    # 3. POSIX dereferenced executable pointing outside venv: must NOT escape to /opt/python/bin/lean-faith.
    with pytest.raises(FileNotFoundError):
        resolve_venv_cli(
            "/tmp/verify-venv",
            "/opt/python/bin/python3.12",
            exists_fn={"/opt/python/bin/lean-faith"}.__contains__,
            is_windows=False,
        )

    # 4. Windows Scripts/ simulation (no symlink creation privileges required).
    win_files = {
        r"C:\tmp\verify-venv\Scripts\lean-faith.exe",
        r"C:\opt\python\Scripts\lean-faith.exe",
    }
    assert (
        resolve_venv_cli(
            r"C:\tmp\verify-venv",
            r"C:\tmp\verify-venv\Scripts\python.exe",
            exists_fn=win_files.__contains__,
            is_windows=True,
        )
        == r"C:\tmp\verify-venv\Scripts\lean-faith.exe"
    )

    # 5. Windows missing venv script must fail closed even when system Scripts/ has lean-faith.exe.
    with pytest.raises(FileNotFoundError):
        resolve_venv_cli(
            r"C:\tmp\verify-venv",
            r"C:\opt\python\python.exe",
            exists_fn={r"C:\opt\python\Scripts\lean-faith.exe"}.__contains__,
            is_windows=True,
        )


def test_release_workflow_assert_isolated_seed_payload_contract() -> None:
    """Embedded D3 seed payload validator must pass canonical 26-case zero-call output and reject regressions."""
    assert_payload = _load_release_helper(
        "# BEGIN_SEED_PAYLOAD_ASSERT",
        "# END_SEED_PAYLOAD_ASSERT",
        "assert_isolated_seed_payload",
    )

    valid = _make_valid_isolated_seed_payload()
    assert_payload(valid)

    def _mutate(fn) -> dict[str, Any]:
        p = copy.deepcopy(valid)
        fn(p)
        return p

    bad_payloads = [
        _mutate(lambda p: p["canonical_summary"].__setitem__("summary_allowed", False)),
        _mutate(lambda p: p["canonical_summary"].__setitem__("is_preview", True)),
        _mutate(lambda p: p["canonical_summary"].__setitem__("rejection_reasons", ["bad"])),
        _mutate(lambda p: p["canonical_summary"]["main_table"].__setitem__("n", 25)),
        _mutate(lambda p: p["canonical_summary"]["main_table"]["state_counts"].__setitem__("incomplete", 1)),
        _mutate(lambda p: p["canonical_summary"]["main_table"]["confusion_matrix"].__setitem__("tp", 15)),
        _mutate(lambda p: p["canonical_summary"]["main_table"]["usage"].__setitem__("model_calls", 1)),
        _mutate(lambda p: p["canonical_summary"]["main_table"]["usage"].__setitem__("total_new_tokens", 10)),
        _mutate(lambda p: p["metrics"].__setitem__("tp", 15)),
        _mutate(lambda p: p["metrics"].__setitem__("total_tokens", 1)),
    ]
    for idx, bad in enumerate(bad_payloads):
        with pytest.raises(AssertionError, match=r".*"):
            assert_payload(bad)
            raise AssertionError(f"Expected bad payload #{idx} to be rejected")


def test_release_workflow_assert_isolated_venv_paths_contract() -> None:
    """Embedded path guard must ensure CLI, package, Extract.lean, and _seed_cases all stay inside the venv."""
    assert_paths = _load_release_helper(
        "# BEGIN_VENV_PATH_ASSERT",
        "# END_VENV_PATH_ASSERT",
        "assert_isolated_venv_paths",
    )

    # POSIX symlinked venv prefix with resolved site-packages root
    assert_paths(
        "/tmp/verify-venv",
        "/work/repo",
        cli="/tmp/verify-venv/bin/lean-faith",
        pkg_path="/real/tmp/verify-venv/lib/python3.12/site-packages/lean_faith/__init__.py",
        extract_path="/real/tmp/verify-venv/lib/python3.12/site-packages/lean_faith/lean_probe/Extract.lean",
        seed_dir="/real/tmp/verify-venv/lib/python3.12/site-packages/lean_faith/_seed_cases",
        venv_resolved="/real/tmp/verify-venv",
        is_windows=False,
    )

    # Windows Scripts/ and site-packages inside venv
    assert_paths(
        r"C:\tmp\verify-venv",
        r"C:\work\repo",
        cli=r"C:\tmp\verify-venv\Scripts\lean-faith.exe",
        pkg_path=r"C:\tmp\verify-venv\Lib\site-packages\lean_faith\__init__.py",
        extract_path=r"C:\tmp\verify-venv\Lib\site-packages\lean_faith\lean_probe\Extract.lean",
        seed_dir=r"C:\tmp\verify-venv\Lib\site-packages\lean_faith\_seed_cases",
        is_windows=True,
    )

    base_kwargs = {
        "cli": "/tmp/verify-venv/bin/lean-faith",
        "pkg_path": "/tmp/verify-venv/lib/python3.12/site-packages/lean_faith/__init__.py",
        "extract_path": "/tmp/verify-venv/lib/python3.12/site-packages/lean_faith/lean_probe/Extract.lean",
        "seed_dir": "/tmp/verify-venv/lib/python3.12/site-packages/lean_faith/_seed_cases",
        "is_windows": False,
    }
    for key, bad_val in (
        ("cli", "/opt/python/bin/lean-faith"),
        ("cli", "/work/repo/.venv/bin/lean-faith"),
        ("pkg_path", "/work/repo/src/lean_faith/__init__.py"),
        ("pkg_path", "/opt/python/lib/site-packages/lean_faith/__init__.py"),
        ("extract_path", "/work/repo/src/lean_faith/lean_probe/Extract.lean"),
        ("extract_path", "/opt/other/Extract.lean"),
        ("seed_dir", "/work/repo/benchmarks/seed_cases"),
        ("seed_dir", "/opt/other/_seed_cases"),
    ):
        kwargs = dict(base_kwargs)
        kwargs[key] = bad_val
        with pytest.raises(AssertionError):
            assert_paths("/tmp/verify-venv", "/work/repo", **kwargs)


def test_cli_typer_verify_witness_and_bench_llm_conflict_contract() -> None:
    """Verify exact Typer CLI flags: one-way --verify-witness, last-wins --llm/--no-llm, and ablation conflict."""
    cmd = get_command(app)

    # audit and diff only expose one-way --verify-witness (default False, no --no-verify-witness).
    for sub_name in ("audit", "diff"):
        sub = cmd.commands[sub_name]
        param = next(p for p in sub.params if p.name == "verify_witness")
        assert param.opts == ["--verify-witness"]
        assert param.secondary_opts == []
        assert param.default is False
        all_opts = {o for p in sub.params for o in (*p.opts, *getattr(p, "secondary_opts", []))}
        assert "--no-verify-witness" not in all_opts

    # bench --llm and --no-llm are a single boolean pair: last option wins.
    bench_cmd = cmd.commands["bench"]
    ctx_last_no = bench_cmd.make_context(
        "bench", ["--dataset", "seed", "--llm", "--no-llm", "--prepare-only"]
    )
    assert ctx_last_no.params["no_llm"] is True

    ctx_last_yes = bench_cmd.make_context(
        "bench", ["--dataset", "seed", "--no-llm", "--llm", "--prepare-only"]
    )
    assert ctx_last_yes.params["no_llm"] is False

    # Independent conflict rule: --ablation llm + --no-llm fails with ValueError / CLI exit code 2.
    ctx_conflict = bench_cmd.make_context(
        "bench", ["--dataset", "seed", "--ablation", "llm", "--no-llm", "--prepare-only"]
    )
    assert ctx_conflict.params["ablation"] == "llm"
    assert ctx_conflict.params["no_llm"] is True
    with pytest.raises(ValueError, match=r"llm"):
        resolve_bench_modes("llm", False)

    runner = CliRunner()
    res = runner.invoke(
        app, ["bench", "--dataset", "seed", "--ablation", "llm", "--no-llm", "--prepare-only"]
    )
    assert res.exit_code == 2, res.output


def test_mcp_server_format_flag_and_six_tool_signatures() -> None:
    """MCP format is controlled at server startup (--format), never per-tool; distinguish 3+3 tools."""
    cmd = get_command(app)
    mcp_cmd = cmd.commands["mcp"]
    fmt_param = next(p for p in mcp_cmd.params if p.name == "output_format")
    assert fmt_param.opts == ["--format"]
    assert fmt_param.default == "v1"

    src = (ROOT / "src" / "lean_faith" / "mcp_server.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    build_fn = next(
        n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "build_mcp_server"
    )
    tools: dict[str, ast.FunctionDef] = {}
    for node in build_fn.body:
        if isinstance(node, ast.FunctionDef) and any(
            isinstance(dec, ast.Call)
            and isinstance(dec.func, ast.Attribute)
            and dec.func.attr == "tool"
            for dec in node.decorator_list
        ):
            tools[node.name] = node

    expected = {
        "audit_declaration",
        "check_vacuity_and_negation",
        "extract_spec_slice",
        "check_equivalence",
        "audit_project_diff",
        "audit_paper_coverage",
    }
    assert set(tools) == expected

    for name, fn in tools.items():
        arg_names = [a.arg for a in fn.args.args]
        assert "format" not in arg_names and "output_format" not in arg_names, (
            f"MCP tool {name} must not accept per-call format parameter"
        )

    def _uses_fmt(fn: ast.FunctionDef) -> bool:
        return any(isinstance(n, ast.Name) and n.id == "fmt" for n in ast.walk(fn))

    # Three tools vary output with server-level --format; the other three do not.
    for name in ("audit_declaration", "audit_project_diff", "check_vacuity_and_negation"):
        assert _uses_fmt(tools[name]), f"Expected {name} to honor server-level fmt"
    for name in ("extract_spec_slice", "check_equivalence", "audit_paper_coverage"):
        assert not _uses_fmt(tools[name]), f"Expected {name} to be unaffected by server-level fmt"


def test_packaging_declares_bundled_resources_and_26_seed_cases() -> None:
    """pyproject.toml must bundle seed_cases and package resources must resolve 26 seed cases + Extract.lean."""
    pyproject = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
    assert '"benchmarks/seed_cases" = "lean_faith/_seed_cases"' in pyproject
    assert 'packages = ["src/lean_faith"]' in pyproject

    extract = Path(str(resources.files("lean_faith").joinpath("lean_probe/Extract.lean")))
    junk = Path(str(resources.files("lean_faith").joinpath("junk_registry.toml")))
    assert extract.is_file(), extract
    assert junk.is_file(), junk

    seed_dir = _resolve_seed_cases_dir()
    assert seed_dir is not None and seed_dir.is_dir()
    manifest = json.loads((seed_dir / "manifest.json").read_text(encoding="utf-8"))
    assert len(manifest) == 26
    for case in manifest:
        assert (seed_dir / case["file"]).is_file(), case["file"]


def test_migration_doc_contains_required_sections_indices_and_three_conclusions() -> None:
    """docs/audit-v2-migration.md must document v1/v2, CLI/MCP truth, LSG301, offline auto, indices, and conclusions."""
    doc = (ROOT / "docs" / "audit-v2-migration.md").read_text(encoding="utf-8")

    for topic in (
        "v1",
        "v2",
        "2.0",
        "LSG301",
        "auto",
        "--llm",
        "--no-verify-witness",
        "lean-faith mcp --format v1|v2",
        "digest_only",
        "replay_allowed",
        "legacy_unverified",
        "bf8f641",
        "heldout_mathlib_cslib_2fd7d7788ee1.json",
        ROUND1_CSLIB_SHA256,
        "manifest_missing_pair_key",
        "45",
        "25",
        "252",
        "217",
        "不可比较",
        "产品验收结论",
        "性能观测结论",
        "历史可比性结论",
    ):
        assert topic in doc, f"Migration doc missing required topic: {topic}"

    for idx in range(1, 18):
        assert f"R17-{idx:02d}" in doc, f"Migration doc missing R17-{idx:02d}"
    for idx in range(1, 11):
        assert f"R{idx:02d}" in doc, f"Migration doc missing R{idx:02d}"
    for idx in range(1, 11):
        assert f"INV-{idx:02d}" in doc, f"Migration doc missing INV-{idx:02d}"


def test_migration_doc_test_references_exist_in_repo() -> None:
    """Every `tests/<file>.py::<func>` cited in docs/audit-v2-migration.md must exist in the repository."""
    doc = (ROOT / "docs" / "audit-v2-migration.md").read_text(encoding="utf-8")
    refs = sorted(set(re.findall(r"(tests/test_[a-zA-Z0-9_]+\.py)::(test_[a-zA-Z0-9_]+)", doc)))
    assert len(refs) >= 30, f"Expected substantial cross-reference links, found {len(refs)}"

    funcs_by_file: dict[str, set[str]] = {}
    missing: list[str] = []
    for rel_path, func_name in refs:
        if rel_path not in funcs_by_file:
            path = ROOT / rel_path
            if not path.is_file():
                missing.append(f"{rel_path}::{func_name} (file missing)")
                continue
            tree = ast.parse(path.read_text(encoding="utf-8"))
            funcs_by_file[rel_path] = {
                node.name
                for node in tree.body
                if isinstance(node, ast.FunctionDef) and node.name.startswith("test_")
            }
        if func_name not in funcs_by_file[rel_path]:
            missing.append(f"{rel_path}::{func_name} (function missing)")
    assert not missing, f"Broken test references in docs/audit-v2-migration.md: {missing}"


def _load_review_17_manifest() -> tuple[dict[str, str], ...]:
    src = (ROOT / "tests" / "test_result_contract.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in tree.body:
        if (
            isinstance(node, ast.AnnAssign)
            and isinstance(node.target, ast.Name)
            and node.target.id == "REVIEW_17_MANIFEST"
        ):
            assert node.value is not None
            return ast.literal_eval(node.value)
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == "REVIEW_17_MANIFEST":
                    return ast.literal_eval(node.value)
    raise AssertionError("REVIEW_17_MANIFEST not found in tests/test_result_contract.py")


def test_review_17_manifest_maps_to_real_test_functions() -> None:
    """All 17 cases in A1's REVIEW_17_MANIFEST must point to real test functions in their owner test files."""
    review_17_manifest = _load_review_17_manifest()

    assert len(review_17_manifest) == 17
    for entry in review_17_manifest:
        rel_path = entry["target_test_file"]
        base_name = entry["source_test"].split("[", 1)[0]
        path = ROOT / rel_path
        assert path.is_file(), f"Missing target test file {rel_path} for {entry['case_id']}"
        tree = ast.parse(path.read_text(encoding="utf-8"))
        funcs = {node.name for node in tree.body if isinstance(node, ast.FunctionDef)}
        assert base_name in funcs, f"{entry['case_id']}: {base_name} not found in {rel_path}"


def test_readme_lsg207_distinguishes_structural_risk_and_certified_relations() -> None:
    """README LSG207 row must separate structural risk from kernel-certified WEAKER/STRONGER/SEPARATED."""
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    line = next(ln for ln in readme.splitlines() if ln.startswith("| `LSG207` |"))
    for needle in (
        "INCOMPARABLE",
        "structural_risk=true",
        "machine_verified=false",
        "¬(HEAD ↔ BASE)",
        "WEAKER",
        "BASE → HEAD",
        "STRONGER",
        "HEAD → BASE",
        "SEPARATED",
    ):
        assert needle in line, f"README LSG207 row missing: {needle}"


def test_readme_and_changelog_withdraw_unverified_cslib_claims() -> None:
    """README must not present unverified round-2 cslib metrics as established improvements."""
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    changelog = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")

    # Unsupported round-2 improvement claims must be withdrawn from README table
    assert "85.3% → **25.8%**" not in readme
    assert "2× faster" not in readme
    assert "85 blind → 41 true" not in readme
    assert "docs/audit-v2-migration.md" in readme
    assert "4.38.0-rc2" in readme
    assert "--llm" in readme

    # The release workflow extracts notes by matching the package version.
    assert re.search(rf"^## \[{re.escape(__version__)}\] - \d{{4}}-\d{{2}}-\d{{2}}$", changelog, re.M)
    assert "docs/audit-v2-migration.md" in changelog
    assert "bf8f641" in changelog


def _verify_round1_cslib_file(path: Path) -> None:
    if not path.is_file():
        raise FileNotFoundError(f"{ROUND1_CSLIB_ENV} points to missing file: {path}")
    raw = path.read_bytes()
    assert len(raw) == 38166, f"Unexpected byte size for {path}: {len(raw)}"
    actual_sha = hashlib.sha256(raw).hexdigest()
    assert actual_sha == ROUND1_CSLIB_SHA256, f"SHA-256 mismatch for {path}: {actual_sha}"
    data = json.loads(raw.decode("utf-8"))
    l01 = data["layer0_1_stratified"]
    l02 = data["layer0_2_probe_sample"]
    assert (l01["files_targeted"], l01["files_ok"], l01["errors_count"], l01["declarations_audited"]) == (
        45,
        20,
        25,
        323,
    )
    assert (
        l02["files_targeted"],
        l02["files_ok"],
        l02["errors_count"],
        l02["declarations_audited"],
        l02["incomplete_decls"],
    ) == (15, 14, 1, 252, 215)
    for sec in (l01, l02):
        assert not any(k in sec for k in ("ordered_case_records", "cases", "results", "pair_key"))
        assert "pair_key" not in json.dumps(sec)
    res_real = _validate_and_join_canonical_run(
        _make_empty_canonical_run(),
        ordered_case_records=[l02],
    )
    assert res_real["summary_allowed"] is False
    assert "manifest_missing_pair_key" in res_real["rejection_reasons"]


def test_summary_only_round1_cslib_rejected_as_d3_case_input() -> None:
    """Summary-only round-1 cslib material lacks per-case keys; real file is read only via explicit env var."""
    synthetic_summary = {
        "files_targeted": 15,
        "files_ok": 14,
        "declarations_audited": 252,
        "errors_count": 1,
        "incomplete_decls": 215,
    }
    res = _validate_and_join_canonical_run(
        _make_empty_canonical_run(),
        ordered_case_records=[synthetic_summary],
    )
    assert res["summary_allowed"] is False
    assert "manifest_missing_pair_key" in res["rejection_reasons"]

    # Never implicitly probe files outside the worktree; only inspect a real file when explicitly configured.
    configured = os.environ.get(ROUND1_CSLIB_ENV, "").strip()
    if configured:
        _verify_round1_cslib_file(Path(configured))


def test_round1_cslib_env_var_missing_path_fails_explicitly(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Explicitly setting LEAN_FAITH_CSLIB_ROUND1_JSON to a missing path must fail clearly."""
    missing = tmp_path / "does_not_exist_cslib.json"
    monkeypatch.setenv(ROUND1_CSLIB_ENV, str(missing))
    with pytest.raises(FileNotFoundError, match=ROUND1_CSLIB_ENV):
        test_summary_only_round1_cslib_rejected_as_d3_case_input()


def test_e2_docs_and_tests_avoid_hardcoded_local_paths() -> None:
    """Migration docs, README, and release contract tests must stay portable with no hardcoded local paths."""
    forbidden_drive_re = re.compile(r"[A-Za-z]:[\\/]AI Workspace", re.IGNORECASE)
    for rel in ("docs/audit-v2-migration.md", "README.md", "tests/test_release_contract.py"):
        content = (ROOT / rel).read_text(encoding="utf-8")
        assert not forbidden_drive_re.search(content), f"Hardcoded local drive path found in {rel}"



def test_historical_cslib_missing_round2_marked_incomparable_by_d3_comparator() -> None:
    """D3 generic comparator must mark missing round-2 historical artifacts as incomparable."""
    comp = compare_canonical_runs(None, None, require_artifact_provenance=True)
    assert comp.comparable is False
    assert comp.incomparable_reasons
    assert "missing_left_run" in comp.incomparable_reasons
    assert "missing_right_run" in comp.incomparable_reasons
