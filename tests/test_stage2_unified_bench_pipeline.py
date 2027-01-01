"""Stage 2 regression tests: Unified official audit (`pipeline.audit_file`) and benchmark execution paths."""

from __future__ import annotations

import json
import shutil
from io import StringIO
from pathlib import Path
from typing import Any

import pytest
from rich.console import Console

import lean_faith
from lean_faith.bench import (
    BenchMetrics,
    build_benchmark_audit_config,
    is_findings_flagged,
    run_leanreviewbench_full,
    run_mixed_benchmark,
    run_seed_benchmark,
)
from lean_faith.ir import Finding, LLMVerdict, SCIDimension, Severity
from lean_faith.pipeline import AuditConfig, audit_file


def test_unified_flagging_matches_severity_threshold() -> None:
    """`is_findings_flagged` enforces uniform severity threshold semantics across audit & bench."""
    warn_f = Finding(
        rule_id="LSG001",
        layer="L1-static",
        severity=Severity.WARN,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-NatSub",
        title="Nat.sub",
        detail="warn",
    )
    high_f = Finding(
        rule_id="LSG302",
        layer="L3-llm",
        severity=Severity.HIGH,
        sci_dimension=SCIDimension.SEMANTIC,
        sci_category="S-Drift",
        title="drift",
        detail="high",
    )
    info_f = Finding(
        rule_id="LSG304",
        layer="L3-llm",
        severity=Severity.INFO,
        sci_dimension=SCIDimension.HYGIENE,
        sci_category="H-UndecidableContextGap",
        title="undecidable",
        detail="info",
    )
    assert is_findings_flagged([warn_f], Severity.WARN) is True
    assert is_findings_flagged([warn_f], Severity.HIGH) is False
    assert is_findings_flagged([high_f], Severity.HIGH) is True
    assert is_findings_flagged([info_f], Severity.WARN) is False
    assert is_findings_flagged([], Severity.WARN) is False


def test_bench_metrics_records_reproducibility_metadata() -> None:
    """BenchMetrics.to_dict() includes tool_version, flag_threshold, and execution_modes."""
    m = BenchMetrics(
        dataset="unit",
        total=2,
        tp=1,
        fp=0,
        tn=1,
        fn=0,
        ablation_mode="kernel",
        flag_threshold="high",
        execution_modes={"lean_kernel": 2},
    )
    d = m.to_dict()
    assert d["tool_version"] == lean_faith.__version__
    assert d["flag_threshold"] == "high"
    assert d["execution_modes"] == {"lean_kernel": 2}


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_mixed_and_lrb_match_official_audit_file_exactly(tmp_path: Path) -> None:
    """Same Lean declaration must produce identical rules and flagging across `audit_file`, `mixed`, and `leanreviewbench`."""
    code = (
        "theorem bad_sub (a b : Nat) : (a - b) + b = a := sorry\n"
    )
    lean_file = tmp_path / "Solo.lean"
    lean_file.write_text(code, encoding="utf-8")

    direct_static = audit_file(lean_file, AuditConfig(decl_name="bad_sub", run_probes=False, run_llm=False))
    direct_kernel = audit_file(lean_file, AuditConfig(decl_name="bad_sub", run_probes=True, run_llm=False))
    direct_static_rules = sorted({f.rule_id for r in direct_static.results for f in r.findings})
    direct_kernel_rules = sorted({f.rule_id for r in direct_kernel.results for f in r.findings})

    sample_path = tmp_path / "parity_mixed.json"
    sample_path.write_text(
        json.dumps(
            [
                {
                    "id": "p1",
                    "source": "custom/parity",
                    "dataset": "custom",
                    "decl_root": "bad_sub",
                    "label": "misformalized",
                    "informal_spec": "For all naturals a, b, (a - b) + b = a.",
                    "formal_code": code,
                }
            ]
        ),
        encoding="utf-8",
    )

    con = Console(file=StringIO(), force_terminal=False)
    m_s, d_s = run_mixed_benchmark(sample_path, total_limit=1, ablation="static", flag_threshold=Severity.WARN, console=con)
    m_k, d_k = run_mixed_benchmark(sample_path, total_limit=1, ablation="kernel", flag_threshold=Severity.HIGH, console=con)
    assert m_s is not None and m_k is not None
    assert d_s[0]["rules_triggered"] == direct_static_rules
    assert d_k[0]["rules_triggered"] == direct_kernel_rules
    assert m_s.execution_modes == {"lean_static": 1}
    assert m_k.execution_modes == {"lean_kernel": 1}

    # Verify LeanReviewBench path also matches exactly
    repo = tmp_path / "LRBParity"
    ds = repo / "datasets" / "p"
    (ds / "projects" / "c1" / "formal").mkdir(parents=True)
    (ds / "index.csv").write_text("id,root,status,mismatch_type\nc1,bad_sub,misaligned,natsub\n", encoding="utf-8")
    (ds / "projects" / "c1" / "informal.jsonl").write_text(
        json.dumps({"text": "For all naturals a, b, (a - b) + b = a."}) + "\n", encoding="utf-8"
    )
    (ds / "projects" / "c1" / "formal" / "Main.lean").write_text(code, encoding="utf-8")
    m_lrb, d_lrb = run_leanreviewbench_full(
        repo_dir=repo, ablation="kernel", flag_threshold=Severity.HIGH, workers=1, console=con
    )
    assert d_lrb[0]["rules_triggered"] == direct_kernel_rules
    assert m_lrb.execution_modes == {"lean_kernel": 1}


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_mixed_llm_ablation_runs_unified_pipeline_layers_0_to_3(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """`ablation='llm'` on compilable external cases must run L0-2 via `audit_file` and feed prior_findings into L3."""
    captured_priors: list[list[str]] = []

    def _fake_llm_audit(*, decl, file_path, spec_text, prior_findings, **kwargs) -> tuple[LLMVerdict, list[Finding]]:
        captured_priors.append(sorted(f.rule_id for f in prior_findings))
        return (
            LLMVerdict(
                ran=True,
                model="fake-llm",
                verdict="ALIGNED",
                summary="Mock LLM claims aligned",
                prompt_tokens=10,
                completion_tokens=5,
            ),
            [],
        )

    # Patch in BOTH pipeline and bench so both compiled and fallback paths use the mock
    monkeypatch.setattr("lean_faith.pipeline.run_llm_audit", _fake_llm_audit)
    monkeypatch.setattr("lean_faith.bench.run_llm_audit", _fake_llm_audit)

    sample_path = tmp_path / "llm_unified.json"
    sample_path.write_text(
        json.dumps(
            [
                {
                    "id": "compiled_contra",
                    "source": "custom/c1",
                    "dataset": "custom",
                    "decl_root": "bad_contra",
                    "label": "misformalized",
                    "informal_spec": "If n > 10 and n < 5 then n = 42.",
                    "formal_code": "theorem bad_contra (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega\n",
                },
                {
                    "id": "uncompiled_mathlib",
                    "source": "custom/c2",
                    "dataset": "custom",
                    "decl_root": "missing_pkg_thm",
                    "label": "aligned",
                    "informal_spec": "Uses external package.",
                    "formal_code": "import NonExistentFakePackageXYZ\ntheorem missing_pkg_thm : True := trivial\n",
                },
            ]
        ),
        encoding="utf-8",
    )

    con = Console(file=StringIO(), force_terminal=False)
    metrics, details = run_mixed_benchmark(
        sample_path=sample_path,
        total_limit=2,
        ablation="llm",
        flag_threshold=Severity.WARN,
        console=con,
    )
    assert metrics is not None
    assert metrics.errors == 0
    by_id = {d["id"]: d for d in details}

    # Compiled case ran full L0+L1+L2+L3 through pipeline.audit_file -> LSG201 passed to L3 and flagged TP!
    c1 = by_id["compiled_contra"]
    assert c1["execution_mode"] == "lean_full"
    assert "LSG201" in c1["rules_triggered"]
    assert c1["outcome"] == "TP"
    assert any("LSG201" in p for p in captured_priors), f"Expected LSG201 in prior_findings, got {captured_priors}"

    # Uncompiled case fell back transparently to L3 fallback without crashing
    c2 = by_id["uncompiled_mathlib"]
    assert c2["execution_mode"] == "llm_uncompiled_fallback"
    assert c2["outcome"] == "TN"

    assert metrics.execution_modes == {"lean_full": 1, "llm_uncompiled_fallback": 1}


def test_build_benchmark_audit_config_and_seed_forwards_provider_options(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Unified AuditConfig builder and `run_seed_benchmark` must forward all LLM provider/judge options."""
    cfg = build_benchmark_audit_config(
        ablation="llm",
        decl_name="foo",
        inline_spec="spec",
        model="deepseek-chat",
        judge_model="deepseek-reasoner",
        escalate_model="gpt-5.5",
        provider="deepseek",
        judge_provider="deepseek",
        base_url="https://api.deepseek.com",
        samples=3,
        dealias=False,
    )
    assert cfg.run_probes is True
    assert cfg.run_llm is True
    assert cfg.provider == "deepseek"
    assert cfg.judge_model == "deepseek-reasoner"
    assert cfg.judge_provider == "deepseek"
    assert cfg.base_url == "https://api.deepseek.com"
    assert cfg.escalate_model == "gpt-5.5"
    assert cfg.samples == 3
    assert cfg.dealias is False

    # Verify run_seed_benchmark accepts & passes these options into _audit_extracted_file
    seen_cfgs: list[AuditConfig] = []

    def _fake_extract(files: list[Path], timeout_s: float = 180.0) -> dict[Path, Any]:
        from lean_faith.ir import ProbeOutput

        return {f: ProbeOutput(ok=True, declarations=[]) for f in files}

    def _fake_audit_extracted(file_path, probe, cfg, project_cfg, **kwargs):
        seen_cfgs.append(cfg)
        return [], 0, []

    monkeypatch.setattr("lean_faith.bench.extract_files_batch", _fake_extract)
    monkeypatch.setattr("lean_faith.bench._audit_extracted_file", _fake_audit_extracted)

    mini_seed = tmp_path / "seed"
    mini_seed.mkdir()
    (mini_seed / "a.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
    (mini_seed / "manifest.json").write_text(
        json.dumps([{"id": "s1", "file": "a.lean", "decl": "t", "label": "aligned", "expected_rules": []}]),
        encoding="utf-8",
    )
    run_seed_benchmark(
        seed_dir=mini_seed,
        ablation="llm",
        model="deepseek-chat",
        judge_model="deepseek-reasoner",
        provider="deepseek",
        judge_provider="deepseek",
        base_url="https://api.deepseek.com",
        samples=2,
        console=Console(file=StringIO(), force_terminal=False),
    )
    assert len(seen_cfgs) == 1
    assert seen_cfgs[0].provider == "deepseek"
    assert seen_cfgs[0].judge_model == "deepseek-reasoner"
    assert seen_cfgs[0].base_url == "https://api.deepseek.com"
    assert seen_cfgs[0].samples == 2
