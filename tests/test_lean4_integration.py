"""End-to-end integration tests running real Lean 4 (batch Extract.lean + batched probes) on all 26 seed cases."""

from __future__ import annotations

import json
import shutil
from pathlib import Path

import pytest

from lean_faith.config import ProjectConfig
from lean_faith.ir import AuditReport, Severity
from lean_faith.lean_runner import extract_files_batch
from lean_faith.pipeline import AuditConfig, _audit_extracted_file

SEED_DIR = Path(__file__).resolve().parent.parent / "benchmarks" / "seed_cases"

pytestmark = [pytest.mark.slow, pytest.mark.skipif(
    shutil.which("lean") is None,
    reason="Lean 4 (`lean`) binary not available on PATH",
)]


def _load_manifest() -> list[dict]:
    return json.loads((SEED_DIR / "manifest.json").read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def seed_reports() -> dict[str, AuditReport]:
    import os
    from concurrent.futures import ThreadPoolExecutor

    manifest = _load_manifest()
    lean_files = [(SEED_DIR / case["file"]).resolve() for case in manifest]
    batch_ir = extract_files_batch(lean_files, timeout_s=180.0)
    project_cfg = ProjectConfig()

    def _run_case(case: dict) -> tuple[str, AuditReport]:
        lean_file = (SEED_DIR / case["file"]).resolve()
        probe = batch_ir[lean_file]
        cfg = AuditConfig(
            decl_name=case["decl"],
            inline_spec=case["informal_spec"],
            run_probes=True,
            run_llm=False,
        )
        results, skipped, errors = _audit_extracted_file(lean_file, probe, cfg, project_cfg)
        return case["id"], AuditReport(
            lean_version=probe.leanVersion,
            target=str(lean_file),
            results=results,
            skipped_unchanged_decls=skipped,
            errors=errors,
        )

    workers = min(len(manifest), max(1, min(6, os.cpu_count() or 1)))
    reports: dict[str, AuditReport] = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for cid, rep in pool.map(_run_case, manifest):
            reports[cid] = rep
    return reports


@pytest.mark.parametrize("case", _load_manifest(), ids=lambda c: c["id"])
def test_seed_case_end_to_end(case: dict, seed_reports: dict[str, AuditReport]) -> None:
    report = seed_reports[case["id"]]
    assert not report.errors, f"Unexpected errors on {case['id']}: {report.errors}"
    assert len(report.results) == 1, f"Expected 1 declaration in {case['file']}"

    res = report.results[0]
    triggered = {f.rule_id for f in res.findings}

    if case["label"] == "misformalized":
        for expected_rule in case["expected_rules"]:
            assert expected_rule in triggered, (
                f"{case['id']} expected {expected_rule}, got {triggered} "
                f"(findings={[f.model_dump() for f in res.findings]})"
            )
        assert res.max_severity is not None and res.max_severity.rank() >= Severity.WARN.rank()
    else:
        # Strict zero-false-positive gate on aligned theorems: no WARN/HIGH/CRITICAL allowed!
        high_or_warn = [f for f in res.findings if f.severity.rank() >= Severity.WARN.rank()]
        assert not high_or_warn, (
            f"False positive on aligned case {case['id']}: "
            f"{[(f.rule_id, f.severity.value, f.title) for f in high_or_warn]}"
        )


def test_seed_benchmark_aggregate_metrics(seed_reports: dict[str, AuditReport]) -> None:
    tp = fp = tn = fn = 0
    for case in _load_manifest():
        res = seed_reports[case["id"]].results[0]
        flagged = res.max_severity is not None and res.max_severity.rank() >= Severity.WARN.rank()
        if case["label"] == "misformalized":
            if flagged:
                tp += 1
            else:
                fn += 1
        else:
            if flagged:
                fp += 1
            else:
                tn += 1
    assert fp == 0
    assert fn == 0
    assert tp == 16
    assert tn == 10
