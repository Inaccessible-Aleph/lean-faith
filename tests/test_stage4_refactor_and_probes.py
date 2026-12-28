"""Stage 4 regression tests: submodule decomposition backward-compatibility & worker fileEnv probe preference."""

from __future__ import annotations

from pathlib import Path
from unittest.mock import patch

from lean_faith.dynamic_probes import run_dynamic_probes_batch
from lean_faith.ir import BinderInfoIR, DeclIR
from lean_faith.lean_runner import LeanExecResult


def test_stage4_submodule_reexports_preserve_public_api() -> None:
    """All extracted submodules remain importable both directly and via legacy module re-exports."""
    from lean_faith import (
        bench,
        bench_fetch,
        bench_metrics,
        dynamic_probes,
        git_diff,
        joint_roots,
        pipeline,
        probe_builders,
    )

    assert pipeline.audit_git_diff is git_diff.audit_git_diff
    assert pipeline.get_changed_lean_files is git_diff.get_changed_lean_files
    assert pipeline._audit_joint_roots is joint_roots._audit_joint_roots
    assert bench.BenchMetrics is bench_metrics.BenchMetrics
    assert bench.compute_bootstrap_ci is bench_metrics.compute_bootstrap_ci
    assert bench.prepare_mixed_sample is bench_fetch.prepare_mixed_sample
    assert dynamic_probes.find_lean_error_lines is probe_builders.find_lean_error_lines
    assert dynamic_probes._boundary_values_for_type is probe_builders._boundary_values_for_type


def test_batched_probes_prefer_persistent_worker_env_for_compiled_modules(tmp_path: Path) -> None:
    """Compiled Lake modules should reuse the hot persistent worker `fileEnvCache` (`probe_file`) when enabled."""
    f = tmp_path / "CompiledMod.lean"
    f.write_text("theorem t (n : Nat) (h : n > 10) : n > 0 := by omega\n", encoding="utf-8")
    decl = DeclIR(
        declName="t",
        kind="theorem",
        prettyType="∀ (n : Nat), n > 10 → n > 0",
        binders=[
            BinderInfoIR(name="n", prettyType="Nat", isProp=False, isInstance=False, binderKind="default"),
            BinderInfoIR(name="h", prettyType="n > 10", isProp=True, isInstance=False, binderKind="default"),
        ],
        conclusion="n > 0",
    )

    captured_calls: list[dict] = []

    def _fake_run(code: str, **kwargs):
        captured_calls.append({"code": code, **kwargs})
        return LeanExecResult(returncode=0, stdout="", stderr="", elapsed_ms=5, timed_out=False)

    with (
        patch("lean_faith.dynamic_probes.worker_enabled", return_value=True),
        patch("lean_faith.dynamic_probes.resolve_compiled_module_name", return_value="MyPkg.CompiledMod"),
        patch("lean_faith.dynamic_probes.is_plausible_available", return_value=False),
        patch("lean_faith.dynamic_probes.run_lean_snippet", side_effect=_fake_run),
    ):
        run_dynamic_probes_batch(f, [decl], timeout_s=5.0, enable_plausible=False)

    assert captured_calls, "Expected at least one batched probe invocation"
    assert captured_calls[0].get("probe_file") == f.resolve()
    assert "import MyPkg.CompiledMod" not in captured_calls[0]["code"]
