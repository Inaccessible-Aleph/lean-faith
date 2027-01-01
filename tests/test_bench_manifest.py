"""D1 tests: offline defaults, mode resolution, project splits, canonical manifests, and identity keys.

Includes migrated regressions `test_offline` and `test_split` from
`artifacts/lean-faith-review-bf8f641/test_review.py` with full execution assertions.
"""

from __future__ import annotations

import json
import shutil
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import pytest
from rich.console import Console
from typer.testing import CliRunner

from lean_faith.bench import (
    _slice_formal_around_decl,
    run_leanreviewbench_full,
    run_mixed_benchmark,
    run_seed_benchmark,
)
from lean_faith.bench_manifest import (
    _parse_lean_imports,
    build_bench_manifest,
    collect_git_info,
    collect_implementation_info,
    collect_toolchain_info,
    fingerprint_case_inputs,
    prepare_benchmark_cases,
    resolve_bench_modes,
    resolve_effective_limit,
    resolve_mode_workers,
    resolve_retention,
    sanitize_base_url,
    sanitize_source_label,
    write_bench_manifest,
)
from lean_faith.bench_metrics import partition_items_by_project, split_items_by_project
from lean_faith.cli import app
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DeclIR,
    DynamicProbeSummary,
    LLMVerdict,
    ProbeOutput,
    Severity,
)

VAC = "theorem demo (n : Nat) (h : n > 10) (k : n < 5) : n = 42 := by omega\n"
CLEAN = "theorem ok (a b : Nat) (ha : a > 0) (hb : b > 0) : a + b > 1 := by omega\n"


@pytest.fixture
def model_spy():
    """Intercept both ProviderLLMClient.create and _call_openai_json."""
    with (
        patch("lean_faith.llm_auditor.ProviderLLMClient.create", return_value=(None, "fake")) as create,
        patch("lean_faith.llm_auditor._call_openai_json", return_value=({}, 1, 1)) as call,
    ):
        yield create, call


def _write_mixed_sample(path: Path, name: str = "demo", *, code: str = VAC, label: str = "misformalized") -> Path:
    path.write_text(
        json.dumps(
            [
                {
                    "id": "p",
                    "dataset": "one",
                    "source": "fixture/one/p",
                    "label": label,
                    "informal_spec": "bounds spec UNIQUE_RAW_SPEC_MARKER",
                    "decl_root": name,
                    "formal_code": code,
                }
            ],
            ensure_ascii=False,
        ),
        encoding="utf-8",
    )
    return path


def _write_lrb_repo(
    root: Path,
    cases: list[tuple[str, str, str, str, str]],
) -> Path:
    """Create a local LeanReviewBench-like repo: cases = [(ds, case_id, root_decl, status, lean_code)]."""
    by_ds: dict[str, list[tuple[str, str, str, str]]] = {}
    for ds, cid, rdecl, status, code in cases:
        proj = root / "datasets" / ds / "projects" / cid
        (proj / "formal").mkdir(parents=True, exist_ok=True)
        (proj / "formal" / "Main.lean").write_text(code, encoding="utf-8")
        (proj / "informal.jsonl").write_text(
            json.dumps({"text": f"spec for {cid} UNIQUE_RAW_SPEC_MARKER"}) + "\n",
            encoding="utf-8",
        )
        by_ds.setdefault(ds, []).append((cid, rdecl, status, code))
    for ds, rows in by_ds.items():
        lines = ["id,root,status,mismatch_type"]
        for cid, rdecl, status, _ in rows:
            mt = "vacuity" if status == "misaligned" else ""
            lines.append(f"{cid},{rdecl},{status},{mt}")
        (root / "datasets" / ds / "index.csv").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return root


def _write_mini_seed(root: Path, count: int = 2) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    entries = []
    for i in range(count):
        fname = f"0{i + 1}_case.lean"
        (root / fname).write_text(VAC if i % 2 == 0 else CLEAN, encoding="utf-8")
        entries.append(
            {
                "id": f"seed_{i + 1:02d}",
                "file": fname,
                "decl": "demo" if i % 2 == 0 else "ok",
                "label": "misformalized" if i % 2 == 0 else "aligned",
                "expected_rules": ["LSG201"] if i % 2 == 0 else [],
                "informal_spec": f"spec {i} UNIQUE_RAW_SPEC_MARKER",
            }
        )
    (root / "manifest.json").write_text(json.dumps(entries, indent=2), encoding="utf-8")
    return root


def _fake_audit_v2_with_v1(request, policy=None):
    from lean_faith.audit_policy import resolve_effective_policy
    from lean_faith.pipeline import build_v2_report_from_v1

    path = request.target
    cfg = request.config
    name = cfg.decl_name or "demo"
    res = DeclAuditResult(
        decl_name=name,
        file_path=path.name,
        lifecycle_stage="post-proof",
        fingerprint="fp1",
        pretty_type="True",
        probe_status="complete" if cfg.run_probes else "skipped",
        dynamic_probes=DynamicProbeSummary(
            ran=bool(cfg.run_probes),
            probe_status="complete" if cfg.run_probes else "skipped",
        ),
    )
    if cfg.run_llm:
        res.llm_verdict = LLMVerdict(
            ran=True,
            model=cfg.model or "fake-model",
            verdict="ALIGNED",
            summary="mocked",
            prompt_tokens=1,
            completion_tokens=1,
        )
    v1 = AuditReport(target=path.name, results=[res])
    v2 = build_v2_report_from_v1(v1, policy or resolve_effective_policy("audit"), request=request)
    return v2, v1


def _fake_extract_files_batch(
    files: list[Path],
    decl_name: str | None = None,
    timeout_s: float = 180.0,
) -> dict[Path, ProbeOutput]:
    import re as _re

    out: dict[Path, ProbeOutput] = {}
    for f in files:
        decls: list[DeclIR] = []
        if f.is_file():
            content = f.read_text(encoding="utf-8", errors="replace")
            for m in _re.finditer(
                r"^\s*(?:theorem|lemma|def|abbrev|instance)\s+([A-Za-z0-9_'.]+)",
                content,
                _re.MULTILINE,
            ):
                name = m.group(1)
                if decl_name and name != decl_name and name.rsplit(".", 1)[-1] != decl_name:
                    continue
                decls.append(DeclIR(declName=name, kind="theorem", prettyType="True"))
        out[f] = ProbeOutput(ok=True, target=str(f), declarations=decls)
    return out


# ---------------------------------------------------------------------------
# Migrated regressions from bf8f641 review (test_review.py)
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
@pytest.mark.slow
def test_offline(tmp_path: Path, model_spy) -> None:
    """Migrated test_offline: asserts exit 0, selected case ran in kernel layer, and 0 LLM create/call."""
    create, call = model_spy
    sample_file = _write_mixed_sample(tmp_path / "one.json")
    out_file = tmp_path / "out.json"
    result = CliRunner().invoke(
        app,
        [
            "bench",
            "--dataset",
            "mixed",
            "--no-llm",
            "--sample-file",
            str(sample_file),
            "--limit",
            "1",
            "--out",
            str(out_file),
        ],
    )
    assert result.exit_code == 0, result.output
    assert create.call_count == 0
    assert call.call_count == 0

    payload = json.loads(out_file.read_text(encoding="utf-8"))
    assert payload["metrics"]["total"] == 1
    assert payload["metrics"]["ablation_mode"] == "kernel"
    assert payload["metrics"]["execution_modes"] == {"lean_kernel": 1}
    assert payload["details"][0]["execution_mode"] == "lean_kernel"

    manifest = json.loads((tmp_path / "out_manifest" / "manifest.json").read_text(encoding="utf-8"))
    assert manifest["modes"] == ["kernel"]
    assert manifest["retention"] == "digest_only"


def test_split() -> None:
    """Migrated test_split: single project group MUST go to test, leaving dev empty."""
    items = [{"id": "p", "dataset": "one"}]
    dev = split_items_by_project(items, split="dev")
    test = split_items_by_project(items, split="test")
    assert not (dev and test)
    assert dev == []
    assert len(test) == 1
    assert test[0]["project_group"] == "one"

    dev_p, test_p, meta = partition_items_by_project(items)
    assert dev_p == []
    assert len(test_p) == 1
    assert meta["single_group_fallback"] is True
    assert meta["note"] and "dev" in meta["note"].lower() and "test" in meta["note"].lower()


# ---------------------------------------------------------------------------
# Unified mode resolution across CLI & all 3 datasets & Python entries
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("ablation", "llm_pref", "expected_modes"),
    [
        ("auto", None, ["kernel"]),
        ("auto", False, ["kernel"]),
        ("auto", True, ["llm"]),
        (None, None, ["kernel"]),
        ("all", None, ["static", "kernel"]),
        ("all", False, ["static", "kernel"]),
        ("all", True, ["static", "kernel", "llm"]),
        ("static", None, ["static"]),
        ("static", True, ["static"]),
        ("static", False, ["static"]),
        ("kernel", None, ["kernel"]),
        ("kernel", True, ["kernel"]),
        ("kernel", False, ["kernel"]),
        ("llm", None, ["llm"]),
        ("llm", True, ["llm"]),
    ],
)
def test_resolve_bench_modes_matrix(ablation, llm_pref, expected_modes) -> None:
    modes, _ = resolve_bench_modes(ablation, llm_pref)
    assert modes == expected_modes


def test_resolve_bench_modes_conflict_and_unknown() -> None:
    with pytest.raises(ValueError, match="Conflicting"):
        resolve_bench_modes("llm", False)
    with pytest.raises(ValueError, match="Unknown ablation"):
        resolve_bench_modes("bogus", None)
    with pytest.raises(ValueError, match="retention"):
        resolve_retention("invalid_mode")


@pytest.mark.slow
def test_python_external_entries_default_to_offline_kernel(tmp_path: Path, model_spy) -> None:
    """Omitting ablation on both external Python entries and seed runs kernel offline."""
    create, call = model_spy
    con = Console(file=StringIO(), force_terminal=False)

    sample = _write_mixed_sample(tmp_path / "m.json")
    repo = _write_lrb_repo(tmp_path / "LRB", [("mini", "c1", "demo", "misaligned", VAC)])
    seed_dir = _write_mini_seed(tmp_path / "seed", count=2)

    with (
        patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_audit_v2_with_v1),
        patch(
            "lean_faith.bench.extract_files_batch",
            side_effect=_fake_extract_files_batch,
        ),
        patch(
            "lean_faith.bench._audit_extracted_file",
            side_effect=lambda fp, probe, cfg, pcfg, **kwargs: (
                [
                    DeclAuditResult(
                        decl_name=cfg.decl_name or "demo",
                        file_path=fp.name,
                        lifecycle_stage="post-proof",
                        fingerprint="fp",
                        pretty_type="True",
                        probe_status="complete" if cfg.run_probes else "skipped",
                        dynamic_probes=DynamicProbeSummary(
                            ran=bool(cfg.run_probes),
                            probe_status="complete" if cfg.run_probes else "skipped",
                        ),
                    )
                ],
                0,
                [],
            ),
        ),
    ):
        m_mix, d_mix = run_mixed_benchmark(sample, manifest_dir=tmp_path / "m_out", console=con)
        m_lrb, d_lrb = run_leanreviewbench_full(repo, workers=1, manifest_dir=tmp_path / "l_out", console=con)
        m_seed, d_seed = run_seed_benchmark(seed_dir, manifest_dir=tmp_path / "s_out", console=con)

    assert create.call_count == 0 and call.call_count == 0
    assert m_mix is not None and m_mix.ablation_mode == "kernel" and len(d_mix) == 1
    assert d_mix[0]["execution_mode"] == "lean_kernel"
    assert m_lrb is not None and m_lrb.ablation_mode == "kernel" and len(d_lrb) == 1
    assert d_lrb[0]["execution_mode"] == "lean_kernel"
    assert m_seed is not None and m_seed.ablation_mode == "kernel" and len(d_seed) == 2
    assert m_seed.execution_modes == {"lean_kernel": 2}

    # Explicit llm + run_llm=False conflicts before doing anything
    with pytest.raises(ValueError, match="Conflicting"):
        run_mixed_benchmark(sample, ablation="llm", run_llm=False, console=con)
    with pytest.raises(ValueError, match="Conflicting"):
        run_leanreviewbench_full(repo, ablation="llm", run_llm=False, console=con)
    with pytest.raises(ValueError, match="Conflicting"):
        run_seed_benchmark(seed_dir, ablation="llm", run_llm=False, console=con)
    assert create.call_count == 0 and call.call_count == 0


@pytest.mark.parametrize("dataset", ["seed", "mixed", "leanreviewbench"])
@pytest.mark.slow
def test_cli_modes_conflict_and_prepare_only_all_datasets(
    tmp_path: Path, model_spy, dataset: str
) -> None:
    create, call = model_spy
    runner = CliRunner()
    sample = _write_mixed_sample(tmp_path / "m.json")
    repo = _write_lrb_repo(
        tmp_path / "LRB",
        [
            ("projA", "c1", "demo", "misaligned", VAC),
            ("projB", "c2", "ok", "aligned", CLEAN),
        ],
    )

    def _base_args(out_dir: Path) -> list[str]:
        args = ["bench", "--dataset", dataset, "--manifest-dir", str(out_dir)]
        if dataset == "mixed":
            args += ["--sample-file", str(sample)]
        elif dataset == "leanreviewbench":
            args += ["--repo-dir", str(repo), "--workers", "1"]
        else:
            args += ["--limit", "2"]
        return args

    # 1. Conflict exits 2 even with --prepare-only
    for extra in (["--ablation", "llm", "--no-llm"], ["--ablation", "llm", "--no-llm", "--prepare-only"]):
        res = runner.invoke(app, _base_args(tmp_path / "conflict") + extra)
        assert res.exit_code == 2, (dataset, extra, res.output)
    assert create.call_count == 0 and call.call_count == 0

    # 2. prepare-only writes manifest.json + cases.jsonl without invoking audits or LLM
    prep_dir = tmp_path / f"prep_{dataset}"
    with (
        patch("lean_faith.bench.audit_v2_with_v1", side_effect=AssertionError("audit_v2_with_v1 must not run")),
        patch("lean_faith.bench.extract_files_batch", side_effect=AssertionError("extract must not run")),
    ):
        res = runner.invoke(app, _base_args(prep_dir) + ["--ablation", "all", "--prepare-only"])
    assert res.exit_code == 0, res.output
    manifest = json.loads((prep_dir / "manifest.json").read_text(encoding="utf-8"))
    assert manifest["prepare_only"] is True
    assert manifest["modes"] == ["static", "kernel"]
    assert set(manifest["experiments"].keys()) == {"static", "kernel"}
    assert manifest["experiments"]["static"]["experiment_key"] != manifest["experiments"]["kernel"]["experiment_key"]
    assert manifest["retention"] == "digest_only"
    assert (prep_dir / "cases.jsonl").is_file()
    raw_manifest = (prep_dir / "manifest.json").read_text(encoding="utf-8")
    raw_cases = (prep_dir / "cases.jsonl").read_text(encoding="utf-8")
    assert "UNIQUE_RAW_SPEC_MARKER" not in raw_manifest
    assert "UNIQUE_RAW_SPEC_MARKER" not in raw_cases
    assert create.call_count == 0 and call.call_count == 0

    # 3. auto (omitted pref) runs kernel offline; all runs static+kernel offline; --flag-on high preserved
    fake_extract = _fake_extract_files_batch

    def fake_seed_audit(fp, probe, cfg, pcfg, **kwargs):
        return (
            [
                DeclAuditResult(
                    decl_name=cfg.decl_name or "demo",
                    file_path=fp.name,
                    lifecycle_stage="post-proof",
                    fingerprint="fp",
                    pretty_type="True",
                    probe_status="complete" if cfg.run_probes else "skipped",
                    dynamic_probes=DynamicProbeSummary(
                        ran=bool(cfg.run_probes),
                        probe_status="complete" if cfg.run_probes else "skipped",
                    ),
                )
            ],
            0,
            [],
        )
    with (
        patch("lean_faith.bench.audit_v2_with_v1", side_effect=_fake_audit_v2_with_v1),
        patch("lean_faith.bench.extract_files_batch", side_effect=fake_extract),
        patch("lean_faith.bench._audit_extracted_file", side_effect=fake_seed_audit),
    ):
        auto_dir = tmp_path / f"auto_{dataset}"
        res_auto = runner.invoke(
            app, _base_args(auto_dir) + ["--flag-on", "high", "--out", str(auto_dir / "out.json")]
        )
        assert res_auto.exit_code == 0, res_auto.output
        auto_out = json.loads((auto_dir / "out.json").read_text(encoding="utf-8"))
        assert auto_out["metrics"]["ablation_mode"] == "kernel"
        assert auto_out["metrics"]["flag_threshold"] == "high"
        assert auto_out["metrics"]["execution_modes"] == {"lean_kernel": auto_out["metrics"]["total"]}
        assert create.call_count == 0 and call.call_count == 0

        all_dir = tmp_path / f"all_{dataset}"
        res_all = runner.invoke(
            app, _base_args(all_dir) + ["--ablation", "all", "--out", str(all_dir / "out.json")]
        )
        assert res_all.exit_code == 0, res_all.output
        all_out = json.loads((all_dir / "out.json").read_text(encoding="utf-8"))
        assert set(all_out["ablation"].keys()) == {"static", "kernel"}
        assert create.call_count == 0 and call.call_count == 0

        all_llm_dir = tmp_path / f"all_llm_{dataset}"
        res_all_llm = runner.invoke(
            app,
            _base_args(all_llm_dir) + ["--ablation", "all", "--llm", "--out", str(all_llm_dir / "out.json")],
        )
        assert res_all_llm.exit_code == 0, res_all_llm.output
        all_llm_out = json.loads((all_llm_dir / "out.json").read_text(encoding="utf-8"))
        assert set(all_llm_out["ablation"].keys()) == {"static", "kernel", "llm"}

        llm_only_dir = tmp_path / f"llm_only_{dataset}"
        res_llm_only = runner.invoke(
            app,
            _base_args(llm_only_dir) + ["--ablation", "llm", "--out", str(llm_only_dir / "out.json")],
        )
        assert res_llm_only.exit_code == 0, res_llm_only.output
        llm_only_out = json.loads((llm_only_dir / "out.json").read_text(encoding="utf-8"))
        assert llm_only_out["metrics"]["ablation_mode"] == "llm"

        static_llm_dir = tmp_path / f"static_llm_{dataset}"
        res_static = runner.invoke(
            app,
            _base_args(static_llm_dir)
            + ["--ablation", "static", "--llm", "--out", str(static_llm_dir / "out.json")],
        )
        assert res_static.exit_code == 0, res_static.output
        static_out = json.loads((static_llm_dir / "out.json").read_text(encoding="utf-8"))
        assert static_out["metrics"]["ablation_mode"] == "static"


# ---------------------------------------------------------------------------
# Limit semantics (omitted vs explicit 30) & cached subsample boundary
# ---------------------------------------------------------------------------


@pytest.mark.slow
def test_omitted_limit_vs_explicit_30_on_lrb_and_mixed(tmp_path: Path) -> None:
    eff_m_omit, exp_m_omit = resolve_effective_limit("mixed", None)
    eff_m_30, exp_m_30 = resolve_effective_limit("mixed", 30)
    assert (eff_m_omit, exp_m_omit) == (30, False)
    assert (eff_m_30, exp_m_30) == (30, True)

    eff_l_omit, exp_l_omit = resolve_effective_limit("leanreviewbench", None)
    eff_l_30, exp_l_30 = resolve_effective_limit("leanreviewbench", 30)
    assert (eff_l_omit, exp_l_omit) == (None, False)
    assert (eff_l_30, exp_l_30) == (30, True)

    # Create 35 cases in a local LeanReviewBench clone
    cases = [(f"p{i}", f"c{i:02d}", "demo", "misaligned", VAC) for i in range(35)]
    repo = _write_lrb_repo(tmp_path / "LRB35", cases)
    runner = CliRunner()

    omit_dir = tmp_path / "lrb_omit"
    r1 = runner.invoke(
        app,
        ["bench", "--dataset", "leanreviewbench", "--repo-dir", str(repo), "--prepare-only", "--manifest-dir", str(omit_dir)],
    )
    assert r1.exit_code == 0, r1.output
    m1 = json.loads((omit_dir / "manifest.json").read_text(encoding="utf-8"))
    assert m1["selection"]["selected_count"] == 35
    assert m1["selection"]["limit_explicit"] is False
    assert m1["selection"]["requested_limit"] is None
    assert m1["selection"]["effective_limit"] is None

    lim30_dir = tmp_path / "lrb_30"
    r2 = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "leanreviewbench",
            "--repo-dir",
            str(repo),
            "--limit",
            "30",
            "--prepare-only",
            "--manifest-dir",
            str(lim30_dir),
        ],
    )
    assert r2.exit_code == 0, r2.output
    m2 = json.loads((lim30_dir / "manifest.json").read_text(encoding="utf-8"))
    assert m2["selection"]["selected_count"] == 30
    assert m2["selection"]["limit_explicit"] is True
    assert m2["selection"]["requested_limit"] == 30
    assert m2["selection"]["effective_limit"] == 30
    assert m1["experiment_key"] != m2["experiment_key"]


@pytest.mark.slow
def test_cached_subsample_records_boundary_without_refetch(tmp_path: Path) -> None:
    sample_path = _write_mixed_sample(tmp_path / "mixed_sample.json")
    out_dir = tmp_path / "manifest"
    with patch("lean_faith.bench.prepare_mixed_sample", side_effect=AssertionError("must not refetch")):
        res, items = run_mixed_benchmark(
            sample_path=sample_path,
            total_limit=30,
            prepare_only=True,
            manifest_dir=out_dir,
            console=Console(file=StringIO(), force_terminal=False),
        )
    assert res is None and len(items) == 1
    manifest = json.loads((out_dir / "manifest.json").read_text(encoding="utf-8"))
    assert manifest["source"]["source_kind"] == "cached_subsample"
    assert manifest["source"]["is_subsample"] is True
    assert any("subsample" in msg.lower() for msg in manifest["limitations"])


# ---------------------------------------------------------------------------
# Partitioning, reordering invariance, and seed switching
# ---------------------------------------------------------------------------


def test_partition_reorder_invariance_and_seed_switching() -> None:
    items = [
        {
            "id": f"c_{proj}_{i}",
            "dataset": proj,
            "decl_root": f"thm_{i}",
            "label": "aligned",
            "informal_spec": f"spec {proj} {i}",
            "formal_code": CLEAN,
        }
        for proj in ("apap", "arklib", "pnt", "carleson", "etp", "sphere")
        for i in range(2)
    ]
    reversed_items = list(reversed(items))

    _, meta_a = prepare_benchmark_cases(items, split="test", dev_ratio=0.33, seed=42, limit=5)
    _, meta_b = prepare_benchmark_cases(reversed_items, split="test", dev_ratio=0.33, seed=42, limit=5)
    assert meta_a["case_records"] == meta_b["case_records"]
    assert set(meta_a["dev_groups"]).isdisjoint(set(meta_a["test_groups"]))

    # Different seed changes selection / order
    _, meta_c = prepare_benchmark_cases(items, split="test", dev_ratio=0.33, seed=99, limit=5)
    ids_a = [r["case_id"] for r in meta_a["case_records"]]
    ids_c = [r["case_id"] for r in meta_c["case_records"]]
    assert ids_a != ids_c

    # Same snapshot & seed yield byte-identical manifest.json and cases.jsonl
    tc = collect_toolchain_info(python_version="3.12.0", lean_version="Lean 4.29.0", lake_version="Lake 5.0")
    gi = {"commit": "abc", "dirty": False, "worktree_digest": "sha256:" + "0" * 64, "limitations": []}
    li = {"available": True, "files": [], "digest": "sha256:" + "1" * 64, "limitations": []}
    src_meta = {"dataset_kind": "mixed", "source_kind": "sample_file", "entry_count": len(items), "is_subsample": False, "snapshot_digest": "sha256:" + "2" * 64, "note": None}

    man_a, rec_a = build_bench_manifest(
        dataset="mixed",
        dataset_kind="mixed",
        source_meta=src_meta,
        selection_meta=meta_a,
        modes=["static", "kernel"],
        requested_ablation="all",
        llm_preference="unspecified",
        prepare_only=True,
        requested_limit=5,
        limit_explicit=True,
        effective_limit=5,
        flag_threshold=Severity.WARN,
        toolchain=tc,
        git_info=gi,
        lockfile_info=li,
    )
    man_b, rec_b = build_bench_manifest(
        dataset="mixed",
        dataset_kind="mixed",
        source_meta=src_meta,
        selection_meta=meta_b,
        modes=["static", "kernel"],
        requested_ablation="all",
        llm_preference="unspecified",
        prepare_only=True,
        requested_limit=5,
        limit_explicit=True,
        effective_limit=5,
        flag_threshold=Severity.WARN,
        toolchain=tc,
        git_info=gi,
        lockfile_info=li,
    )
    assert man_a == man_b
    assert rec_a == rec_b


# ---------------------------------------------------------------------------
# Three identities: temp dir move, outside-truncation edit, deps, mode, gold, secrets
# ---------------------------------------------------------------------------


def test_three_identities_relocation_outside_truncation_mode_gold_and_secrets(tmp_path: Path) -> None:
    padding = ("-- helper comment\n" * 1000)
    full_code_v1 = f"def outer_helper_val : Nat := 1\n{padding}\n{VAC}"
    full_code_v2 = f"def outer_helper_val : Nat := 2\n{padding}\n{VAC}"

    # Sanity check: the slice centered on `demo` is identical even though outer_helper_val changed!
    slice_v1 = _slice_formal_around_decl(full_code_v1, "demo", max_chars=2000)
    slice_v2 = _slice_formal_around_decl(full_code_v2, "demo", max_chars=2000)
    assert slice_v1 == slice_v2

    def _make_proj(base: Path, code: str, dep_text: str = "leanprover/lean4:v4.29.0\n") -> dict:
        proj = base / "proj"
        fdir = proj / "formal"
        fdir.mkdir(parents=True, exist_ok=True)
        (fdir / "Main.lean").write_text(code, encoding="utf-8")
        (proj / "lean-toolchain").write_text(dep_text, encoding="utf-8")
        return {
            "id": "case_ext",
            "dataset": "proj",
            "decl_root": "demo",
            "label": "misformalized",
            "informal_spec": "bounds",
            "formal_code": slice_v1,
            "formal_dir": str(fdir),
        }

    item_a = _make_proj(tmp_path / "dir_a", full_code_v1)
    item_b = _make_proj(tmp_path / "dir_b", full_code_v1)
    item_out = _make_proj(tmp_path / "dir_out", full_code_v2)
    item_dep = _make_proj(tmp_path / "dir_dep", full_code_v1, dep_text="leanprover/lean4:v4.30.0\n")
    item_gold = dict(item_a, label="aligned")
    item_missing = dict(item_a, formal_dir=str(tmp_path / "does_not_exist"))

    tc1 = collect_toolchain_info(python_version="3.12.0", lean_version="Lean 4.29.0", lake_version="Lake 5.0")
    tc2 = collect_toolchain_info(python_version="3.12.0", lean_version="Lean 4.30.0", lake_version="Lake 5.0")
    gi = {"commit": "abc", "dirty": False, "worktree_digest": "sha256:" + "0" * 64, "limitations": []}
    li = {"available": True, "files": [], "digest": "sha256:" + "1" * 64, "limitations": []}
    src_meta = {"dataset_kind": "mixed", "source_kind": "sample_file", "entry_count": 1, "is_subsample": False, "snapshot_digest": "sha256:" + "2" * 64, "note": None}

    def _build(
        item: dict,
        *,
        mode: str = "kernel",
        flag: Severity = Severity.WARN,
        model: str = "gpt-5.4-mini",
        tc=tc1,
        base_url: str | None = None,
        retention: str | None = None,
    ):
        _, sel = prepare_benchmark_cases(
            [item],
            split="all",
            seed=42,
            toolchain_digest=tc["digest"],
            slice_fn=lambda it: (it["informal_spec"], it["formal_code"]),
        )
        return build_bench_manifest(
            dataset="mixed",
            dataset_kind="mixed",
            source_meta=src_meta,
            selection_meta=sel,
            modes=[mode],  # type: ignore[list-item]
            requested_ablation=mode,
            llm_preference="allow" if mode == "llm" else "unspecified",
            prepare_only=True,
            requested_limit=None,
            limit_explicit=False,
            effective_limit=30,
            flag_threshold=flag,
            model=model,
            base_url=base_url,
            retention=retention,
            toolchain=tc,
            git_info=gi,
            lockfile_info=li,
        )

    man_a, rec_a = _build(item_a)
    man_b, rec_b = _build(item_b)
    # 1. Moving temp directory does NOT change any identity!
    assert rec_a[0]["pair_key"] == rec_b[0]["pair_key"]
    assert man_a["experiment_key"] == man_b["experiment_key"]
    assert rec_a[0]["resume_keys"]["kernel"] == rec_b[0]["resume_keys"]["kernel"]

    # 2. Editing real executed source OUTSIDE truncation window invalidates resume_key & experiment_key!
    man_out, rec_out = _build(item_out)
    assert rec_out[0]["formal_slice_digest"] == rec_a[0]["formal_slice_digest"]
    assert rec_out[0]["execution_files_digest"] != rec_a[0]["execution_files_digest"]
    assert rec_out[0]["resume_keys"]["kernel"] != rec_a[0]["resume_keys"]["kernel"]
    assert man_out["experiment_key"] != man_a["experiment_key"]

    # 3. Editing dependency file invalidates resume_key!
    _, rec_dep = _build(item_dep)
    assert rec_dep[0]["dependency_env_digest"] != rec_a[0]["dependency_env_digest"]
    assert rec_dep[0]["resume_keys"]["kernel"] != rec_a[0]["resume_keys"]["kernel"]

    # 4. Switching mode preserves pair_key, changes experiment_key and resume_key!
    man_st, rec_st = _build(item_a, mode="static")
    man_llm, rec_llm = _build(item_a, mode="llm")
    assert rec_st[0]["pair_key"] == rec_a[0]["pair_key"] == rec_llm[0]["pair_key"]
    assert len({man_st["experiment_key"], man_a["experiment_key"], man_llm["experiment_key"]}) == 3
    assert len({rec_st[0]["resume_keys"]["static"], rec_a[0]["resume_keys"]["kernel"], rec_llm[0]["resume_keys"]["llm"]}) == 3

    # 5. Changing threshold changes experiment_key and resume_key, keeps pair_key!
    man_hi, rec_hi = _build(item_a, flag=Severity.HIGH)
    assert rec_hi[0]["pair_key"] == rec_a[0]["pair_key"]
    assert man_hi["experiment_key"] != man_a["experiment_key"]
    assert rec_hi[0]["resume_keys"]["kernel"] != rec_a[0]["resume_keys"]["kernel"]

    # 6. Changing model changes LLM experiment_key & resume_key, keeps pair_key!
    man_llm2, rec_llm2 = _build(item_a, mode="llm", model="deepseek-chat")
    assert rec_llm2[0]["pair_key"] == rec_llm[0]["pair_key"]
    assert man_llm2["experiment_key"] != man_llm["experiment_key"]
    assert rec_llm2[0]["resume_keys"]["llm"] != rec_llm[0]["resume_keys"]["llm"]

    # 7. Changing toolchain changes experiment_key & resume_key, keeps pair_key!
    man_tc, rec_tc = _build(item_a, tc=tc2)
    assert rec_tc[0]["pair_key"] == rec_a[0]["pair_key"]
    assert man_tc["experiment_key"] != man_a["experiment_key"]
    assert rec_tc[0]["resume_keys"]["kernel"] != rec_a[0]["resume_keys"]["kernel"]

    # 8. Changing gold changes all three identities!
    man_g, rec_g = _build(item_gold)
    assert rec_g[0]["pair_key"] != rec_a[0]["pair_key"]
    assert man_g["experiment_key"] != man_a["experiment_key"]
    assert rec_g[0]["resume_keys"]["kernel"] != rec_a[0]["resume_keys"]["kernel"]

    # 9. Credentials in base_url are stripped and do NOT affect keys!
    man_sec, rec_sec = _build(item_a, mode="llm", base_url="https://user:secretpass@api.example.com:8443/v1?api_key=TOPSECRET")
    assert sanitize_base_url("https://user:secretpass@api.example.com:8443/v1?api_key=TOPSECRET") == "https://api.example.com:8443"
    assert "TOPSECRET" not in json.dumps(man_sec)
    assert "secretpass" not in json.dumps(man_sec)
    man_clean, rec_clean = _build(item_a, mode="llm", base_url="https://api.example.com:8443")
    assert man_sec["experiment_key"] == man_clean["experiment_key"]
    assert rec_sec[0]["resume_keys"]["llm"] == rec_clean[0]["resume_keys"]["llm"]

    # 10. Missing formal_dir marks case unverified & non-reusable!
    man_miss, rec_miss = _build(item_missing)
    assert rec_miss[0]["input_verified"] is False
    assert rec_miss[0]["reusable"] is False
    assert any("non-reusable" in msg.lower() for msg in man_miss["limitations"])

    # 11. Retention default digest_only vs explicit replay_allowed
    assert man_a["retention"] == "digest_only" and man_a["replay_allowed"] is False
    man_rp, _ = _build(item_a, retention="replay_allowed")
    assert man_rp["retention"] == "replay_allowed" and man_rp["replay_allowed"] is True

    # 12. Write manifest atomically and verify UTF-8 canonical output
    mp, cp = write_bench_manifest(tmp_path / "written", man_a, rec_a)
    assert mp.is_file() and cp.is_file()
    assert json.loads(mp.read_text(encoding="utf-8")) == man_a
    assert json.loads(cp.read_text(encoding="utf-8").strip()) == rec_a[0]


# ---------------------------------------------------------------------------
# Acceptance-fix regressions (1-5)
# ---------------------------------------------------------------------------


@pytest.mark.slow
def test_fix1_prepare_only_protects_sentinels_and_always_writes_isolated_manifest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, model_spy
) -> None:
    create, call = model_spy
    runner = CliRunner()
    reports_dir = tmp_path / "reports"
    reports_dir.mkdir()
    sentinel_path = reports_dir / "manifest.json"
    sentinel_bytes = json.dumps({"sentinel": True, "owner": "unrelated"}).encode("utf-8")
    sentinel_path.write_bytes(sentinel_bytes)

    sample = _write_mixed_sample(tmp_path / "mixed_sample.json")
    out_json = reports_dir / "results.json"

    # 1. mixed --prepare-only --out reports/results.json MUST NOT touch reports/manifest.json
    res = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "mixed",
            "--sample-file",
            str(sample),
            "--prepare-only",
            "--out",
            str(out_json),
        ],
    )
    assert res.exit_code == 0, res.output
    assert sentinel_path.read_bytes() == sentinel_bytes
    iso_dir = reports_dir / "results_manifest"
    assert (iso_dir / "manifest.json").is_file()
    assert (iso_dir / "cases.jsonl").is_file()
    assert "manifest.json" in res.output and "cases.jsonl" in res.output

    # 2. Explicit --manifest-dir reports holding an unrelated sentinel MUST fail cleanly
    res_bad = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "mixed",
            "--sample-file",
            str(sample),
            "--prepare-only",
            "--manifest-dir",
            str(reports_dir),
        ],
    )
    assert res_bad.exit_code == 2, res_bad.output
    assert "refusing to overwrite" in res_bad.output.lower()
    assert sentinel_path.read_bytes() == sentinel_bytes

    # 3. Same experiment re-prepared into the same D1 manifest dir succeeds cleanly
    res_repeat = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "mixed",
            "--sample-file",
            str(sample),
            "--prepare-only",
            "--manifest-dir",
            str(iso_dir),
        ],
    )
    assert res_repeat.exit_code == 0, res_repeat.output

    # 4. Different dataset_kind into existing D1 manifest dir MUST be blocked
    res_cross = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "seed",
            "--prepare-only",
            "--manifest-dir",
            str(iso_dir),
        ],
    )
    assert res_cross.exit_code == 2, res_cross.output
    assert json.loads((iso_dir / "manifest.json").read_text(encoding="utf-8"))["dataset_kind"] == "mixed"

    # 5. --out colliding with sample source is rejected before writing anything
    orig_sample = sample.read_bytes()
    res_out_col = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "mixed",
            "--sample-file",
            str(sample),
            "--prepare-only",
            "--out",
            str(sample),
        ],
    )
    assert res_out_col.exit_code == 2, res_out_col.output
    assert sample.read_bytes() == orig_sample

    # 6. Stray unrelated cases.jsonl without D1 manifest.json is protected
    stray_dir = tmp_path / "stray"
    stray_dir.mkdir()
    stray_cases = stray_dir / "cases.jsonl"
    stray_bytes = b'{"unrelated": true}\n'
    stray_cases.write_bytes(stray_bytes)
    res_stray = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "mixed",
            "--sample-file",
            str(sample),
            "--prepare-only",
            "--manifest-dir",
            str(stray_dir),
        ],
    )
    assert res_stray.exit_code == 2, res_stray.output
    assert stray_cases.read_bytes() == stray_bytes

    # 7. seed --prepare-only with neither --out nor --manifest-dir writes isolated manifest & cases
    seed_work = tmp_path / "seed_cwd"
    _write_mini_seed(seed_work / "benchmarks" / "seed_cases", count=2)
    orig_seed_manifest = (seed_work / "benchmarks" / "seed_cases" / "manifest.json").read_bytes()
    monkeypatch.chdir(seed_work)
    res_seed = runner.invoke(app, ["bench", "--dataset", "seed", "--prepare-only"])
    assert res_seed.exit_code == 0, res_seed.output
    default_seed_dir = seed_work / ".lean-faith-bench" / "seed" / "manifest"
    assert (default_seed_dir / "manifest.json").is_file()
    assert (default_seed_dir / "cases.jsonl").is_file()
    assert "manifest.json" in res_seed.output and "cases.jsonl" in res_seed.output
    assert (seed_work / "benchmarks" / "seed_cases" / "manifest.json").read_bytes() == orig_seed_manifest

    # 8. leanreviewbench --prepare-only without --out/--manifest-dir also writes isolated files
    lrb_repo = _write_lrb_repo(tmp_path / "LRB_iso", [("pA", "c1", "demo", "misaligned", VAC)])
    res_lrb = runner.invoke(
        app,
        ["bench", "--dataset", "leanreviewbench", "--repo-dir", str(lrb_repo), "--prepare-only"],
    )
    assert res_lrb.exit_code == 0, res_lrb.output
    default_lrb_dir = seed_work / ".lean-faith-bench" / "leanreviewbench" / "manifest"
    assert (default_lrb_dir / "manifest.json").is_file()
    assert (default_lrb_dir / "cases.jsonl").is_file()
    assert create.call_count == 0 and call.call_count == 0


def test_fix2_local_dependencies_and_empty_formal_code_non_reusable(tmp_path: Path) -> None:
    seed_dir = tmp_path / "seed"
    seed_dir.mkdir()
    helper = seed_dir / "Helper.lean"
    local = seed_dir / "Local.lean"
    unrelated = seed_dir / "OtherCase.lean"
    case_file = seed_dir / "01_case.lean"

    helper.write_text("def helperVal : Nat := 1\n", encoding="utf-8")
    local.write_text("import Helper\ndef bound : Nat := helperVal + 10\n", encoding="utf-8")
    unrelated.write_text("theorem unrelated : True := trivial\n", encoding="utf-8")
    case_file.write_text("import Local\ntheorem demo (x : Nat) (h : x > bound) : x > 0 := by omega\n", encoding="utf-8")

    item = {
        "id": "s1",
        "file": "01_case.lean",
        "decl": "demo",
        "label": "aligned",
        "informal_spec": "bound check",
    }
    fp1 = fingerprint_case_inputs(item, base_dir=seed_dir, toolchain_digest="sha256:tc")
    assert fp1["input_verified"] is True and fp1["reusable"] is True
    dep_paths = {e["rel_path"] for e in fp1["dependency_files"]}
    assert {"Local.lean", "Helper.lean"}.issubset(dep_paths)

    # Editing unrelated sibling does NOT invalidate s1
    unrelated.write_text("theorem unrelated : 1 = 1 := rfl\n", encoding="utf-8")
    fp_unrel = fingerprint_case_inputs(item, base_dir=seed_dir, toolchain_digest="sha256:tc")
    assert fp_unrel["execution_files_digest"] == fp1["execution_files_digest"]
    assert fp_unrel["dependency_env_digest"] == fp1["dependency_env_digest"]

    # Editing direct local dependency invalidates digests
    local.write_text("import Helper\ndef bound : Nat := helperVal + 999\n", encoding="utf-8")
    fp2 = fingerprint_case_inputs(item, base_dir=seed_dir, toolchain_digest="sha256:tc")
    assert fp2["execution_files_digest"] != fp1["execution_files_digest"]
    assert fp2["dependency_env_digest"] != fp1["dependency_env_digest"]

    # Editing transitive local dependency invalidates digests
    helper.write_text("def helperVal : Nat := 42\n", encoding="utf-8")
    fp3 = fingerprint_case_inputs(item, base_dir=seed_dir, toolchain_digest="sha256:tc")
    assert fp3["execution_files_digest"] != fp2["execution_files_digest"]
    assert fp3["dependency_env_digest"] != fp2["dependency_env_digest"]

    # Removing imported Local.lean marks case unverified & non-reusable
    local.unlink()
    fp_missing_dep = fingerprint_case_inputs(item, base_dir=seed_dir, toolchain_digest="sha256:tc")
    assert fp_missing_dep["input_verified"] is False
    assert fp_missing_dep["reusable"] is False
    assert any("unverified import" in msg.lower() and "count=" in msg and "digest=sha256:" in msg for msg in fp_missing_dep["limitations"])
    assert all("Local" not in msg for msg in fp_missing_dep["limitations"])

    # Empty / missing / whitespace-only formal_code without file or formal_dir -> non-reusable
    for bad_code in (None, "", "   \n\t  "):
        empty_item = {
            "id": "empty_case",
            "dataset": "proj",
            "decl_root": "demo",
            "label": "aligned",
            "informal_spec": "spec",
        }
        if bad_code is not None:
            empty_item["formal_code"] = bad_code
        fp_empty = fingerprint_case_inputs(empty_item, toolchain_digest="sha256:tc")
        assert fp_empty["execution_input_source"] == "empty_formal_code"
        assert fp_empty["execution_files"] == []
        assert fp_empty["input_verified"] is False
        assert fp_empty["reusable"] is False
        assert fp_empty["limitations"]

    # Unverifiable external import in embedded snippet -> non-reusable
    fp_ext_imp = fingerprint_case_inputs(
        {
            "id": "ext_imp",
            "dataset": "proj",
            "decl_root": "demo",
            "label": "aligned",
            "informal_spec": "spec",
            "formal_code": "import Mathlib.Tactic\ntheorem demo : True := by trivial\n",
        },
        toolchain_digest="sha256:tc",
    )
    assert fp_ext_imp["input_verified"] is False
    assert fp_ext_imp["reusable"] is False
    assert any("unverified import" in msg.lower() and "count=" in msg and "digest=sha256:" in msg for msg in fp_ext_imp["limitations"])
    assert all("Mathlib" not in msg for msg in fp_ext_imp["limitations"])


@pytest.mark.slow
def test_fix3_implementation_identity_in_keys_and_untracked_sources(tmp_path: Path) -> None:
    import subprocess

    items = [
        {
            "id": "k1",
            "dataset": "proj",
            "decl_root": "demo",
            "label": "aligned",
            "informal_spec": "spec",
            "formal_code": CLEAN,
        }
    ]
    _, sel = prepare_benchmark_cases(items, split="all", seed=42, toolchain_digest="sha256:tc")
    tc = collect_toolchain_info(python_version="3.12.0", lean_version="Lean 4.34.1", lake_version="Lake 5.0")
    li = {"available": True, "files": [], "digest": "sha256:" + "1" * 64, "limitations": []}
    src_meta = {
        "dataset_kind": "mixed",
        "source_kind": "sample_file",
        "entry_count": 1,
        "is_subsample": False,
        "snapshot_digest": "sha256:" + "2" * 64,
        "note": None,
    }
    impl_fixed = {"available": True, "file_count": 1, "digest": "sha256:" + "3" * 64, "limitations": []}

    def _mk(commit: str, wt: str, impl=impl_fixed):
        return build_bench_manifest(
            dataset="mixed",
            dataset_kind="mixed",
            source_meta=src_meta,
            selection_meta=sel,
            modes=["kernel"],
            requested_ablation="kernel",
            llm_preference="unspecified",
            prepare_only=True,
            requested_limit=1,
            limit_explicit=True,
            effective_limit=1,
            flag_threshold=Severity.WARN,
            toolchain=tc,
            git_info={"commit": commit, "dirty": False, "worktree_digest": wt, "limitations": []},
            lockfile_info=li,
            implementation_info=impl,
        )

    m_base, r_base = _mk("aaa", "sha256:" + "a" * 64)
    m_commit, r_commit = _mk("bbb", "sha256:" + "a" * 64)
    m_wt, r_wt = _mk("aaa", "sha256:" + "b" * 64)

    # Different commit or worktree_digest MUST invalidate experiment_key and resume_key, keeping pair_key
    assert r_commit[0]["pair_key"] == r_base[0]["pair_key"] == r_wt[0]["pair_key"]
    assert m_commit["experiment_key"] != m_base["experiment_key"]
    assert r_commit[0]["resume_keys"]["kernel"] != r_base[0]["resume_keys"]["kernel"]
    assert m_wt["experiment_key"] != m_base["experiment_key"]
    assert r_wt[0]["resume_keys"]["kernel"] != r_base[0]["resume_keys"]["kernel"]

    # Real temporary git repo: test generated output invariance & untracked Python/Lean content
    repo = tmp_path / "repo"
    (repo / "src" / "lean_faith").mkdir(parents=True)
    (repo / "lean").mkdir(parents=True)
    (repo / "src" / "lean_faith" / "mod.py").write_text("X = 1\n", encoding="utf-8")
    (repo / "lean" / "Probe.lean").write_text("def p : Nat := 1\n", encoding="utf-8")

    safe = repo.resolve().as_posix()
    subprocess.run(["git", "-c", f"safe.directory={safe}", "init"], cwd=repo, check=True, capture_output=True)
    subprocess.run(["git", "-c", f"safe.directory={safe}", "config", "user.email", "t@example.com"], cwd=repo, check=True)
    subprocess.run(["git", "-c", f"safe.directory={safe}", "config", "user.name", "T"], cwd=repo, check=True)
    subprocess.run(["git", "-c", f"safe.directory={safe}", "add", "."], cwd=repo, check=True)
    subprocess.run(["git", "-c", f"safe.directory={safe}", "commit", "-m", "init"], cwd=repo, check=True, capture_output=True)

    gi0 = collect_git_info(repo)
    im0 = collect_implementation_info(repo)

    # Generated report MUST NOT perturb implementation digest or worktree_digest
    (repo / "reports").mkdir()
    (repo / "reports" / "out.json").write_text('{"result": 123}\n', encoding="utf-8")
    gi_rep = collect_git_info(repo)
    im_rep = collect_implementation_info(repo)
    assert gi_rep["worktree_digest"] == gi0["worktree_digest"]
    assert im_rep["digest"] == im0["digest"]

    # Untracked Python source content change MUST invalidate both digests
    extra_py = repo / "src" / "lean_faith" / "extra.py"
    extra_py.write_text("Y = 1\n", encoding="utf-8")
    gi_u1 = collect_git_info(repo)
    im_u1 = collect_implementation_info(repo)
    assert gi_u1["worktree_digest"] != gi0["worktree_digest"]
    assert im_u1["digest"] != im0["digest"]

    extra_py.write_text("Y = 2\n", encoding="utf-8")
    gi_u2 = collect_git_info(repo)
    im_u2 = collect_implementation_info(repo)
    assert gi_u2["worktree_digest"] != gi_u1["worktree_digest"]
    assert im_u2["digest"] != im_u1["digest"]

    # Untracked Lean source content change MUST invalidate both digests
    extra_lean = repo / "lean" / "Extra.lean"
    extra_lean.write_text("def q : Nat := 1\n", encoding="utf-8")
    gi_l1 = collect_git_info(repo)
    im_l1 = collect_implementation_info(repo)
    assert gi_l1["worktree_digest"] != gi_u2["worktree_digest"]
    assert im_l1["digest"] != im_u2["digest"]

    # Relocated copy of repo yields identical implementation digest
    repo_copy = tmp_path / "repo_relocated"
    shutil.copytree(repo, repo_copy)
    assert collect_implementation_info(repo_copy)["digest"] == im_l1["digest"]


@pytest.mark.slow
def test_fix4_per_mode_workers_budget_matches_single_vs_all_all_datasets(tmp_path: Path) -> None:
    assert resolve_mode_workers("seed", "llm", 1, cpu_count=8) == 1
    assert resolve_mode_workers("seed", "llm", 10, cpu_count=8) == 1
    assert resolve_mode_workers("seed", "kernel", 1, cpu_count=8) == 1
    assert resolve_mode_workers("seed", "kernel", 4, cpu_count=8) == 4
    assert resolve_mode_workers("seed", "static", 10, cpu_count=8) == 6
    assert resolve_mode_workers("seed", "static", 10, cpu_count=2) == 2
    assert resolve_mode_workers("mixed", "kernel", 2) == 2
    assert resolve_mode_workers("mixed", "llm", 10) == 4
    assert resolve_mode_workers("leanreviewbench", "kernel", 2, requested_workers=8) == 2
    assert resolve_mode_workers("leanreviewbench", "kernel", 10, requested_workers=3) == 3

    runner = CliRunner()
    sample = _write_mixed_sample(tmp_path / "m.json")
    repo = _write_lrb_repo(
        tmp_path / "LRB",
        [("projA", "c1", "demo", "misaligned", VAC), ("projB", "c2", "ok", "aligned", CLEAN)],
    )

    for dataset in ("seed", "mixed", "leanreviewbench"):
        def _args(mdir: Path, ds: str = dataset) -> list[str]:
            a = ["bench", "--dataset", ds, "--prepare-only", "--manifest-dir", str(mdir)]
            if ds == "seed":
                a += ["--limit", "4"]
            elif ds == "mixed":
                a += ["--sample-file", str(sample)]
            else:
                a += ["--repo-dir", str(repo), "--workers", "3"]
            return a

        all_dir = tmp_path / f"{dataset}_all"
        r_all = runner.invoke(app, _args(all_dir) + ["--ablation", "all", "--llm"])
        assert r_all.exit_code == 0, (dataset, r_all.output)
        m_all = json.loads((all_dir / "manifest.json").read_text(encoding="utf-8"))
        c_all = (all_dir / "cases.jsonl").read_text(encoding="utf-8")
        assert m_all["budget"] is None
        assert m_all["llm_preference"] == "allow"
        assert m_all["requested_ablation"] == "all"
        assert m_all["modes"] == ["static", "kernel", "llm"]

        for mode in ("static", "kernel", "llm"):
            single_dir = tmp_path / f"{dataset}_{mode}"
            extra = ["--ablation", mode]
            if mode == "llm":
                extra.append("--llm")
            r_one = runner.invoke(app, _args(single_dir) + extra)
            assert r_one.exit_code == 0, (dataset, mode, r_one.output)
            m_one = json.loads((single_dir / "manifest.json").read_text(encoding="utf-8"))
            c_one = (single_dir / "cases.jsonl").read_text(encoding="utf-8")
            assert m_one["budget"] == m_all["experiments"][mode]["budget"]
            assert m_one["experiments"][mode] == m_all["experiments"][mode]
            assert m_one["experiment_key"] == m_all["experiments"][mode]["experiment_key"]
            assert m_one["cases_digest"] == m_all["cases_digest"]
            recs_all = [json.loads(ln) for ln in c_all.splitlines() if ln.strip()]
            recs_one = [json.loads(ln) for ln in c_one.splitlines() if ln.strip()]
            assert len(recs_all) == len(recs_one)
            for ra, ro in zip(recs_all, recs_one, strict=True):
                assert ra["pair_key"] == ro["pair_key"]
                assert ra["resume_keys"][mode] == ro["resume_keys"][mode]

        if dataset == "seed":
            assert m_all["experiments"]["llm"]["budget"]["workers"] == 1
            assert m_all["experiments"]["kernel"]["budget"]["workers"] == resolve_mode_workers("seed", "kernel", 4)

    # Specifically verify single-case seed --prepare-only --ablation all --llm records workers=1
    one_all_dir = tmp_path / "seed_one_all"
    r_one_all = runner.invoke(
        app,
        ["bench", "--dataset", "seed", "--limit", "1", "--prepare-only", "--ablation", "all", "--llm", "--manifest-dir", str(one_all_dir)],
    )
    assert r_one_all.exit_code == 0, r_one_all.output
    m_one_all = json.loads((one_all_dir / "manifest.json").read_text(encoding="utf-8"))
    for mode in ("static", "kernel", "llm"):
        assert m_one_all["experiments"][mode]["budget"]["workers"] == 1


def test_fix5_source_sanitization_portable_windows_and_posix_paths() -> None:
    # Relative dataset sources preserved verbatim
    assert sanitize_source_label("MechMath/LeanReviewBench/datasets/apap/projects/c1") == (
        "MechMath/LeanReviewBench/datasets/apap/projects/c1"
    )
    assert sanitize_source_label("LARK-Lab/FormalRx-Test") == "LARK-Lab/FormalRx-Test"
    assert sanitize_source_label("fixture/one/p") == "fixture/one/p"

    # Windows and POSIX absolute temp paths stripped to portable logical labels
    win_a = r"C:\Users\alice\AppData\Local\Temp\pytest-111\proj\case.lean"
    win_b = r"D:\ci_tmp\pytest-222\other\case.lean"
    pos_a = "/tmp/pytest-333/proj/case.lean"
    pos_b = "/var/folders/xy/pytest-444/case.lean"
    assert sanitize_source_label(win_a) == sanitize_source_label(win_b) == "local/case.lean"
    assert sanitize_source_label(pos_a) == sanitize_source_label(pos_b) == "local/case.lean"

    ds_win = r"C:\tmp\runA\LRB\datasets\apap\projects\case_1\Main.lean"
    ds_pos = "/var/tmp/runB/LRB/datasets/apap/projects/case_1/Main.lean"
    assert sanitize_source_label(ds_win) == sanitize_source_label(ds_pos) == "datasets/apap/projects/case_1/Main.lean"

    tc = collect_toolchain_info(python_version="3.12.0", lean_version="Lean 4.34.1", lake_version="Lake 5.0")
    gi = {"commit": "abc", "dirty": False, "worktree_digest": "sha256:" + "0" * 64, "limitations": []}
    li = {"available": True, "files": [], "digest": "sha256:" + "1" * 64, "limitations": []}
    impl = {"available": True, "file_count": 1, "digest": "sha256:" + "3" * 64, "limitations": []}
    src_meta = {
        "dataset_kind": "mixed",
        "source_kind": "sample_file",
        "entry_count": 1,
        "is_subsample": False,
        "snapshot_digest": "sha256:" + "2" * 64,
        "note": None,
    }

    def _run_src(src: str):
        item = {
            "id": "abs_case",
            "source": src,
            "decl_root": "demo",
            "label": "aligned",
            "informal_spec": "spec",
            "formal_code": CLEAN,
        }
        _, sel = prepare_benchmark_cases([item], split="all", seed=42, toolchain_digest=tc["digest"])
        return build_bench_manifest(
            dataset="mixed",
            dataset_kind="mixed",
            source_meta=src_meta,
            selection_meta=sel,
            modes=["kernel"],
            requested_ablation="kernel",
            llm_preference="unspecified",
            prepare_only=True,
            requested_limit=1,
            limit_explicit=True,
            effective_limit=1,
            flag_threshold=Severity.WARN,
            toolchain=tc,
            git_info=gi,
            lockfile_info=li,
            implementation_info=impl,
        )

    man_w1, rec_w1 = _run_src(win_a)
    man_w2, rec_w2 = _run_src(win_b)
    man_p1, rec_p1 = _run_src(pos_a)

    # All three identities match across Windows & POSIX absolute temp dirs
    assert man_w1["experiment_key"] == man_w2["experiment_key"] == man_p1["experiment_key"]
    assert rec_w1[0]["pair_key"] == rec_w2[0]["pair_key"] == rec_p1[0]["pair_key"]
    assert rec_w1[0]["resume_keys"]["kernel"] == rec_w2[0]["resume_keys"]["kernel"] == rec_p1[0]["resume_keys"]["kernel"]
    assert rec_w1[0]["source"] == "local/case.lean"
    assert rec_w1[0]["project_group"] == "local/case.lean"
    dumped = json.dumps(man_w1) + json.dumps(rec_w1)
    assert "pytest-111" not in dumped
    assert "AppData" not in dumped
    assert "C:" not in dumped


# ---------------------------------------------------------------------------
# Secondary review regressions (real Lean probe path & Unicode/escaped imports)
# ---------------------------------------------------------------------------


@pytest.mark.slow
def test_secondary_review_1_real_lean_probe_path_and_missing_impl_non_reusable(
    tmp_path: Path,
) -> None:
    # 1. Real repo implementation digest MUST include src/lean_faith/lean_probe/Extract.lean
    real_impl = collect_implementation_info()
    assert real_impl["available"] is True
    assert real_impl["has_python"] is True
    assert real_impl["has_lean"] is True
    assert real_impl["digest"] is not None

    # 2. Non-git temp dir with a package .py and src/lean_faith/lean_probe/Extract.lean:
    #    editing ONLY Extract.lean MUST change implementation digest and manifest keys.
    fake_repo = tmp_path / "no_git_repo"
    probe_lean = fake_repo / "src" / "lean_faith" / "lean_probe" / "Extract.lean"
    probe_lean.parent.mkdir(parents=True)
    (fake_repo / "src" / "lean_faith" / "mod.py").write_text("X = 1\n", encoding="utf-8")
    probe_lean.write_text("def extract : Nat := 1\n", encoding="utf-8")
    # Bundled _seed_cases MUST be excluded from implementation digest
    seed_bundle = fake_repo / "src" / "lean_faith" / "_seed_cases"
    seed_bundle.mkdir(parents=True)
    (seed_bundle / "01.lean").write_text("theorem s : True := trivial\n", encoding="utf-8")

    impl_v1 = collect_implementation_info(fake_repo)
    assert impl_v1["available"] is True
    assert impl_v1["has_python"] is True
    assert impl_v1["has_lean"] is True
    assert impl_v1["file_count"] == 2

    # Editing _seed_cases does NOT perturb implementation digest
    (seed_bundle / "01.lean").write_text("theorem s : 1 = 1 := rfl\n", encoding="utf-8")
    assert collect_implementation_info(fake_repo)["digest"] == impl_v1["digest"]

    # Editing src/lean_faith/lean_probe/Extract.lean MUST perturb digest
    probe_lean.write_text("def extract : Nat := 2\n", encoding="utf-8")
    impl_v2 = collect_implementation_info(fake_repo)
    assert impl_v2["digest"] != impl_v1["digest"]

    # Git worktree_digest MUST also track src/lean_faith/lean_probe/Extract.lean
    import subprocess

    git_repo = tmp_path / "git_probe_repo"
    gp = git_repo / "src" / "lean_faith" / "lean_probe" / "Extract.lean"
    gp.parent.mkdir(parents=True)
    (git_repo / "src" / "lean_faith" / "mod.py").write_text("X = 1\n", encoding="utf-8")
    gp.write_text("def extract : Nat := 1\n", encoding="utf-8")
    safe = git_repo.resolve().as_posix()
    subprocess.run(["git", "-c", f"safe.directory={safe}", "init"], cwd=git_repo, check=True, capture_output=True)
    subprocess.run(["git", "-c", f"safe.directory={safe}", "config", "user.email", "t@example.com"], cwd=git_repo, check=True)
    subprocess.run(["git", "-c", f"safe.directory={safe}", "config", "user.name", "T"], cwd=git_repo, check=True)
    subprocess.run(["git", "-c", f"safe.directory={safe}", "add", "."], cwd=git_repo, check=True)
    subprocess.run(["git", "-c", f"safe.directory={safe}", "commit", "-m", "init"], cwd=git_repo, check=True, capture_output=True)
    gi0 = collect_git_info(git_repo)
    gp.write_text("def extract : Nat := 99\n", encoding="utf-8")
    gi1 = collect_git_info(git_repo)
    assert gi1["dirty"] is True
    assert gi1["worktree_digest"] != gi0["worktree_digest"]

    # 3. Missing implementation metadata MUST mark manifest and all cases non-reusable
    empty_repo = tmp_path / "empty_impl_repo"
    empty_repo.mkdir()
    impl_missing = collect_implementation_info(empty_repo)
    assert impl_missing["available"] is False
    assert impl_missing["digest"] is None

    items = [{"id": "r1", "dataset": "proj", "decl_root": "demo", "label": "aligned", "informal_spec": "s", "formal_code": CLEAN}]
    _, sel = prepare_benchmark_cases(items, split="all", seed=42, toolchain_digest="sha256:tc")
    tc = collect_toolchain_info(python_version="3.12.0", lean_version="Lean 4.34.1", lake_version="Lake 5.0")
    li = {"available": True, "files": [], "digest": "sha256:" + "1" * 64, "limitations": []}
    src_meta = {
        "dataset_kind": "mixed",
        "source_kind": "sample_file",
        "entry_count": 1,
        "is_subsample": False,
        "snapshot_digest": "sha256:" + "2" * 64,
        "note": None,
    }
    man_unv, recs_unv = build_bench_manifest(
        dataset="mixed",
        dataset_kind="mixed",
        source_meta=src_meta,
        selection_meta=sel,
        modes=["kernel"],
        requested_ablation="kernel",
        llm_preference="unspecified",
        prepare_only=True,
        requested_limit=1,
        limit_explicit=True,
        effective_limit=1,
        flag_threshold=Severity.WARN,
        toolchain=tc,
        git_info={"commit": None, "dirty": None, "worktree_digest": None, "limitations": []},
        lockfile_info=li,
        implementation_info=impl_missing,
    )
    assert man_unv["reusable"] is False
    assert recs_unv[0]["reusable"] is False
    assert any("implementation" in msg.lower() and "non-reusable" in msg.lower() for msg in man_unv["limitations"])

    # With confirmed implementation digest, case and manifest remain reusable
    man_ok, recs_ok = build_bench_manifest(
        dataset="mixed",
        dataset_kind="mixed",
        source_meta=src_meta,
        selection_meta=sel,
        modes=["kernel"],
        requested_ablation="kernel",
        llm_preference="unspecified",
        prepare_only=True,
        requested_limit=1,
        limit_explicit=True,
        effective_limit=1,
        flag_threshold=Severity.WARN,
        toolchain=tc,
        git_info={"commit": "abc", "dirty": False, "worktree_digest": "sha256:" + "0" * 64, "limitations": []},
        lockfile_info=li,
        implementation_info=impl_v1,
    )
    assert man_ok["reusable"] is True
    assert recs_ok[0]["reusable"] is True


def test_secondary_review_2_unicode_escaped_public_and_unparseable_imports(tmp_path: Path) -> None:
    seed_dir = tmp_path / "seed_unicode"
    seed_dir.mkdir()
    math_mod = seed_dir / "\u6570\u5b66.lean"
    escaped_mod = seed_dir / "My Mod" / "Sub.lean"
    escaped_mod.parent.mkdir(parents=True)
    pub_mod = seed_dir / "PubHelper.lean"
    main_file = seed_dir / "Main.lean"

    math_mod.write_text("def \u5e38\u6570 : Nat := 1\n", encoding="utf-8")
    escaped_mod.write_text("def val : Nat := 2\n", encoding="utf-8")
    pub_mod.write_text("def pubVal : Nat := 3\n", encoding="utf-8")
    main_file.write_text(
        "import \u6570\u5b66\n"
        "import \u00abMy Mod\u00bb.\u00abSub\u00bb\n"
        "public import PubHelper -- trailing comment\n"
        'def note : String := "import ShouldBeIgnored"\n'
        "theorem demo : True := trivial\n",
        encoding="utf-8",
    )

    item = {
        "id": "u1",
        "file": "Main.lean",
        "decl": "demo",
        "label": "aligned",
        "informal_spec": "unicode dep",
    }
    fp1 = fingerprint_case_inputs(item, base_dir=seed_dir, toolchain_digest="sha256:tc")
    assert fp1["input_verified"] is True and fp1["reusable"] is True
    dep_paths = {e["rel_path"] for e in fp1["dependency_files"]}
    assert {"\u6570\u5b66.lean", "My Mod/Sub.lean", "PubHelper.lean"}.issubset(dep_paths)

    # Editing Unicode dependency \u6570\u5b66.lean invalidates digests
    math_mod.write_text("def \u5e38\u6570 : Nat := 42\n", encoding="utf-8")
    fp2 = fingerprint_case_inputs(item, base_dir=seed_dir, toolchain_digest="sha256:tc")
    assert fp2["execution_files_digest"] != fp1["execution_files_digest"]
    assert fp2["dependency_env_digest"] != fp1["dependency_env_digest"]

    # Editing escaped \u00abMy Mod\u00bb.\u00abSub\u00bb dependency invalidates digests
    escaped_mod.write_text("def val : Nat := 99\n", encoding="utf-8")
    fp3 = fingerprint_case_inputs(item, base_dir=seed_dir, toolchain_digest="sha256:tc")
    assert fp3["execution_files_digest"] != fp2["execution_files_digest"]
    assert fp3["dependency_env_digest"] != fp2["dependency_env_digest"]

    # Editing public import PubHelper.lean invalidates digests
    pub_mod.write_text("def pubVal : Nat := 100\n", encoding="utf-8")
    fp4 = fingerprint_case_inputs(item, base_dir=seed_dir, toolchain_digest="sha256:tc")
    assert fp4["execution_files_digest"] != fp3["execution_files_digest"]
    assert fp4["dependency_env_digest"] != fp3["dependency_env_digest"]

    # Unparseable imports MUST conservatively mark input_verified=False and reusable=False
    for idx, bad_stmt in enumerate(
        (
            "import",
            "import \u00abunclosed",
            "import Foo Bar",
            "import Foo..Bar",
            "import 123Bad",
            "public import ../escape",
        )
    ):
        bad_file = seed_dir / f"Bad{idx}.lean"
        bad_file.write_text(f"{bad_stmt}\ntheorem t : True := trivial\n", encoding="utf-8")
        fp_bad = fingerprint_case_inputs(
            {"id": f"b{idx}", "file": bad_file.name, "decl": "t", "label": "aligned", "informal_spec": "s"},
            base_dir=seed_dir,
            toolchain_digest="sha256:tc",
        )
        assert fp_bad["input_verified"] is False, bad_stmt
        assert fp_bad["reusable"] is False, bad_stmt
        assert any("unparseable" in msg.lower() for msg in fp_bad["limitations"]), bad_stmt

    # Unparseable import inside embedded formal_code is also non-reusable
    fp_emb_bad = fingerprint_case_inputs(
        {
            "id": "eb",
            "dataset": "proj",
            "decl_root": "t",
            "label": "aligned",
            "informal_spec": "s",
            "formal_code": "import \u00abunclosed\ntheorem t : True := trivial\n",
        },
        toolchain_digest="sha256:tc",
    )
    assert fp_emb_bad["input_verified"] is False
    assert fp_emb_bad["reusable"] is False
    assert any("unparseable" in msg.lower() for msg in fp_emb_bad["limitations"])


@pytest.mark.slow
def test_digest_only_import_diagnostics_never_leak_raw_text(
    tmp_path: Path, model_spy
) -> None:
    create, call = model_spy
    runner = CliRunner()

    s_emb_bad = "PRIVATE_SENTINEL_EMB_BAD"
    s_emb_unv = "PRIVATE_SENTINEL_EMB_UNV"
    s_file_bad = "PRIVATE_SENTINEL_FILE_BAD"
    s_file_unv = "PRIVATE_SENTINEL_FILE_UNV"
    s_dir_bad = "PRIVATE_SENTINEL_DIR_BAD"
    s_dir_unv = "PRIVATE_SENTINEL_DIR_UNV"
    all_sentinels = (s_emb_bad, s_emb_unv, s_file_bad, s_file_unv, s_dir_bad, s_dir_unv)

    # 1. Embedded formal_code via mixed CLI --prepare-only (default digest_only)
    sample = tmp_path / "diag_sample.json"
    sample.write_text(
        json.dumps(
            [
                {
                    "id": "diag_emb",
                    "dataset": "diag",
                    "source": "fixture/diag/emb",
                    "label": "aligned",
                    "informal_spec": "spec",
                    "decl_root": "demo",
                    "formal_code": (
                        f"import \u00abbroken {s_emb_bad}\n"
                        f"import Unknown_{s_emb_unv}\n"
                        "theorem demo : True := trivial\n"
                    ),
                }
            ]
        ),
        encoding="utf-8",
    )
    emb_out = tmp_path / "emb_manifest"
    res = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "mixed",
            "--sample-file",
            str(sample),
            "--prepare-only",
            "--manifest-dir",
            str(emb_out),
        ],
    )
    assert res.exit_code == 0, res.output
    emb_man_text = (emb_out / "manifest.json").read_text(encoding="utf-8")
    emb_cases_text = (emb_out / "cases.jsonl").read_text(encoding="utf-8")
    emb_rec = json.loads(emb_cases_text.strip())
    assert emb_rec["input_verified"] is False
    assert emb_rec["reusable"] is False
    assert any("unparseable import" in m and "count=1" in m and "digest=sha256:" in m for m in emb_rec["limitations"])
    assert any("unverified import" in m and "count=1" in m and "digest=sha256:" in m for m in emb_rec["limitations"])
    for blob in (emb_man_text, emb_cases_text, res.output):
        for s in all_sentinels:
            assert s not in blob

    # 2. Local file via seed CLI --prepare-only
    seed_dir = tmp_path / "diag_seed"
    seed_dir.mkdir()
    (seed_dir / "01_bad.lean").write_text(
        f"import \u00abbroken {s_file_bad}\n"
        f"import Unknown_{s_file_unv}\n"
        "theorem demo : True := trivial\n",
        encoding="utf-8",
    )
    fp_file = fingerprint_case_inputs(
        {"id": "df1", "file": "01_bad.lean", "decl": "demo", "label": "aligned", "informal_spec": "s"},
        base_dir=seed_dir,
        toolchain_digest="sha256:tc",
    )
    assert fp_file["input_verified"] is False and fp_file["reusable"] is False
    assert any("unparseable import" in m and "count=1" in m and "digest=sha256:" in m for m in fp_file["limitations"])
    assert any("unverified import" in m and "count=1" in m and "digest=sha256:" in m for m in fp_file["limitations"])
    fp_file_json = json.dumps(fp_file, ensure_ascii=False)
    for s in all_sentinels:
        assert s not in fp_file_json

    # 3. formal_dir via leanreviewbench CLI --prepare-only
    lrb_repo = _write_lrb_repo(
        tmp_path / "LRB_diag",
        [
            (
                "diagProj",
                "c1",
                "demo",
                "aligned",
                (
                    f"import \u00abbroken {s_dir_bad}\n"
                    f"import Unknown_{s_dir_unv}\n"
                    "theorem demo : True := trivial\n"
                ),
            )
        ],
    )
    lrb_out = tmp_path / "lrb_diag_manifest"
    res_lrb = runner.invoke(
        app,
        [
            "bench",
            "--dataset",
            "leanreviewbench",
            "--repo-dir",
            str(lrb_repo),
            "--prepare-only",
            "--manifest-dir",
            str(lrb_out),
        ],
    )
    assert res_lrb.exit_code == 0, res_lrb.output
    lrb_man_text = (lrb_out / "manifest.json").read_text(encoding="utf-8")
    lrb_cases_text = (lrb_out / "cases.jsonl").read_text(encoding="utf-8")
    lrb_rec = json.loads(lrb_cases_text.strip())
    assert lrb_rec["input_verified"] is False
    assert lrb_rec["reusable"] is False
    assert any("unparseable import" in m and "count=1" in m and "digest=sha256:" in m for m in lrb_rec["limitations"])
    assert any("unverified import" in m and "count=1" in m and "digest=sha256:" in m for m in lrb_rec["limitations"])
    for blob in (lrb_man_text, lrb_cases_text, res_lrb.output):
        for s in all_sentinels:
            assert s not in blob

    assert create.call_count == 0 and call.call_count == 0


def test_same_line_and_header_modifier_imports(tmp_path: Path) -> None:
    # 1. Exact reproduction from acceptance-fix: `prelude import Init import Defs`
    d1 = tmp_path / "prelude_same_line"
    d1.mkdir()
    defs = d1 / "Defs.lean"
    top = d1 / "Top.lean"
    defs.write_text("def localX : Nat := 7\n", encoding="utf-8")
    top.write_text("prelude import Init import Defs\n#check localX\n", encoding="utf-8")
    item_top = {
        "id": "sl1",
        "file": "Top.lean",
        "decl": "localX",
        "label": "aligned",
        "informal_spec": "same-line prelude import",
    }
    fp1 = fingerprint_case_inputs(item_top, base_dir=d1, toolchain_digest="sha256:tc")
    assert fp1["input_verified"] is True and fp1["reusable"] is True
    assert "Defs.lean" in {e["rel_path"] for e in fp1["execution_files"]}
    assert "Defs.lean" in {e["rel_path"] for e in fp1["dependency_files"]}

    defs.write_text("def localX : Nat := 8\n", encoding="utf-8")
    fp2 = fingerprint_case_inputs(item_top, base_dir=d1, toolchain_digest="sha256:tc")
    assert fp2["input_verified"] is True and fp2["reusable"] is True
    assert fp2["execution_files_digest"] != fp1["execution_files_digest"]
    assert fp2["dependency_env_digest"] != fp1["dependency_env_digest"]

    # 2. `module public import Defs` and `prelude/-c-/import Init/-c-/import Defs`
    for idx, header in enumerate(
        (
            "module public import Defs\n#check localX\n",
            "module prelude meta import all Defs\n#check localX\n",
            "prelude/-c-/import Init/-c-/import Defs\n#check localX\n",
            "import Init public import Defs\n#check localX\n",
            "module public import Defs #check localX\n",
            'import Defs def note := "import Ignored"\n',
        )
    ):
        case_dir = tmp_path / f"hdr_{idx}"
        case_dir.mkdir()
        c_defs = case_dir / "Defs.lean"
        c_top = case_dir / "Top.lean"
        c_defs.write_text("def localX : Nat := 7\n", encoding="utf-8")
        c_top.write_text(header, encoding="utf-8")
        fa = fingerprint_case_inputs(item_top, base_dir=case_dir, toolchain_digest="sha256:tc")
        assert fa["input_verified"] is True and fa["reusable"] is True, header
        assert "Defs.lean" in {e["rel_path"] for e in fa["dependency_files"]}, header
        c_defs.write_text("def localX : Nat := 8\n", encoding="utf-8")
        fb = fingerprint_case_inputs(item_top, base_dir=case_dir, toolchain_digest="sha256:tc")
        assert fb["execution_files_digest"] != fa["execution_files_digest"], header
        assert fb["dependency_env_digest"] != fa["dependency_env_digest"], header

    # 3. Same-line multiple local imports + transitive `module public import` chain
    d_chain = tmp_path / "chain"
    d_chain.mkdir()
    leaf = d_chain / "Leaf.lean"
    mid = d_chain / "Mid.lean"
    extra = d_chain / "Extra.lean"
    root = d_chain / "Root.lean"
    leaf.write_text("def leafVal : Nat := 1\n", encoding="utf-8")
    mid.write_text("module public import Leaf\n", encoding="utf-8")
    extra.write_text("def extraVal : Nat := 2\n", encoding="utf-8")
    root.write_text("prelude import Init import Mid import Extra\n#check leafVal\n", encoding="utf-8")
    item_root = {
        "id": "chain1",
        "file": "Root.lean",
        "decl": "leafVal",
        "label": "aligned",
        "informal_spec": "transitive same-line",
    }
    fc1 = fingerprint_case_inputs(item_root, base_dir=d_chain, toolchain_digest="sha256:tc")
    assert fc1["input_verified"] is True and fc1["reusable"] is True
    assert {"Mid.lean", "Extra.lean", "Leaf.lean"}.issubset(
        {e["rel_path"] for e in fc1["dependency_files"]}
    )
    leaf.write_text("def leafVal : Nat := 99\n", encoding="utf-8")
    fc2 = fingerprint_case_inputs(item_root, base_dir=d_chain, toolchain_digest="sha256:tc")
    assert fc2["execution_files_digest"] != fc1["execution_files_digest"]
    assert fc2["dependency_env_digest"] != fc1["dependency_env_digest"]

    # 4. formal_dir: external parent dep via same-line import & unverified import disables reuse
    f_parent = tmp_path / "fdir_parent"
    f_dir = f_parent / "proj"
    f_dir.mkdir(parents=True)
    shared = f_parent / "SharedDefs.lean"
    shared.write_text("def sharedX : Nat := 10\n", encoding="utf-8")
    (f_dir / "Main.lean").write_text(
        "prelude import Init import SharedDefs\n#check sharedX\n", encoding="utf-8"
    )
    item_dir = {
        "id": "fd1",
        "formal_dir": str(f_dir),
        "decl_root": "sharedX",
        "label": "aligned",
        "informal_spec": "formal_dir same-line",
    }
    fd1 = fingerprint_case_inputs(item_dir, toolchain_digest="sha256:tc")
    assert fd1["input_verified"] is True and fd1["reusable"] is True
    assert "SharedDefs.lean" in {e["rel_path"] for e in fd1["dependency_files"]}
    shared.write_text("def sharedX : Nat := 20\n", encoding="utf-8")
    fd2 = fingerprint_case_inputs(item_dir, toolchain_digest="sha256:tc")
    assert fd2["execution_files_digest"] != fd1["execution_files_digest"]
    assert fd2["dependency_env_digest"] != fd1["dependency_env_digest"]

    (f_dir / "Main.lean").write_text(
        "module public import UnknownDirDep\n#check sharedX\n", encoding="utf-8"
    )
    fd_unv = fingerprint_case_inputs(item_dir, toolchain_digest="sha256:tc")
    assert fd_unv["input_verified"] is False and fd_unv["reusable"] is False
    assert "UnknownDirDep" not in json.dumps(fd_unv, ensure_ascii=False)

    # 5. Embedded formal_code: same-line unverified and malformed imports disable reuse without leaking raw text
    sentinel_mod = "PRIVATE_SAMELINE_MOD"
    sentinel_bad = "PRIVATE_SAMELINE_BAD"
    for bad_code, expected_tag, sentinel in (
        (f"prelude import Init import {sentinel_mod}\n#check x\n", "unverified import", sentinel_mod),
        (f"module public import {sentinel_mod}\n#check x\n", "unverified import", sentinel_mod),
        (f"prelude import Init import \u00abbroken {sentinel_bad}\n", "unparseable import", sentinel_bad),
        ("prelude import Init import\n", "unparseable import", sentinel_bad),
        ("module public import\n", "unparseable import", sentinel_bad),
    ):
        fe = fingerprint_case_inputs(
            {
                "id": "emb_sl",
                "dataset": "proj",
                "decl_root": "x",
                "label": "aligned",
                "informal_spec": "s",
                "formal_code": bad_code,
            },
            toolchain_digest="sha256:tc",
        )
        assert fe["input_verified"] is False and fe["reusable"] is False, bad_code
        assert any(expected_tag in m for m in fe["limitations"]), (bad_code, fe["limitations"])
        assert sentinel not in json.dumps(fe, ensure_ascii=False), bad_code

    # 6. Malformed same-line import variants on file path
    for idx, bad_stmt in enumerate(
        (
            "prelude import Init import",
            "module public import",
            "import Defs import \u00abunclosed",
            "import Defs Bar",
            "import Init prelude import Defs",
            "import Init\nmodule\nimport Defs",
            "import all\ntheorem t : True := trivial",
            "import\ntheorem t : True := trivial",
        )
    ):
        bd = tmp_path / f"bad_sl_{idx}"
        bd.mkdir()
        (bd / "Bad.lean").write_text(bad_stmt + "\n", encoding="utf-8")
        fb = fingerprint_case_inputs(
            {"id": f"bsl{idx}", "file": "Bad.lean", "decl": "t", "label": "aligned", "informal_spec": "s"},
            base_dir=bd,
            toolchain_digest="sha256:tc",
        )
        assert fb["input_verified"] is False and fb["reusable"] is False, bad_stmt
        assert any("unparseable" in m.lower() for m in fb["limitations"]), (bad_stmt, fb["limitations"])

    # 7. Negative controls: strings, line/block comments, and non-import modifiers
    neg_controls = (
        'def s : String := "prelude import Init import Fake"\n',
        'def s : String := "module public import Fake"\n',
        "-- prelude import Init import Fake\ndef x : Nat := 1\n",
        "/- module public import Fake -/\ndef x : Nat := 1\n",
        "/- outer /- import Fake -/ still comment -/\ndef x : Nat := 1\n",
        "public def x : Nat := 1\n",
        "meta def x : Nat := 1\n",
        "private theorem t : True := trivial\n",
        'prelude\ndef s : String := "import Fake"\n',
        'module\ndef s : String := "public import Fake"\n',
    )
    for idx, src in enumerate(neg_controls):
        mods, bad = _parse_lean_imports(src)
        assert mods == [] and bad == [], (src, mods, bad)
        nd = tmp_path / f"neg_{idx}"
        nd.mkdir()
        (nd / "Neg.lean").write_text(src, encoding="utf-8")
        fn = fingerprint_case_inputs(
            {"id": f"neg{idx}", "file": "Neg.lean", "decl": "x", "label": "aligned", "informal_spec": "s"},
            base_dir=nd,
            toolchain_digest="sha256:tc",
        )
        assert fn["input_verified"] is True and fn["reusable"] is True, src
        assert fn["dependency_files"] == [], (src, fn["dependency_files"])
