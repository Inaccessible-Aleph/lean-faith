import json
import os

import pytest

from lean_faith import bench


def sample(tmp_path):
    root = tmp_path / "repo"
    project = root / "datasets/demo/projects/v1"
    formal = project / "formal"
    (formal / "dep").mkdir(parents=True)
    (formal / "dep/Proof.lean").write_text(
        "namespace Test\ntheorem chosen : True := trivial\nend Test\n"
    )
    (formal / "Main.lean").write_text("import dep.Proof\n")
    (project / "project.json").write_text(
        json.dumps(
            {"id": "v1", "targets": [{"declaration": "Test.chosen", "file": "formal/Main.lean"}]}
        )
    )
    item = dict(
        id="lrb_v1",
        source="MechMath/LeanReviewBench/datasets/demo/projects/v1",
        decl_root="Test.chosen",
        formal_code="this is not a Lean module",
        informal_spec="True",
        label="aligned",
    )
    file = tmp_path / "sample.json"
    file.write_text(json.dumps([item]))
    return root, formal, file


def test_mixed_freezes_bound_sources_and_worker_budget(tmp_path):
    repo, formal, file = sample(tmp_path)
    original = file.read_bytes()

    def freeze(tag):
        out = tmp_path / tag
        bench.run_mixed_benchmark(
            file, repo_dir=repo, workers=1, prepare_only=True, ablation="static", manifest_dir=out
        )
        return json.loads((out / "cases.jsonl").read_bytes())

    old = freeze("first")
    assert old["execution_input_source"] == "formal_dir"
    assert {x["rel_path"] for x in old["execution_files"]} == {"Main.lean", "dep/Proof.lean"}
    with (formal / "dep/Proof.lean").open("a") as f:
        f.write("-- new snapshot\n")
    assert freeze("second")["pair_key"] != old["pair_key"]
    assert file.read_bytes() == original


@pytest.mark.parametrize("bad", ["../outside", "missing", "mismatch"])
def test_bad_binding_cannot_run_snippet(tmp_path, bad):
    repo, formal, file = sample(tmp_path)
    (item,) = json.loads(file.read_bytes())
    if bad == "mismatch":
        item["decl_root"] = "Other.chosen"
    else:
        item["source"] = item["source"].replace("/v1", "/" + bad)
    file.write_text(json.dumps([item]))
    with pytest.raises(ValueError, match="LeanReviewBench"):
        bench.run_mixed_benchmark(file, repo_dir=repo, prepare_only=True, ablation="static")


@pytest.mark.slow
def test_real_dependency_root_and_no_cross_case_leak(tmp_path):
    repo, formal, file = sample(tmp_path)
    before = os.environ.get("LEAN_PATH")
    for n in [1, 2]:
        runs = []
        bench.run_mixed_benchmark(
            file,
            repo_dir=repo,
            ablation="static",
            workers=1,
            manifest_dir=tmp_path / f"m{n}",
            on_canonical_run=runs.append,
        )
        (result,) = runs[0].results
        assert result.terminal_status == ("scored" if n == 1 else "error"), result.to_dict()
        assert os.environ.get("LEAN_PATH") == before
        assert not list(formal.rglob("*.olean"))
        (formal / "dep/Proof.lean").write_text(
            "namespace Test\ntheorem other : True := trivial\nend Test\n"
        )


def test_cli_binds_before_prepare_and_preserves_non_lrb(tmp_path):
    from typer.testing import CliRunner

    from lean_faith.cli import app

    repo, _, file = sample(tmp_path)
    (item,) = json.loads(file.read_bytes())
    item["formal_dir"] = str(tmp_path / "obsolete")
    other = dict(
        id="external",
        source="LARK-Lab/FormalRx-Test",
        informal_spec="True",
        formal_code="theorem other : True := trivial",
        label="aligned",
    )
    file.write_text(json.dumps([item, other]))
    out = tmp_path / "freeze"
    result = CliRunner().invoke(
        app,
        [
            "bench",
            "--dataset",
            "mixed",
            "--sample-file",
            str(file),
            "--repo-dir",
            str(repo),
            "--prepare-only",
            "--manifest-dir",
            str(out),
            "--ablation",
            "static",
            "--workers",
            "1",
        ],
    )
    assert result.exit_code == 0, result.output
    recs = {
        x["case_id"]: x for x in map(json.loads, (out / "cases.jsonl").read_bytes().splitlines())
    }
    assert recs["lrb_v1"]["execution_input_source"] == "formal_dir"
    assert recs["external"]["execution_input_source"] != "formal_dir"
    budget = json.loads((out / "manifest.json").read_bytes())["experiments"]["static"]["budget"]
    assert budget["workers"] == 1 and budget["extra"]["project_extract_timeout_s"] == 900


def test_unbound_rendered_review_snippet_fails_closed(tmp_path):
    _, _, file = sample(tmp_path)
    (item,) = json.loads(file.read_bytes())
    item["formal_code"] = (
        "-- TARGET DECLARATION UNDER REVIEW: Test.chosen\ntheorem chosen : True := trivial"
    )
    file.write_text(json.dumps([item]))
    with pytest.raises(ValueError, match="--repo-dir"):
        bench.run_mixed_benchmark(
            file, prepare_only=True, ablation="static", manifest_dir=tmp_path / "out"
        )


def test_frozen_files_checked_before_build(tmp_path):
    from lean_faith.bench_manifest import fingerprint_case_inputs
    from lean_faith.bench_project import bind_project, compiled_project

    repo, formal, file = sample(tmp_path)
    item = bind_project(json.loads(file.read_bytes())[0], repo)
    rec = fingerprint_case_inputs(item)
    (formal / "dep/Proof.lean").write_text("theorem changed : True := trivial")
    with pytest.raises(ValueError, match="input changed"), compiled_project(formal, rec):
        pytest.fail("stale input was used")


def test_transitive_build_order_and_cleanup(tmp_path, monkeypatch):
    from types import SimpleNamespace

    from lean_faith import bench_project as bp
    from lean_faith import lean_runner
    from lean_faith.bench_manifest import fingerprint_case_inputs

    repo, formal, file = sample(tmp_path)
    (formal / "dep/Proof.lean").write_text("module\npublic import dep.Zed\n")
    (formal / "dep/Zed.lean").write_text("def z : Nat := 1\n")
    (formal / "dep/Zed.olean").write_bytes(b"stale")
    item = bp.bind_project(json.loads(file.read_bytes())[0], repo)
    rec = fingerprint_case_inputs(item)
    calls = []

    def build(args, *, cwd, timeout_s):
        assert not (cwd / "dep/Zed.olean").exists()
        assert not lean_runner.worker_enabled()
        assert lean_runner._base_env()["LEAN_PATH"].split(os.pathsep)[0] == str(cwd)
        calls.append(args[-1])
        return SimpleNamespace(returncode=int(len(calls) > 1), timed_out=False)

    monkeypatch.setattr(bp, "run_lean_command", build)
    monkeypatch.setenv("LEAN_PATH", "prior")
    with pytest.raises(RuntimeError, match="compilation failed"), bp.compiled_project(formal, rec):
        pytest.fail("broken dependency accepted")
    assert calls == ["dep/Zed.lean", "dep/Proof.lean"]
    assert lean_runner._base_env()["LEAN_PATH"] == "prior"


@pytest.mark.slow
def test_real_nested_namespace_and_exclusion(tmp_path):
    repo, formal, file = sample(tmp_path)
    (item,) = json.loads(file.read_bytes())
    item["formal_code"] = "namespace Test\nnamespace Test\ntheorem chosen : True := trivial"
    file.write_text(json.dumps([item]))
    (formal / "dep/Proof.lean").write_text("namespace Test\ndef chosen : Nat := 0\nend Test\n")
    runs = []
    bench.run_mixed_benchmark(
        file, repo_dir=repo, ablation="static", workers=1, on_canonical_run=runs.append
    )
    (result,) = runs[0].results
    assert result.terminal_status == "error"
    assert result.extra_meta["target_status"] == "excluded"
