"""Bind trusted LeanReviewBench inputs before freezing, then isolate each module tree."""

from __future__ import annotations

import json
import tempfile
from collections.abc import Iterator, Mapping
from contextlib import contextmanager
from graphlib import TopologicalSorter
from pathlib import Path
from typing import Any

from lean_faith.bench_manifest import _IGNORED_DEP_DIRS, _parse_lean_imports, hash_file_normalized
from lean_faith.lean_runner import isolated_lean_path, run_lean_command

LRB_PREFIX = "MechMath/LeanReviewBench/"
PROJECT_TIMEOUT = 900.0


def bind_project(item: dict[str, Any], repo_dir: Path) -> dict[str, Any]:
    """Use only the selected checkout. Never follow a cached absolute formal_dir."""
    source = str(item.get("source") or "")
    if not source.startswith(LRB_PREFIX):
        return item
    parts = source.removeprefix(LRB_PREFIX).split("/")
    if (
        len(parts) != 4
        or parts[0] != "datasets"
        or parts[2] != "projects"
        or any(p in ("", ".", "..") or "\\" in p or ":" in p for p in parts)
    ):
        raise ValueError("Invalid LeanReviewBench source path")
    repo = repo_dir.resolve()
    project = repo.joinpath(*parts)
    formal = project / "formal"
    meta = project / "project.json"
    if (
        formal.resolve() != formal
        or meta.resolve() != meta
        or not meta.is_file()
        or not formal.is_dir()
    ):
        raise ValueError(f"Missing or redirected LeanReviewBench project: {source}")
    try:
        data = json.loads(meta.read_text(encoding="utf-8"))
        roots = [t["declaration"] for t in data["targets"]]
    except (KeyError, TypeError, ValueError) as exc:
        raise ValueError(f"Invalid LeanReviewBench metadata: {source}") from exc
    if (
        data.get("id") != parts[-1]
        or not all(roots)
        or roots != str(item.get("decl_root") or "").split(";")
    ):
        raise ValueError(f"LeanReviewBench project/target mismatch: {source}")
    if item.get("file"):
        raise ValueError("Conflicting LeanReviewBench input file")
    files = project_files(formal)
    if not files or any(p.resolve() != p for p in files):
        raise ValueError(f"Empty or redirected LeanReviewBench sources: {source}")
    return {**item, "formal_dir": str(formal)}


def project_files(formal: Path) -> list[Path]:
    return sorted(
        p
        for p in formal.rglob("*.lean")
        if p.is_file() and not _IGNORED_DEP_DIRS.intersection(p.relative_to(formal).parts)
    )


@contextmanager
def compiled_project(formal: Path, record: Mapping[str, Any]) -> Iterator[Path]:
    """Compile only local imports, in dependency order, in a fresh per-case search path.

    External libraries come from the caller's pinned Lean environment. No Lake
    configuration or stale build products from the sample tree are copied.
    """
    expected = {f["rel_path"]: f["sha256"] for f in record["execution_files"]}
    with tempfile.TemporaryDirectory(prefix="lf-lrb-") as tmp:
        work = Path(tmp).resolve()
        files = project_files(formal)
        modules = {p.relative_to(formal).with_suffix("").parts for p in files}
        if not files or len(files) != len(expected):
            raise ValueError("LeanReviewBench file inventory changed")
        graph = TopologicalSorter()
        imported = set()
        for p in files:
            rel = p.relative_to(formal)
            if p.resolve() != p or rel.as_posix() not in expected:
                raise ValueError("Unexpected LeanReviewBench source")
            dest = work / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(p.read_bytes())
            if hash_file_normalized(dest)[0] != expected[rel.as_posix()]:
                raise ValueError(f"LeanReviewBench input changed: {rel}")
            mods, bad = _parse_lean_imports(dest.read_text(encoding="utf-8"))
            if bad:
                raise ValueError(f"Unresolved import syntax in {rel}")
            for mod in mods:
                if mod[0] == "dep" and tuple(mod) not in modules:
                    raise ValueError(f"Missing local dependency in {rel}")
                if tuple(mod) in modules:
                    imported.add(tuple(mod))
                    graph.add(rel.with_suffix("").parts, tuple(mod))
        with isolated_lean_path(work):
            for mod in graph.static_order():
                if mod not in imported:
                    continue
                path = Path(*mod)
                result = run_lean_command(
                    [
                        "-j1",
                        "-o",
                        path.with_suffix(".olean").as_posix(),
                        path.with_suffix(".lean").as_posix(),
                    ],
                    cwd=work,
                    timeout_s=PROJECT_TIMEOUT,
                )
                if result.returncode or result.timed_out:
                    reason = "timeout" if result.timed_out else "compilation failed"
                    raise RuntimeError(f"LeanReviewBench {reason}: {path}")
            yield work
