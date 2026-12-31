"""Declaration-level incremental Git diff auditing with BASE-vs-HEAD equivalence and security checks."""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import tomllib
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import TYPE_CHECKING, Any

from lean_faith.audit_result import canonical_digest
from lean_faith.cache import VerdictCache
from lean_faith.config import (
    ProjectConfig,
    detect_config_weakening,
    load_project_config,
    parse_project_config_text,
)
from lean_faith.dep_slicer import DeclBlock
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DeclIR,
    ExcludedConstIR,
    Finding,
    LocalDefIR,
    ProbeOutput,
    SCIDimension,
    Severity,
    compute_fingerprint,
)
from lean_faith.lean_runner import (
    _base_env,
    _get_lean_version_and_prefix,
    extract_files_batch,
    find_lake_root,
)
from lean_faith.spec_resolver import resolve_spec

if TYPE_CHECKING:
    from lean_faith.pipeline import AuditConfig, ExecutionPlan

_CORE_LEAN_ROOTS = frozenset({"Init", "Std", "Lean", "Lake"})
_LAKE_META_FILES = ("lakefile.toml", "lakefile.lean", "lean-toolchain", "lake-manifest.json")
_HEX_SHA_RE = re.compile(r"^[0-9a-f]{40,64}$")
_LAKE_NIL_HASH = "00000000000006bb"
_LEAN_VERSION_COMMIT_RE = re.compile(r"commit\s+([0-9a-f]{7,64})", re.IGNORECASE)
_LEAN_TRACE_VERSION_RE = re.compile(r"^Lean\s+([^,\s]+)(?:,\s*commit\s+([0-9a-f]{7,64}))?", re.IGNORECASE)
_OUT_HASH_RE = re.compile(r"^([0-9a-f]+)\.(olean(?:\.server|\.private)?)$")
_LAKE_HASH_SCRIPT = """import Lake
def main (args : List String) : IO Unit := do
  let manifest ← IO.FS.readFile (System.FilePath.mk args.head!)
  for rawLine in manifest.splitOn "\n" do
    let line := String.ofList (rawLine.toList.reverse.dropWhile (· == '\r')).reverse
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | [idx, mode, fp] =>
      try
        let h ← if mode == "text" then Lake.computeTextFileHash fp else Lake.computeBinFileHash fp
        IO.println s!"{idx}\tOK\t{h}"
      catch e =>
        IO.println s!"{idx}\tERR\t{e}"
    | _ => pure ()
"""


@dataclass(frozen=True)
class DiffFileEntry:
    """Single changed `.lean` entry parsed from NUL-delimited `git diff --name-status -z`."""

    status: str  # normalized: "A", "M", "D", "R"
    raw_status: str  # raw git status token, e.g. "A", "M", "D", "R100"
    base_rel: str | None = None
    head_rel: str | None = None
    logical_path: Path | None = None


@dataclass
class SideSnapshot:
    """Committed Git snapshot provenance and completeness metadata for one side of a diff."""

    commit: str
    rel_path: str
    blob_sha: str | None = None
    source_digest: str | None = None
    config_digest: str | None = None
    deps_digest: str | None = None
    toolchain_digest: str | None = None
    snapshot_digest: str = ""
    snapshot_complete: bool = True
    incomplete_reasons: list[str] = field(default_factory=list)
    source: str = "git_commit"


@dataclass
class ResolvedDiff:
    """Resolved commit-to-commit diff binding requested ref, merge-base, and HEAD."""

    ok: bool
    base_ref: str
    repo_root: Path | None = None
    base_commit: str | None = None
    merge_base: str | None = None
    head: str | None = None
    entries: list[DiffFileEntry] = field(default_factory=list)
    files: list[Path] = field(default_factory=list)
    deleted: list[str] = field(default_factory=list)
    rename_map: dict[Path, str] = field(default_factory=dict)
    status_by_file: dict[Path, str] = field(default_factory=dict)
    config_changed: bool = False
    error: str | None = None
    error_code: str | None = None
    hint: str | None = None


@dataclass
class GitDiffStatus:
    """Structured outcome of running `git diff --name-status -z` against a base ref."""

    ok: bool
    base_ref: str
    files: list[Path] = field(default_factory=list)
    deleted: list[str] = field(default_factory=list)
    rename_map: dict[Path, str] = field(default_factory=dict)
    merge_base: str | None = None
    head: str | None = None
    error: str | None = None
    base_commit: str | None = None
    status_by_file: dict[Path, str] = field(default_factory=dict)
    entries: list[DiffFileEntry] = field(default_factory=list)
    config_changed: bool = False
    error_code: str | None = None
    hint: str | None = None


@dataclass
class DiffExecutionMeta:
    """Structured Git diff provenance and status metadata consumed by Protocol 2.0 reporting."""

    git_base: str
    merge_base: str | None = None
    head: str | None = None
    fatal_error: str | None = None
    empty_reason: str | None = None
    base_decls_by_file: dict[Path, dict[str, DeclIR]] = field(default_factory=dict)
    head_ir_by_file: dict[Path, ProbeOutput] = field(default_factory=dict)
    deleted_probes: dict[str, ProbeOutput] = field(default_factory=dict)
    config_finding_results: list[DeclAuditResult] = field(default_factory=list)
    project_cfg: ProjectConfig = field(default_factory=ProjectConfig)
    execution_plan: ExecutionPlan | None = None
    missing_head_files: list[Path] = field(default_factory=list)
    base_commit: str | None = None
    base_snapshots: dict[Path, SideSnapshot] = field(default_factory=dict)
    head_snapshots: dict[Path, SideSnapshot] = field(default_factory=dict)
    deleted_snapshots: dict[str, SideSnapshot] = field(default_factory=dict)
    read_errors: list[str] = field(default_factory=list)
    snapshot_incomplete_files: dict[Path, list[str]] = field(default_factory=dict)
    status_by_file: dict[Path, str] = field(default_factory=dict)
    rename_map: dict[Path, str] = field(default_factory=dict)
    config_changed: bool = False
    source_origin: str = "git_commit"
    head_sources_by_file: dict[Path, str] = field(default_factory=dict)
    base_sources_by_file: dict[Path, str] = field(default_factory=dict)
    base_config_digest: str | None = None
    head_config_digest: str | None = None
    error_code: str | None = None
    hint: str | None = None


def _sha256_bytes(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def _git_blob_sha1(data: bytes) -> str:
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data).hexdigest()


def _normalize_repo_rel(rel: str) -> str | None:
    """Validate and normalize a repository-relative POSIX path from Git output."""
    if not rel:
        return None
    norm = rel.replace("\\", "/")
    if norm.startswith("/") or re.match(r"^[A-Za-z]:", norm):
        return None
    parts = norm.split("/")
    if any(p in ("", "..") for p in parts):
        return None
    return norm


def _run_git(repo_dir: Path, *args: str) -> subprocess.CompletedProcess[bytes]:
    """Run a Git command returning raw bytes without modifying repository or global config."""
    try:
        return subprocess.run(
            ["git", *args],
            cwd=str(repo_dir),
            # Git for Windows can block on the pipe already being read by the MCP server.
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=False,
        )
    except OSError as exc:
        return subprocess.CompletedProcess(
            args=["git", *args],
            returncode=127,
            stdout=b"",
            stderr=str(exc).encode("utf-8", errors="replace"),
        )


def _decode_stderr(data: bytes, fallback: str) -> str:
    txt = data.decode("utf-8", errors="replace").strip()
    return txt or fallback


def _git_rev_parse(repo_dir: Path, *args: str) -> str | None:
    proc = _run_git(repo_dir, *args)
    if proc.returncode != 0:
        return None
    val = proc.stdout.decode("utf-8", errors="replace").strip()
    return val or None


def _git_rev_parse_commit(repo_dir: Path, ref: str) -> tuple[str | None, str | None]:
    """Resolve `ref` strictly to a commit SHA."""
    proc = _run_git(repo_dir, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    if proc.returncode != 0:
        return None, _decode_stderr(proc.stderr or proc.stdout, f"git rev-parse exited with code {proc.returncode}")
    sha = proc.stdout.decode("utf-8", errors="replace").strip()
    if not sha or not _HEX_SHA_RE.match(sha):
        return None, f"Unexpected commit SHA output for {ref!r}: {sha!r}"
    return sha, None


def _parse_name_status_z(
    raw: bytes,
    repo_root: Path,
) -> tuple[
    list[DiffFileEntry],
    list[Path],
    list[str],
    dict[Path, str],
    dict[Path, str],
    bool,
    str | None,
]:
    """Parse NUL-delimited `git diff --name-status -z` output strictly.

    Handles A, M, D, R<score> (including `.lean` -> non-`.lean` and non-`.lean` -> `.lean`
    extension switches) and preserves spaces, tabs, newlines, and non-ASCII Unicode paths.
    """
    try:
        decoded = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        return [], [], [], {}, {}, False, f"Non-UTF-8 path in git diff output: {exc}"

    if not decoded:
        return [], [], [], {}, {}, False, None

    tokens = decoded.split("\0")
    if tokens and tokens[-1] == "":
        tokens.pop()

    entries: list[DiffFileEntry] = []
    files: list[Path] = []
    deleted: list[str] = []
    rename_map: dict[Path, str] = {}
    status_by_file: dict[Path, str] = {}
    config_changed = False

    i = 0
    while i < len(tokens):
        raw_status = tokens[i]
        i += 1
        if not raw_status:
            continue
        code = raw_status[0]
        if code in ("R", "C"):
            if i + 1 >= len(tokens):
                return [], [], [], {}, {}, False, (
                    f"Malformed NUL-delimited git diff output: status {raw_status!r} missing second path."
                )
            old_raw, new_raw = tokens[i], tokens[i + 1]
            i += 2
            old_rel = _normalize_repo_rel(old_raw)
            new_rel = _normalize_repo_rel(new_raw)
            if old_rel is None or new_rel is None:
                return [], [], [], {}, {}, False, (
                    f"Invalid path in git diff output for status {raw_status!r}: {old_raw!r} -> {new_raw!r}"
                )
            if old_rel == "lean-faith.toml" or new_rel == "lean-faith.toml":
                config_changed = True

            old_is_lean = old_rel.endswith(".lean")
            new_is_lean = new_rel.endswith(".lean")
            if new_is_lean and old_is_lean:
                logical_p = (repo_root / new_rel).resolve()
                entries.append(
                    DiffFileEntry(
                        status="R",
                        raw_status=raw_status,
                        base_rel=old_rel if code == "R" else None,
                        head_rel=new_rel,
                        logical_path=logical_p,
                    )
                )
                files.append(logical_p)
                if code == "R":
                    rename_map[logical_p] = old_rel
                    status_by_file[logical_p] = "R"
                else:
                    status_by_file[logical_p] = "A"
            elif new_is_lean and not old_is_lean:
                # Extension switch into `.lean`: no `.lean` base object exists.
                logical_p = (repo_root / new_rel).resolve()
                entries.append(
                    DiffFileEntry(
                        status="A",
                        raw_status=raw_status,
                        base_rel=None,
                        head_rel=new_rel,
                        logical_path=logical_p,
                    )
                )
                files.append(logical_p)
                status_by_file[logical_p] = "A"
            elif old_is_lean and not new_is_lean and code == "R":
                # Extension switch away from `.lean`: treated as deletion of the base `.lean` file.
                entries.append(
                    DiffFileEntry(
                        status="D",
                        raw_status=raw_status,
                        base_rel=old_rel,
                        head_rel=None,
                        logical_path=None,
                    )
                )
                deleted.append(old_rel)
        elif code in ("A", "M", "D", "T", "U"):
            if i >= len(tokens):
                return [], [], [], {}, {}, False, (
                    f"Malformed NUL-delimited git diff output: status {raw_status!r} missing path."
                )
            rel_raw = tokens[i]
            i += 1
            rel = _normalize_repo_rel(rel_raw)
            if rel is None:
                return [], [], [], {}, {}, False, (
                    f"Invalid path in git diff output for status {raw_status!r}: {rel_raw!r}"
                )
            if rel == "lean-faith.toml":
                config_changed = True
            if not rel.endswith(".lean"):
                continue
            if code == "D":
                entries.append(
                    DiffFileEntry(
                        status="D",
                        raw_status=raw_status,
                        base_rel=rel,
                        head_rel=None,
                        logical_path=None,
                    )
                )
                deleted.append(rel)
            elif code == "A":
                logical_p = (repo_root / rel).resolve()
                entries.append(
                    DiffFileEntry(
                        status="A",
                        raw_status=raw_status,
                        base_rel=None,
                        head_rel=rel,
                        logical_path=logical_p,
                    )
                )
                files.append(logical_p)
                status_by_file[logical_p] = "A"
            else:
                logical_p = (repo_root / rel).resolve()
                entries.append(
                    DiffFileEntry(
                        status="M",
                        raw_status=raw_status,
                        base_rel=rel,
                        head_rel=rel,
                        logical_path=logical_p,
                    )
                )
                files.append(logical_p)
                status_by_file[logical_p] = "M"
        else:
            if i >= len(tokens):
                return [], [], [], {}, {}, False, (
                    f"Malformed NUL-delimited git diff output: unexpected status {raw_status!r}."
                )
            i += 1

    return (
        entries,
        sorted(set(files)),
        sorted(set(deleted)),
        rename_map,
        status_by_file,
        config_changed,
        None,
    )


def resolve_diff(base_ref: str, repo_dir: Path) -> ResolvedDiff:
    """Resolve `base_ref`, `HEAD`, and `merge-base` and enumerate commit-to-commit changes."""
    if not isinstance(base_ref, str) or not base_ref.strip():
        return ResolvedDiff(
            ok=False,
            base_ref=str(base_ref),
            error="Invalid git diff base: base ref must be a non-empty string.",
            error_code="invalid_base",
            hint="Pass a valid commit, tag, or branch name via --base <ref>.",
        )

    proc_top = _run_git(repo_dir, "rev-parse", "--show-toplevel")
    if proc_top.returncode != 0:
        err = _decode_stderr(proc_top.stderr or proc_top.stdout, f"git exited with code {proc_top.returncode}")
        if proc_top.returncode == 127:
            return ResolvedDiff(
                ok=False,
                base_ref=base_ref,
                error=f"Git executable unavailable: {err}",
                error_code="git_unavailable",
                hint="Install Git and ensure `git` is on PATH.",
            )
        return ResolvedDiff(
            ok=False,
            base_ref=base_ref,
            error=f"Not a valid git repository ({repo_dir}): {err}",
            error_code="not_a_repo",
            hint="Run `lean-faith diff` inside a Git repository or pass `--repo <path>`.",
        )

    repo_root = Path(proc_top.stdout.decode("utf-8", errors="replace").strip()).resolve()

    head_sha, head_err = _git_rev_parse_commit(repo_root, "HEAD")
    if head_sha is None:
        return ResolvedDiff(
            ok=False,
            base_ref=base_ref,
            repo_root=repo_root,
            error=f"Invalid git HEAD in {repo_root}: {head_err}",
            error_code="invalid_head",
            hint="Ensure HEAD points to a valid commit (repository may have no commits yet).",
        )

    base_sha, base_err = _git_rev_parse_commit(repo_root, base_ref)
    if base_sha is None:
        return ResolvedDiff(
            ok=False,
            base_ref=base_ref,
            repo_root=repo_root,
            head=head_sha,
            error=f"Invalid git diff base {base_ref!r}: {base_err}",
            error_code="invalid_base",
            hint="Verify the ref exists or fetch it (e.g. `git fetch origin <branch>`).",
        )

    proc_mb = _run_git(repo_root, "merge-base", base_sha, head_sha)
    if proc_mb.returncode != 0:
        err = _decode_stderr(proc_mb.stderr or proc_mb.stdout, f"git merge-base exited with code {proc_mb.returncode}")
        hint = (
            "If this is a shallow clone or unrelated history, fetch fuller history "
            "(e.g. `git fetch --unshallow` or `git fetch --depth=<N>`)."
        )
        return ResolvedDiff(
            ok=False,
            base_ref=base_ref,
            repo_root=repo_root,
            base_commit=base_sha,
            head=head_sha,
            error=(
                f"No common ancestor (merge-base) found between base {base_ref!r} "
                f"({base_sha[:12]}) and HEAD ({head_sha[:12]}): {err}"
            ),
            error_code="no_merge_base",
            hint=hint,
        )

    merge_base = proc_mb.stdout.decode("utf-8", errors="replace").strip()
    if not merge_base or not _HEX_SHA_RE.match(merge_base):
        return ResolvedDiff(
            ok=False,
            base_ref=base_ref,
            repo_root=repo_root,
            base_commit=base_sha,
            head=head_sha,
            error=f"Invalid merge-base output between {base_ref!r} and HEAD: {merge_base!r}",
            error_code="no_merge_base",
            hint="Verify repository history and try `git fetch --unshallow`.",
        )

    proc_diff = _run_git(
        repo_root,
        "diff",
        "--name-status",
        "-z",
        "-M",
        "--diff-filter=AMDR",
        merge_base,
        head_sha,
        "--",
    )
    if proc_diff.returncode != 0:
        err = _decode_stderr(proc_diff.stderr or proc_diff.stdout, f"git diff exited with code {proc_diff.returncode}")
        return ResolvedDiff(
            ok=False,
            base_ref=base_ref,
            repo_root=repo_root,
            base_commit=base_sha,
            merge_base=merge_base,
            head=head_sha,
            error=f"Failed to diff merge-base {merge_base[:12]} against HEAD {head_sha[:12]}: {err}",
            error_code="git_diff_failed",
            hint="Verify git objects for both commits are present locally.",
        )

    entries, files, deleted, rename_map, status_by_file, config_changed, parse_err = (
        _parse_name_status_z(proc_diff.stdout, repo_root)
    )
    if parse_err is not None:
        return ResolvedDiff(
            ok=False,
            base_ref=base_ref,
            repo_root=repo_root,
            base_commit=base_sha,
            merge_base=merge_base,
            head=head_sha,
            error=parse_err,
            error_code="malformed_diff",
            hint="Inspect `git diff --name-status -z` output for malformed or non-UTF-8 paths.",
        )

    return ResolvedDiff(
        ok=True,
        base_ref=base_ref,
        repo_root=repo_root,
        base_commit=base_sha,
        merge_base=merge_base,
        head=head_sha,
        entries=entries,
        files=files,
        deleted=deleted,
        rename_map=rename_map,
        status_by_file=status_by_file,
        config_changed=config_changed,
    )


def inspect_git_diff_status(base_ref: str, repo_dir: Path) -> GitDiffStatus:
    """Resolve `base_ref`, `merge-base`, and `HEAD`, returning structured diff status."""
    resolved = resolve_diff(base_ref, repo_dir)
    return GitDiffStatus(
        ok=resolved.ok,
        base_ref=resolved.base_ref,
        files=resolved.files,
        deleted=resolved.deleted,
        rename_map=resolved.rename_map,
        merge_base=resolved.merge_base,
        head=resolved.head,
        error=resolved.error,
        base_commit=resolved.base_commit,
        status_by_file=resolved.status_by_file,
        entries=resolved.entries,
        config_changed=resolved.config_changed,
        error_code=resolved.error_code,
        hint=resolved.hint,
    )


def get_changed_lean_files_with_status(
    base_ref: str, repo_dir: Path
) -> tuple[list[Path], list[str], dict[Path, str]]:
    """Return `(modified_or_added_files, deleted_rel_paths, rename_base_rel_map)` relative to `base_ref`."""
    status = inspect_git_diff_status(base_ref, repo_dir)
    return status.files, status.deleted, status.rename_map


def get_changed_lean_files(base_ref: str, repo_dir: Path) -> list[Path]:
    """Return `.lean` files added or modified relative to `base_ref`."""
    files, _, _ = get_changed_lean_files_with_status(base_ref, repo_dir)
    return files


def _collect_commit_tree_blobs(commit: str, repo_root: Path) -> tuple[dict[str, str] | None, str | None]:
    """Return `{rel_posix: blob_sha}` for every blob in `commit` using `git ls-tree -r -z`."""
    proc = _run_git(repo_root, "ls-tree", "-r", "-z", commit)
    if proc.returncode != 0:
        err = _decode_stderr(proc.stderr or proc.stdout, f"git ls-tree exited with code {proc.returncode}")
        return None, f"Failed to inspect tree for commit {commit[:12]}: {err}"
    try:
        decoded = proc.stdout.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        return None, f"Non-UTF-8 path in git tree for commit {commit[:12]}: {exc}"

    blobs: dict[str, str] = {}
    for entry in decoded.split("\0"):
        if not entry or "\t" not in entry:
            continue
        meta, path = entry.split("\t", 1)
        parts = meta.split()
        if len(parts) >= 3 and parts[1] == "blob":
            norm = _normalize_repo_rel(path)
            if norm is not None:
                blobs[norm] = parts[2]
    return blobs, None


def _read_commit_blob_bytes(
    commit: str,
    rel_posix: str,
    repo_root: Path,
    tree_blobs: dict[str, str] | None = None,
) -> tuple[bytes | None, bool, str | None]:
    """Read raw bytes of `rel_posix` from `commit`.

    Returns `(data, existed, error)`. When `tree_blobs` confirms absence, returns
    `(None, False, None)` without invoking `git show`.
    """
    if tree_blobs is not None and rel_posix not in tree_blobs:
        return None, False, None

    proc = _run_git(repo_root, "show", f"{commit}:{rel_posix}")
    if proc.returncode != 0:
        err = _decode_stderr(proc.stderr or proc.stdout, f"git show exited with code {proc.returncode}")
        existed = bool(tree_blobs is not None and rel_posix in tree_blobs)
        return None, existed, f"Failed to read git object {commit[:12]}:{rel_posix}: {err}"
    return proc.stdout, True, None


def _read_git_blob_checked(
    commit: str,
    rel_posix: str,
    repo_root: Path,
    tree_blobs: dict[str, str] | None = None,
) -> tuple[str | None, bool, str | None]:
    """Read UTF-8 text of `rel_posix` from `commit`, distinguishing absence from failure."""
    raw, existed, err = _read_commit_blob_bytes(commit, rel_posix, repo_root, tree_blobs)
    if err is not None:
        return None, existed, err
    if raw is None:
        return None, False, None
    try:
        return raw.decode("utf-8", errors="strict"), True, None
    except UnicodeDecodeError as exc:
        return None, True, f"Invalid UTF-8 in git object {commit[:12]}:{rel_posix}: {exc}"


def _read_git_blob(base_ref: str, rel_posix: str, repo_dir: Path) -> str | None:
    """Read UTF-8 blob text from `base_ref:rel_posix`, returning `None` if absent or unreadable."""
    proc = _run_git(repo_dir, "show", f"{base_ref}:{rel_posix}")
    if proc.returncode != 0:
        return None
    return proc.stdout.decode("utf-8", errors="replace")


def _strip_lean_comments_and_strings(source: str) -> str:
    """Strip Lean line comments, nested block comments, and string literals for import scanning."""
    out: list[str] = []
    n = len(source)
    i = 0
    block_depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                if source[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            out.append(" ")
            while i < n and source[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            out.append(" ")
            block_depth = 1
            i += 2
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


_HEADER_NON_ID_UNICODE = frozenset("«»·→←↔∀∃λ∧∨¬≤≥≠∈∉⊆⊂∪∩⟨⟩⟦⟧⦃⦄“”‘’")


def _skip_lean_ws_and_comments(source: str, pos: int) -> tuple[int, str | None]:
    """Advance past Lean whitespace, line comments (`--`), and nested block comments (`/- -/`)."""
    n = len(source)
    i = pos
    while i < n:
        ch = source[i]
        if ch.isspace():
            i += 1
            continue
        nxt = source[i + 1] if i + 1 < n else ""
        if ch == "-" and nxt == "-":
            i += 2
            while i < n and source[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                c = source[i]
                c_next = source[i + 1] if i + 1 < n else ""
                if c == "/" and c_next == "-":
                    depth += 1
                    i += 2
                elif c == "-" and c_next == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth > 0:
                return n, "unclosed block comment in Lean module header"
            continue
        break
    return i, None


def _is_lean_id_start(ch: str) -> bool:
    if ch.isalpha() or ch == "_":
        return True
    return ord(ch) > 0x7F and ch not in _HEADER_NON_ID_UNICODE


def _is_lean_id_rest(ch: str) -> bool:
    if ch.isalnum() or ch in "_'!?":
        return True
    return ord(ch) > 0x7F and ch not in _HEADER_NON_ID_UNICODE


def _read_header_word(source: str, pos: int) -> tuple[str | None, int]:
    """Read a bare identifier/keyword token starting at `pos` (without dots)."""
    n = len(source)
    if pos >= n or not _is_lean_id_start(source[pos]):
        return None, pos
    j = pos + 1
    while j < n and _is_lean_id_rest(source[j]):
        j += 1
    return source[pos:j], j


def _read_header_module_name(source: str, pos: int) -> tuple[str | None, int, str | None]:
    """Read a dotted Lean module identifier in an `import` statement."""
    n = len(source)
    i, err = _skip_lean_ws_and_comments(source, pos)
    if err is not None:
        return None, i, err
    if i >= n:
        return None, i, "missing module name after `import` in Lean module header"
    if source[i] == "«":
        return None, i, "escaped module identifier (`«...»`) in Lean module header cannot be reliably resolved"

    parts: list[str] = []
    while True:
        seg, j = _read_header_word(source, i)
        if not seg:
            if i < n and source[i] == "«":
                return None, i, "escaped module identifier (`«...»`) in Lean module header cannot be reliably resolved"
            return None, i, f"invalid module name token starting at offset {i} in Lean module header"
        parts.append(seg)
        i = j
        if i < n and source[i] == ".":
            if i + 1 >= n or source[i + 1].isspace() or source[i + 1] == ".":
                return None, i, f"malformed dotted module name '{'.'.join(parts)}.' in Lean module header"
            i += 1
            continue
        break
    return ".".join(parts), i, None


def _parse_lean_header_imports(source_text: str) -> tuple[list[str], str | None]:
    """Parse ordered unique imports from a Lean 4 module header.

    Handles `module`, `prelude`, `public`/`private`/`meta`, `import all`, multiple imports
    on the same line (e.g. `import Init import DepLib.Defs`), and comments used as token
    separators (e.g. `import Init/-c-/import DepLib.Defs`). Ignores `import` text inside
    comments, strings, or the module body. Returns `(imports, error_reason)`.
    """
    n = len(source_text)
    i = 1 if source_text.startswith("\ufeff") else 0
    seen: set[str] = set()
    mods: list[str] = []

    i, err = _skip_lean_ws_and_comments(source_text, i)
    if err is not None:
        return mods, err

    tok, j = _read_header_word(source_text, i)
    if tok == "module":
        i = j
        i, err = _skip_lean_ws_and_comments(source_text, i)
        if err is not None:
            return mods, err
        tok, j = _read_header_word(source_text, i)

    if tok == "prelude":
        i = j
        i, err = _skip_lean_ws_and_comments(source_text, i)
        if err is not None:
            return mods, err

    while i < n:
        cur = i
        tok, j = _read_header_word(source_text, cur)
        if tok is None:
            break

        if tok in ("public", "private", "meta"):
            nxt_pos, err = _skip_lean_ws_and_comments(source_text, j)
            if err is not None:
                return mods, err
            nxt_tok, nxt_j = _read_header_word(source_text, nxt_pos)
            if tok in ("public", "private") and nxt_tok == "meta":
                m_pos, err = _skip_lean_ws_and_comments(source_text, nxt_j)
                if err is not None:
                    return mods, err
                m_tok, m_j = _read_header_word(source_text, m_pos)
                if m_tok == "import":
                    cur = m_j
                else:
                    # Body declaration (e.g. `public meta def ...`) ends the header.
                    break
            elif nxt_tok == "import":
                cur = nxt_j
            else:
                # Body declaration/section (e.g. `public section`, `meta def ...`) ends the header.
                break
        elif tok == "import":
            cur = j
        else:
            break

        after_imp, err = _skip_lean_ws_and_comments(source_text, cur)
        if err is not None:
            return mods, err
        maybe_all, after_all = _read_header_word(source_text, after_imp)
        if maybe_all == "all":
            # Lean 4 `import all <mod>` requires a module name immediately after `all`.
            after_imp = after_all
            after_imp, err = _skip_lean_ws_and_comments(source_text, after_imp)
            if err is not None:
                return mods, err

        mod_name, end_pos, mod_err = _read_header_module_name(source_text, after_imp)
        if mod_err is not None or not mod_name:
            return mods, mod_err or "failed to parse import module name in Lean module header"
        if mod_name not in seen:
            seen.add(mod_name)
            mods.append(mod_name)

        i, err = _skip_lean_ws_and_comments(source_text, end_pos)
        if err is not None:
            return mods, err

    return mods, None


def _extract_lean_imports(source_text: str) -> list[str]:
    """Extract ordered unique imported module names from a Lean 4 file header."""
    mods, _ = _parse_lean_header_imports(source_text)
    return mods


def _find_lake_rel_prefix(rel_posix: str, tree_blobs: dict[str, str]) -> str | None:
    """Return the nearest ancestor prefix ('' for root) containing a lakefile in `tree_blobs`."""
    parts = rel_posix.split("/")[:-1]
    for depth in range(len(parts), -1, -1):
        prefix = "/".join(parts[:depth])
        cand_toml = f"{prefix}/lakefile.toml" if prefix else "lakefile.toml"
        cand_lean = f"{prefix}/lakefile.lean" if prefix else "lakefile.lean"
        if cand_toml in tree_blobs or cand_lean in tree_blobs:
            return prefix
    return None


def _resolve_local_module_path(
    mod_name: str,
    tree_blobs: dict[str, str],
    lake_rel_prefix: str | None,
    extra_src_dirs: tuple[str, ...] = (),
) -> str | None:
    """Map an imported Lean module name to a repository-relative `.lean` path if present in `tree_blobs`."""
    mod_rel = mod_name.replace(".", "/") + ".lean"
    candidates: list[str] = []
    prefixes: list[str] = []
    if lake_rel_prefix is not None:
        base_prefix = lake_rel_prefix.strip("/")
        prefixes.append(base_prefix)
        for sd in extra_src_dirs:
            sd_norm = sd.strip("/")
            if sd_norm and sd_norm != ".":
                prefixes.append(f"{base_prefix}/{sd_norm}" if base_prefix else sd_norm)
    for pref in prefixes:
        candidates.append(f"{pref}/{mod_rel}" if pref else mod_rel)
    if mod_rel not in candidates:
        candidates.append(mod_rel)
    for cand in candidates:
        if cand in tree_blobs:
            return cand
    return None


def _norm_fs_path_str(p: str | Path) -> str:
    s = os.path.normpath(str(p)).replace("\\", "/")
    if sys.platform == "win32":
        s = s.lower()
    return s


def _sha256_file(path: Path) -> str | None:
    try:
        return _sha256_bytes(path.read_bytes())
    except OSError:
        return None


def _decode_bytes_short(data: bytes | None, fallback: str) -> str:
    if not data:
        return fallback
    text = data.decode("utf-8", errors="replace").strip()
    if not text:
        return fallback
    return text.splitlines()[-1][:240]


def _extract_lean_commit(version_str: str) -> str | None:
    m = _LEAN_VERSION_COMMIT_RE.search(version_str)
    return m.group(1).lower() if m else None


def _extract_lean_semver(version_str: str) -> str | None:
    m = re.search(r"\b(\d+\.\d+\.\d+(?:-[A-Za-z0-9.]+)?)\b", version_str)
    return m.group(1) if m else None


def _find_module_artifact_and_trace(
    mod_name: str,
    lake_root: Path | None,
) -> tuple[Path | None, Path | None]:
    """Locate compiled `.olean` and Lake `.trace` (or legacy `.olean.trace`) for `mod_name`."""
    if lake_root is None:
        return None, None
    mod_parts = mod_name.split(".")
    for sub in ("lib/lean", "lib"):
        stem = lake_root / ".lake" / "build" / sub / Path(*mod_parts)
        olean = stem.with_suffix(".olean")
        if olean.is_file():
            for tr in (stem.with_suffix(".trace"), stem.with_suffix(".olean.trace")):
                if tr.is_file():
                    return olean, tr
            return olean, None
    return None, None


def _compute_lake_hashes_batch(
    items: list[tuple[str, bytes | Path]],
    cwd: Path | None,
    env_cache: dict[str, Any],
) -> tuple[list[tuple[str | None, str | None]], str | None]:
    """Compute Lake text/bin file hashes in a single batched `lean --run` call.

    Caches by `(mode, content_sha256)` so tampered files with reset mtimes never hit stale entries.
    """
    hash_cache: dict[tuple[str, str], str] = env_cache.setdefault("lake_hashes", {})
    results: list[tuple[str | None, str | None]] = [(None, None)] * len(items)
    pending: list[tuple[int, str, str, bytes | Path]] = []
    seen_pending: dict[tuple[str, str], list[int]] = {}

    for idx, (mode, payload) in enumerate(items):
        if mode not in ("text", "bin"):
            results[idx] = (None, f"unsupported hash mode: {mode}")
            continue
        if isinstance(payload, Path):
            try:
                raw = payload.read_bytes()
            except OSError as exc:
                results[idx] = (None, f"failed to read '{payload}': {exc}")
                continue
        else:
            raw = payload
        content_sha = _sha256_bytes(raw)
        key = (mode, content_sha)
        if key in hash_cache:
            results[idx] = (hash_cache[key], None)
            continue
        if key in seen_pending:
            seen_pending[key].append(idx)
            continue
        seen_pending[key] = [idx]
        pending.append((idx, mode, content_sha, raw if isinstance(payload, bytes) else payload))

    if not pending:
        return results, None

    lean_bin = shutil.which("lean")
    if lean_bin is None:
        return results, "Lean executable unavailable to compute Lake artifact hashes"

    with tempfile.TemporaryDirectory(prefix="lean_faith_lhash_") as td:
        td_path = Path(td)
        script_path = td_path / "hash.lean"
        script_path.write_text(_LAKE_HASH_SCRIPT, encoding="utf-8", newline="\n")
        manifest_lines: list[str] = []
        idx_to_meta: dict[int, tuple[str, str]] = {}
        for p_idx, (_, mode, content_sha, raw_or_path) in enumerate(pending):
            if isinstance(raw_or_path, bytes):
                fp = td_path / f"item_{p_idx}.bin"
                fp.write_bytes(raw_or_path)
            else:
                fp = raw_or_path.resolve()
                fp_s = str(fp)
                if "\t" in fp_s or "\n" in fp_s or "\r" in fp_s:
                    for out_idx in seen_pending[(mode, content_sha)]:
                        results[out_idx] = (None, "path contains control characters unsupported by hash manifest")
                    continue
            manifest_lines.append(f"{p_idx}\t{mode}\t{fp}")
            idx_to_meta[p_idx] = (mode, content_sha)

        if not manifest_lines:
            return results, None

        manifest_path = td_path / "manifest.tsv"
        manifest_path.write_text("\n".join(manifest_lines) + "\n", encoding="utf-8", newline="\n")
        run_cwd = cwd if cwd is not None and cwd.exists() else td_path
        try:
            proc = subprocess.run(
                [lean_bin, "--run", str(script_path), str(manifest_path)],
                cwd=str(run_cwd),
                env=_base_env(run_cwd),
                capture_output=True,
                timeout=60,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            return results, f"Lake hash verification command failed: {exc}"

        if proc.returncode != 0:
            err = _decode_bytes_short(proc.stderr or proc.stdout, f"lean --run exited {proc.returncode}")
            return results, f"Lake hash verification command failed: {err}"

        stdout_text = proc.stdout.decode("utf-8", errors="replace")
        for raw_line in stdout_text.splitlines():
            parts = raw_line.split("\t", 2)
            if len(parts) != 3:
                continue
            try:
                p_idx = int(parts[0])
            except ValueError:
                continue
            if p_idx not in idx_to_meta:
                continue
            mode, content_sha = idx_to_meta[p_idx]
            status, val = parts[1], parts[2].strip()
            if status == "OK" and val:
                hash_cache[(mode, content_sha)] = val
                for out_idx in seen_pending[(mode, content_sha)]:
                    results[out_idx] = (val, None)
            else:
                for out_idx in seen_pending[(mode, content_sha)]:
                    results[out_idx] = (None, val or "hash computation error")

    for out_indices in seen_pending.values():
        for out_idx in out_indices:
            if results[out_idx] == (None, None):
                results[out_idx] = (None, "Lake hash helper returned no result")
    return results, None


def _flatten_trace_entries(inputs: Any) -> list[tuple[str, Any]]:
    """Flatten nested Lake `.trace` `inputs` entries into `(label, value)` pairs."""
    out: list[tuple[str, Any]] = []
    if not isinstance(inputs, list):
        return out
    for item in inputs:
        if isinstance(item, list) and len(item) == 2 and isinstance(item[0], str):
            label, val = item[0], item[1]
            out.append((label, val))
            if isinstance(val, list):
                out.extend(_flatten_trace_entries(val))
    return out


def _get_active_lean_info(cwd: Path | None, env_cache: dict[str, Any]) -> tuple[str, str]:
    cwd_str = str(cwd.resolve()) if cwd is not None and cwd.exists() else ""
    cache: dict[str, tuple[str, str]] = env_cache.setdefault("lean_info", {})
    if cwd_str not in cache:
        cache[cwd_str] = _get_lean_version_and_prefix(cwd_str)
    return cache[cwd_str]


def _verify_core_import(
    mod_name: str,
    lean_prefix: str,
    lean_version: str,
    env_cache: dict[str, Any],
) -> tuple[bool, str | None, str | None]:
    """Verify a core Lean library import (`Init`, `Std`, `Lean`, `Lake`) exists under active prefix."""
    if not lean_prefix:
        return False, None, f"Core library import '{mod_name}' cannot be verified (active Lean prefix unavailable)"
    olean = Path(lean_prefix) / "lib" / "lean" / Path(*mod_name.split(".")).with_suffix(".olean")
    if not olean.is_file():
        return False, None, f"Core library import '{mod_name}' has no compiled .olean at '{olean}'"
    sha_cache: dict[str, str | None] = env_cache.setdefault("core_sha", {})
    key = str(olean)
    if key not in sha_cache:
        sha_cache[key] = _sha256_file(olean)
    sha = sha_cache[key]
    if not sha:
        return False, None, f"Core library import '{mod_name}' .olean at '{olean}' is unreadable"
    return True, f"{lean_version}:{sha}", None


def _verify_module_artifact(
    *,
    mod_name: str,
    lake_root: Path | None,
    expected_src_bytes: bytes,
    expected_src_path: Path | None,
    expected_src_suffix: str | None,
    active_lean_version: str,
    side_label: str,
    env_cache: dict[str, Any],
) -> tuple[bool, str | None, list[str]]:
    """Verify a compiled Lake `.olean` artifact matches committed source, trace, outputs, and Lean version.

    Returns `(ok, identity_digest, reasons)`. Always includes the on-disk `.olean` SHA-256 in
    `identity_digest` when readable so callers bind the actually loaded artifact bytes into digests.
    """
    reasons: list[str] = []
    olean_path, trace_path = _find_module_artifact_and_trace(mod_name, lake_root)
    if olean_path is None:
        return (
            False,
            None,
            [f"{side_label} module '{mod_name}' has no compiled .olean in Lake build directory"],
        )

    olean_sha = _sha256_file(olean_path)
    identity = f"olean_sha256:{olean_sha}" if olean_sha else "olean_sha256:unreadable"
    if not olean_sha:
        return (
            False,
            identity,
            [f"{side_label} module '{mod_name}' .olean at '{olean_path}' is unreadable"],
        )

    if trace_path is None:
        return (
            False,
            identity,
            [f"{side_label} module '{mod_name}' is missing Lake build trace (.trace) for '{olean_path.name}'"],
        )

    try:
        trace_data = json.loads(trace_path.read_text(encoding="utf-8", errors="strict"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        return (
            False,
            identity,
            [f"{side_label} module '{mod_name}' trace '{trace_path.name}' is unreadable or invalid JSON: {exc}"],
        )

    if not isinstance(trace_data, dict):
        return (
            False,
            identity,
            [f"{side_label} module '{mod_name}' trace '{trace_path.name}' is not a JSON object"],
        )

    if trace_data.get("synthetic") is True:
        reasons.append(f"{side_label} module '{mod_name}' trace is synthetic and cannot prove source provenance")

    outputs = trace_data.get("outputs")
    out_o_raw = outputs.get("o") if isinstance(outputs, dict) else None
    if isinstance(out_o_raw, str):
        out_o_list = [out_o_raw]
    elif isinstance(out_o_raw, list) and all(isinstance(x, str) for x in out_o_raw):
        out_o_list = list(out_o_raw)
    else:
        out_o_list = []
    if not out_o_list:
        reasons.append(f"{side_label} module '{mod_name}' trace has no valid outputs.o entries")

    inputs_raw = trace_data.get("inputs")
    if not isinstance(inputs_raw, list):
        reasons.append(f"{side_label} module '{mod_name}' trace has no valid inputs list")
        return False, identity, reasons

    flat_entries = _flatten_trace_entries(inputs_raw)

    # Verify Lean version/commit recorded in trace matches active Lean toolchain.
    active_commit = _extract_lean_commit(active_lean_version)
    active_semver = _extract_lean_semver(active_lean_version)
    lean_entry_found = False
    for label, _val in flat_entries:
        m = _LEAN_TRACE_VERSION_RE.match(label)
        if m:
            lean_entry_found = True
            tr_ver, tr_commit = m.group(1), (m.group(2).lower() if m.group(2) else None)
            if active_commit and tr_commit:
                if not (active_commit.startswith(tr_commit) or tr_commit.startswith(active_commit)):
                    reasons.append(
                        f"{side_label} module '{mod_name}' was built with Lean commit '{tr_commit}', "
                        f"not active '{active_commit[:12]}'"
                    )
            elif active_semver and tr_ver != active_semver:
                reasons.append(
                    f"{side_label} module '{mod_name}' was built with Lean '{tr_ver}', not active '{active_semver}'"
                )
            break
    if not lean_entry_found:
        reasons.append(f"{side_label} module '{mod_name}' trace omits Lean toolchain version entry")

    # Verify Module.name when recorded by Lake.
    for label, _val in flat_entries:
        if label.startswith("Module.name:"):
            recorded_mod = label.split(":", 1)[1].strip()
            if recorded_mod != mod_name:
                reasons.append(
                    f"{side_label} module '{mod_name}' trace records mismatched Module.name '{recorded_mod}'"
                )
            break

    # Verify non-core imports in committed source are reflected in trace imports.
    try:
        src_text = expected_src_bytes.decode("utf-8", errors="strict")
        parsed_imports, imp_err = _parse_lean_header_imports(src_text)
        if imp_err is not None:
            reasons.append(f"{side_label} module '{mod_name}' header import parse incomplete: {imp_err}")
        non_core_imports = [
            imp for imp in parsed_imports if imp.split(".", 1)[0] not in _CORE_LEAN_ROOTS
        ]
    except UnicodeDecodeError:
        reasons.append(f"{side_label} module '{mod_name}' source is not valid UTF-8")
        non_core_imports = []
    if non_core_imports:
        imports_vals = [val for label, val in flat_entries if label == "imports"]
        if not imports_vals or all(v == _LAKE_NIL_HASH or v == [] for v in imports_vals):
            reasons.append(
                f"{side_label} module '{mod_name}' imports {non_core_imports[0]} but trace records empty imports"
            )

    # Locate source entry matching expected path (exact for local deps, suffix for external packages).
    trace_src_hash: str | None = None
    norm_expected = _norm_fs_path_str(expected_src_path) if expected_src_path is not None else None
    norm_suffix = expected_src_suffix.replace("\\", "/").lstrip("/") if expected_src_suffix else None
    if sys.platform == "win32" and norm_suffix is not None:
        norm_suffix = norm_suffix.lower()

    for label, val in flat_entries:
        if not isinstance(val, str) or not label.lower().endswith(".lean"):
            continue
        norm_label = _norm_fs_path_str(label)
        if norm_expected is not None and norm_label == norm_expected:
            trace_src_hash = val
            break
        if norm_expected is None and norm_suffix is not None and norm_label.endswith("/" + norm_suffix):
            trace_src_hash = val
            break

    if trace_src_hash is None:
        reasons.append(
            f"{side_label} module '{mod_name}' trace does not record matching source file entry"
        )

    # Collect output files to hash against trace outputs.o + .hash sidecars.
    out_specs: list[tuple[str, str, Path]] = []
    stem_base = olean_path.with_suffix("")
    for out_entry in out_o_list:
        m = _OUT_HASH_RE.match(out_entry.strip())
        if not m:
            reasons.append(f"{side_label} module '{mod_name}' trace has malformed output entry '{out_entry}'")
            continue
        expected_hex, ext = m.group(1), m.group(2)
        artifact_file = stem_base.with_suffix("." + ext)
        if not artifact_file.is_file():
            reasons.append(
                f"{side_label} module '{mod_name}' is missing artifact '{artifact_file.name}' listed in trace"
            )
            continue
        sidecar = Path(str(artifact_file) + ".hash")
        if sidecar.is_file():
            try:
                sc_hash = sidecar.read_text(encoding="utf-8", errors="strict").strip()
            except (OSError, UnicodeDecodeError):
                sc_hash = ""
            if sc_hash != expected_hex:
                reasons.append(
                    f"{side_label} module '{mod_name}' sidecar '{sidecar.name}' does not match trace hash"
                )
        out_specs.append((expected_hex, ext, artifact_file))

    # Batch compute Lake hashes for committed source bytes + all output artifacts in one lean --run call.
    hash_items: list[tuple[str, bytes | Path]] = [("text", expected_src_bytes)]
    for _, _, af in out_specs:
        hash_items.append(("bin", af))

    hash_results, batch_err = _compute_lake_hashes_batch(hash_items, lake_root, env_cache)
    if batch_err is not None:
        reasons.append(f"{side_label} module '{mod_name}': {batch_err}")
    else:
        computed_src_hash, src_err = hash_results[0]
        if src_err is not None or not computed_src_hash:
            reasons.append(
                f"{side_label} module '{mod_name}' committed source hash failed: {src_err or 'empty hash'}"
            )
        elif trace_src_hash is not None and computed_src_hash != trace_src_hash:
            reasons.append(
                f"{side_label} module '{mod_name}' compiled .olean trace source hash ({trace_src_hash}) "
                f"does not match committed source ({computed_src_hash}); stale artifact detected"
            )

        out_digests: dict[str, str] = {}
        for pos, (expected_hex, ext, af) in enumerate(out_specs, start=1):
            computed_bin_hash, bin_err = hash_results[pos]
            if bin_err is not None or not computed_bin_hash:
                reasons.append(
                    f"{side_label} module '{mod_name}' artifact '{af.name}' hash failed: {bin_err or 'empty hash'}"
                )
            elif computed_bin_hash != expected_hex:
                reasons.append(
                    f"{side_label} module '{mod_name}' artifact '{af.name}' content hash ({computed_bin_hash}) "
                    f"does not match trace ({expected_hex}); tampered or stale artifact"
                )
            else:
                out_digests[ext] = computed_bin_hash

        if out_digests:
            dep_hash = trace_data.get("depHash")
            identity = canonical_digest(
                {
                    "olean_sha256": olean_sha,
                    "trace_src_hash": trace_src_hash,
                    "dep_hash": dep_hash if isinstance(dep_hash, str) else None,
                    "outputs": out_digests,
                    "lean_version": active_lean_version,
                },
                namespace="diff_lake_artifact",
            )

    return not reasons, identity, reasons


def _verify_lake_nobuild(
    mod_name: str,
    lake_root: Path | None,
    side_label: str,
    env_cache: dict[str, Any],
) -> tuple[bool, str | None]:
    """Run read-only `lake build --no-build +<mod>:olean` when `lake-manifest.json` exists on disk."""
    if lake_root is None or not (lake_root / ".lake").is_dir():
        return False, f"{side_label} module '{mod_name}' has no `.lake` build environment"
    # Guard: Lake silently creates `lake-manifest.json` if absent even with `--no-build`.
    if not (lake_root / "lake-manifest.json").is_file():
        return False, f"{side_label} module '{mod_name}' cannot run Lake freshness check (missing lake-manifest.json)"
    if not ((lake_root / "lakefile.toml").is_file() or (lake_root / "lakefile.lean").is_file()):
        return False, f"{side_label} module '{mod_name}' cannot run Lake freshness check (missing lakefile)"

    cache: dict[tuple[str, str], tuple[bool, str | None]] = env_cache.setdefault("nobuild", {})
    key = (str(lake_root.resolve()), mod_name)
    if key in cache:
        ok, err_msg = cache[key]
        return ok, (f"{side_label} {err_msg}" if err_msg else None)

    lake_bin = shutil.which("lake")
    if lake_bin is None:
        msg = f"module '{mod_name}' cannot verify Lake freshness (lake executable unavailable)"
        cache[key] = (False, msg)
        return False, f"{side_label} {msg}"

    try:
        proc = subprocess.run(
            [lake_bin, "build", "--no-build", f"+{mod_name}:olean"],
            cwd=str(lake_root),
            env=_base_env(lake_root),
            capture_output=True,
            timeout=60,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        msg = f"Lake freshness check failed for '{mod_name}': {exc}"
        cache[key] = (False, msg)
        return False, f"{side_label} {msg}"

    if proc.returncode != 0:
        detail = _decode_bytes_short(proc.stderr or proc.stdout, f"exit code {proc.returncode}")
        msg = f"module '{mod_name}' is stale or invalid according to `lake build --no-build` ({detail})"
        cache[key] = (False, msg)
        return False, f"{side_label} {msg}"

    cache[key] = (True, None)
    return True, None


def _load_commit_lakefile_src_dirs(
    commit: str,
    lake_rel_prefix: str | None,
    tree_blobs: dict[str, str],
    repo_root: Path,
    blob_cache: dict[tuple[str, str], tuple[bytes | None, bool, str | None]],
) -> tuple[tuple[str, ...], list[str]]:
    """Parse `srcDir` entries from committed `lakefile.toml` when present."""
    meta_rel = f"{lake_rel_prefix}/lakefile.toml" if lake_rel_prefix else "lakefile.toml"
    if meta_rel not in tree_blobs:
        return (), []
    cache_key = (commit, meta_rel)
    if cache_key not in blob_cache:
        blob_cache[cache_key] = _read_commit_blob_bytes(commit, meta_rel, repo_root, tree_blobs)
    raw, ok, err = blob_cache[cache_key]
    if err is not None or not ok or raw is None:
        return (), [f"Failed to read committed '{meta_rel}': {err or 'missing'}"]
    try:
        parsed = tomllib.loads(raw.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        return (), [f"Failed to parse committed '{meta_rel}': {exc}"]
    dirs: list[str] = []
    if isinstance(parsed.get("srcDir"), str) and parsed["srcDir"].strip():
        dirs.append(parsed["srcDir"].strip())
    for lib in parsed.get("lean_lib") or []:
        if isinstance(lib, dict) and isinstance(lib.get("srcDir"), str) and lib["srcDir"].strip():
            d = lib["srcDir"].strip()
            if d not in dirs:
                dirs.append(d)
    return tuple(dirs), []


def _load_commit_manifest(
    commit: str,
    lake_rel_prefix: str | None,
    tree_blobs: dict[str, str],
    repo_root: Path,
    blob_cache: dict[tuple[str, str], tuple[bytes | None, bool, str | None]],
) -> tuple[dict[str, Any] | None, str | None]:
    """Read and parse committed `lake-manifest.json`."""
    meta_rel = f"{lake_rel_prefix}/lake-manifest.json" if lake_rel_prefix else "lake-manifest.json"
    if meta_rel not in tree_blobs:
        return None, f"Committed '{meta_rel}' is missing"
    cache_key = (commit, meta_rel)
    if cache_key not in blob_cache:
        blob_cache[cache_key] = _read_commit_blob_bytes(commit, meta_rel, repo_root, tree_blobs)
    raw, ok, err = blob_cache[cache_key]
    if err is not None or not ok or raw is None:
        return None, f"Failed to read committed '{meta_rel}': {err or 'missing'}"
    try:
        data = json.loads(raw.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return None, f"Failed to parse committed '{meta_rel}': {exc}"
    if not isinstance(data, dict) or not isinstance(data.get("packages"), list):
        return None, f"Committed '{meta_rel}' has invalid manifest schema (missing packages list)"
    return data, None


def _verify_external_import(
    *,
    mod_name: str,
    lake_root: Path | None,
    manifest: dict[str, Any] | None,
    manifest_err: str | None,
    active_lean_version: str,
    side_label: str,
    env_cache: dict[str, Any],
) -> tuple[bool, str | None, list[str]]:
    """Verify an external Lake package import against committed manifest, git rev, and artifact trace."""
    if lake_root is None or not (lake_root / ".lake").is_dir():
        return (
            False,
            None,
            [f"{side_label} external import '{mod_name}' has no available `.lake` build environment"],
        )
    if manifest_err is not None or manifest is None:
        return (
            False,
            None,
            [f"{side_label} external import '{mod_name}' cannot be verified: {manifest_err or 'missing lake-manifest.json'}"],
        )

    packages_dir_name = str(manifest.get("packagesDir") or ".lake/packages")
    mod_rel = mod_name.replace(".", "/") + ".lean"
    top_lower = mod_name.split(".", 1)[0].lower()

    matched_pkg: dict[str, Any] | None = None
    matched_src: Path | None = None
    pkg_dir: Path | None = None
    for pkg in manifest["packages"]:
        if not isinstance(pkg, dict):
            continue
        pkg_name = str(pkg.get("name") or "")
        if not pkg_name:
            continue
        if pkg.get("type") == "path" and isinstance(pkg.get("dir"), str):
            cand_dir = (lake_root / pkg["dir"]).resolve()
        else:
            cand_dir = (lake_root / packages_dir_name / pkg_name).resolve()
        if not cand_dir.is_dir():
            continue
        cand_src = cand_dir / mod_rel
        if cand_src.is_file():
            matched_pkg = pkg
            matched_src = cand_src
            pkg_dir = cand_dir
            break
        if pkg_name.lower() == top_lower and matched_pkg is None:
            matched_pkg = pkg
            pkg_dir = cand_dir

    if matched_pkg is None or pkg_dir is None:
        return (
            False,
            None,
            [f"{side_label} external import '{mod_name}' is not provided by any verifiable package in lake-manifest.json"],
        )

    if matched_src is None or not matched_src.is_file():
        return (
            False,
            None,
            [f"{side_label} external import '{mod_name}' source file not found in package '{matched_pkg.get('name')}'"],
        )

    reasons: list[str] = []
    pkg_rev = matched_pkg.get("rev")
    if isinstance(pkg_rev, str) and pkg_rev:
        proc = _run_git(pkg_dir, "rev-parse", "HEAD")
        if proc.returncode != 0:
            reasons.append(
                f"{side_label} external import '{mod_name}' package '{matched_pkg.get('name')}' git HEAD cannot be verified"
            )
        else:
            actual_rev = proc.stdout.decode("utf-8", errors="replace").strip().lower()
            if actual_rev != pkg_rev.lower():
                reasons.append(
                    f"{side_label} external import '{mod_name}' package '{matched_pkg.get('name')}' HEAD "
                    f"({actual_rev[:12]}) does not match manifest rev ({pkg_rev[:12]})"
                )
    elif matched_pkg.get("type") == "git":
        reasons.append(
            f"{side_label} external import '{mod_name}' git package '{matched_pkg.get('name')}' has no pinned rev in manifest"
        )

    try:
        src_bytes = matched_src.read_bytes()
    except OSError as exc:
        reasons.append(
            f"{side_label} external import '{mod_name}' source '{matched_src}' is unreadable: {exc}"
        )
        return False, None, reasons

    pkg_lake_root = pkg_dir if (pkg_dir / ".lake" / "build").is_dir() else lake_root
    art_ok, art_id, art_reasons = _verify_module_artifact(
        mod_name=mod_name,
        lake_root=pkg_lake_root,
        expected_src_bytes=src_bytes,
        expected_src_path=matched_src.resolve(),
        expected_src_suffix=mod_rel,
        active_lean_version=active_lean_version,
        side_label=side_label,
        env_cache=env_cache,
    )
    if not art_ok:
        reasons.extend(art_reasons)

    digest = canonical_digest(
        {
            "pkg": matched_pkg.get("name"),
            "rev": pkg_rev,
            "artifact": art_id,
        },
        namespace="diff_ext_dep",
    )
    return not reasons, digest, reasons


def _wt_matches_commit_blob(wt_path: Path, commit_bytes: bytes) -> bool:
    """Compare a working-tree file to committed bytes, normalizing CRLF to LF for Windows checkouts."""
    if not wt_path.is_file():
        return False
    try:
        wt_bytes = wt_path.read_bytes()
    except OSError:
        return False
    if wt_bytes == commit_bytes:
        return True
    return wt_bytes.replace(b"\r\n", b"\n") == commit_bytes.replace(b"\r\n", b"\n")


def _link_lake_dir(src_lake_dir: Path, dst_lake_link: Path) -> bool:
    """Link `src_lake_dir` into a snapshot temp dir without admin privileges."""
    if not src_lake_dir.is_dir():
        return False
    if dst_lake_link.exists() or dst_lake_link.is_symlink():
        return True
    try:
        if sys.platform == "win32":
            import _winapi

            _winapi.CreateJunction(str(src_lake_dir.resolve()), str(dst_lake_link))
        else:
            os.symlink(src_lake_dir.resolve(), dst_lake_link)
    except OSError:
        return False
    return dst_lake_link.exists()


def _cleanup_snapshot_dir(snap_dir: Path | None) -> None:
    """Remove a materialized snapshot directory, unlinking any `.lake` junction/symlink first."""
    if snap_dir is None:
        return
    # Unlink any `.lake` reparse points BEFORE calling rmtree so real `.lake` is never touched.
    for candidate in snap_dir.rglob(".lake"):
        with contextlib.suppress(OSError):
            if sys.platform == "win32" and candidate.is_dir():
                os.rmdir(candidate)
            elif candidate.is_symlink() or candidate.is_file():
                candidate.unlink()
    if snap_dir.exists():
        shutil.rmtree(snap_dir, ignore_errors=True)


def _materialize_lake_metadata(
    *,
    commit: str,
    repo_root: Path,
    lake_rel_prefix: str | None,
    tree_blobs: dict[str, str],
    snap_dir: Path,
    src_lake_root: Path | None,
) -> Path | None:
    """Write committed Lake metadata files into `snap_dir` and link `.lake` if available."""
    if lake_rel_prefix is None:
        return None
    dst_root = snap_dir / lake_rel_prefix if lake_rel_prefix else snap_dir
    dst_root.mkdir(parents=True, exist_ok=True)
    for fname in _LAKE_META_FILES:
        rel = f"{lake_rel_prefix}/{fname}" if lake_rel_prefix else fname
        raw, existed, err = _read_commit_blob_bytes(commit, rel, repo_root, tree_blobs)
        if existed and raw is not None and err is None:
            target = snap_dir / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
    if src_lake_root is not None and (src_lake_root / ".lake").is_dir() and _link_lake_dir(src_lake_root / ".lake", dst_root / ".lake"):
        return dst_root.resolve()
    return src_lake_root


def _build_side_snapshot(
    *,
    commit: str,
    rel_path: str,
    raw_bytes: bytes | None,
    source_text: str | None,
    blob_sha: str | None,
    config_digest: str | None,
    tree_blobs: dict[str, str] | None,
    repo_root: Path,
    side_label: str,
    blob_cache: dict[tuple[str, str], tuple[bytes | None, bool, str | None]],
    initial_error: str | None = None,
    env_cache: dict[str, Any] | None = None,
) -> SideSnapshot:
    """Build a commit-bound :class:`SideSnapshot` with dependency digests and completeness checks."""
    incomplete_reasons: list[str] = []
    if initial_error:
        incomplete_reasons.append(initial_error)

    local_env_cache: dict[str, Any] = env_cache if env_cache is not None else {}
    source_digest = _sha256_bytes(raw_bytes) if raw_bytes is not None else None
    lake_rel_prefix = (
        _find_lake_rel_prefix(rel_path, tree_blobs) if tree_blobs is not None else None
    )
    repo_lake_root = (
        (repo_root / lake_rel_prefix).resolve()
        if lake_rel_prefix is not None
        else find_lake_root(repo_root / rel_path)
    )

    lean_version, lean_prefix = _get_active_lean_info(repo_lake_root or repo_root, local_env_cache)
    meta_digests: dict[str, str | None] = {}
    if tree_blobs is not None:
        for fname in _LAKE_META_FILES:
            meta_rel = f"{lake_rel_prefix}/{fname}" if lake_rel_prefix else fname
            meta_digests[fname] = tree_blobs.get(meta_rel)
    toolchain_digest = canonical_digest(
        {
            "lake_prefix": lake_rel_prefix,
            "meta": meta_digests,
            "lean_version": lean_version,
        },
        namespace="diff_toolchain",
    )

    dep_shas: dict[str, str] = {}
    needs_lake_env = False
    has_ext_import = False
    extra_src_dirs: tuple[str, ...] = ()
    src_dir_errs: list[str] = []
    manifest_loaded = False
    manifest_data: dict[str, Any] | None = None
    manifest_err: str | None = None

    if source_text is not None and tree_blobs is not None:
        if lake_rel_prefix is not None:
            extra_src_dirs, src_dir_errs = _load_commit_lakefile_src_dirs(
                commit, lake_rel_prefix, tree_blobs, repo_root, blob_cache
            )
        visited_mods: set[str] = set()
        direct_imports, direct_imp_err = _parse_lean_header_imports(source_text)
        if direct_imp_err is not None:
            incomplete_reasons.append(
                f"{side_label} file '{rel_path}' header imports could not be reliably parsed: {direct_imp_err}"
            )
        queue: list[tuple[str, str]] = [(m, rel_path) for m in direct_imports]
        while queue:
            mod_name, _importer = queue.pop(0)
            if mod_name in visited_mods:
                continue
            visited_mods.add(mod_name)
            top = mod_name.split(".", 1)[0]
            if top in _CORE_LEAN_ROOTS:
                core_ok, core_id, core_err = _verify_core_import(
                    mod_name, lean_prefix, lean_version, local_env_cache
                )
                if core_ok and core_id:
                    dep_shas[f"core:{mod_name}"] = core_id
                else:
                    dep_shas[f"core:{mod_name}"] = "unverified"
                    incomplete_reasons.append(
                        f"{side_label} {core_err or f'core import {mod_name} could not be verified'}"
                    )
                continue

            needs_lake_env = True
            local_rel = _resolve_local_module_path(
                mod_name, tree_blobs, lake_rel_prefix, extra_src_dirs=extra_src_dirs
            )
            if local_rel is not None:
                dep_sha = tree_blobs.get(local_rel)
                if dep_sha:
                    dep_shas[local_rel] = dep_sha
                cache_key = (commit, local_rel)
                if cache_key not in blob_cache:
                    blob_cache[cache_key] = _read_commit_blob_bytes(
                        commit, local_rel, repo_root, tree_blobs
                    )
                dep_bytes, dep_existed, dep_err = blob_cache[cache_key]
                if dep_err is not None or not dep_existed or dep_bytes is None:
                    incomplete_reasons.append(
                        f"{side_label} dependency '{local_rel}' could not be read from commit {commit[:12]}"
                    )
                    continue
                if not _wt_matches_commit_blob(repo_root / local_rel, dep_bytes):
                    incomplete_reasons.append(
                        f"{side_label} dependency '{local_rel}' at commit {commit[:12]} differs from working tree/Lake build environment"
                    )
                    olean_p, _ = _find_module_artifact_and_trace(mod_name, repo_lake_root)
                    if olean_p is not None:
                        actual_sha = _sha256_file(olean_p)
                        if actual_sha:
                            dep_shas[f"{local_rel}:loaded_olean"] = actual_sha
                elif repo_lake_root is None or not (repo_lake_root / ".lake").is_dir():
                    incomplete_reasons.append(
                        f"{side_label} dependency '{local_rel}' ({mod_name}) has no available `.lake` build environment"
                    )
                else:
                    art_ok, art_id, art_reasons = _verify_module_artifact(
                        mod_name=mod_name,
                        lake_root=repo_lake_root,
                        expected_src_bytes=dep_bytes,
                        expected_src_path=(repo_root / local_rel).resolve(),
                        expected_src_suffix=None,
                        active_lean_version=lean_version,
                        side_label=side_label,
                        env_cache=local_env_cache,
                    )
                    if art_id:
                        dep_shas[f"{local_rel}:artifact"] = art_id
                    if not art_ok:
                        incomplete_reasons.extend(art_reasons)
                    else:
                        nb_ok, nb_err = _verify_lake_nobuild(
                            mod_name, repo_lake_root, side_label, local_env_cache
                        )
                        if not nb_ok and nb_err:
                            incomplete_reasons.append(nb_err)
                try:
                    dep_text = dep_bytes.decode("utf-8", errors="strict")
                except UnicodeDecodeError:
                    incomplete_reasons.append(
                        f"{side_label} dependency '{local_rel}' at commit {commit[:12]} is not valid UTF-8"
                    )
                    dep_text = ""
                if dep_text:
                    sub_imports, sub_imp_err = _parse_lean_header_imports(dep_text)
                    if sub_imp_err is not None:
                        incomplete_reasons.append(
                            f"{side_label} dependency '{local_rel}' header imports could not be reliably parsed: {sub_imp_err}"
                        )
                    for sub_mod in sub_imports:
                        if sub_mod not in visited_mods:
                            queue.append((sub_mod, local_rel))
            else:
                has_ext_import = True
                if not manifest_loaded:
                    manifest_loaded = True
                    manifest_data, manifest_err = _load_commit_manifest(
                        commit, lake_rel_prefix, tree_blobs, repo_root, blob_cache
                    )
                ext_ok, ext_id, ext_reasons = _verify_external_import(
                    mod_name=mod_name,
                    lake_root=repo_lake_root,
                    manifest=manifest_data,
                    manifest_err=manifest_err,
                    active_lean_version=lean_version,
                    side_label=side_label,
                    env_cache=local_env_cache,
                )
                dep_shas[f"ext:{mod_name}"] = ext_id or "unverified"
                if not ext_ok:
                    incomplete_reasons.extend(ext_reasons)

    if needs_lake_env and tree_blobs is not None:
        if src_dir_errs:
            for sde in src_dir_errs:
                incomplete_reasons.append(f"{side_label} {sde}")
        manifest_rel = f"{lake_rel_prefix}/lake-manifest.json" if lake_rel_prefix else "lake-manifest.json"
        if has_ext_import and manifest_rel not in tree_blobs:
            incomplete_reasons.append(
                f"{side_label} project metadata '{manifest_rel}' is missing from commit {commit[:12]}"
            )
        for fname in _LAKE_META_FILES:
            meta_rel = f"{lake_rel_prefix}/{fname}" if lake_rel_prefix else fname
            if meta_rel in tree_blobs:
                cache_key = (commit, meta_rel)
                if cache_key not in blob_cache:
                    blob_cache[cache_key] = _read_commit_blob_bytes(
                        commit, meta_rel, repo_root, tree_blobs
                    )
                meta_bytes, meta_ok, meta_err = blob_cache[cache_key]
                if meta_err is not None or not meta_ok or meta_bytes is None:
                    incomplete_reasons.append(
                        f"{side_label} project metadata '{meta_rel}' could not be read from commit {commit[:12]}: {meta_err or 'missing'}"
                    )
                elif not _wt_matches_commit_blob(repo_root / meta_rel, meta_bytes):
                    incomplete_reasons.append(
                        f"{side_label} project metadata '{meta_rel}' at commit {commit[:12]} differs from working tree"
                    )
            elif (repo_root / meta_rel).is_file():
                incomplete_reasons.append(
                    f"{side_label} project metadata '{meta_rel}' exists in working tree but is absent from commit {commit[:12]}"
                )

    dedup_reasons = list(dict.fromkeys(incomplete_reasons))
    deps_digest = canonical_digest(dep_shas, namespace="diff_deps")
    snapshot_digest = canonical_digest(
        {
            "commit": commit,
            "rel_path": rel_path,
            "blob_sha": blob_sha,
            "source_digest": source_digest,
            "config_digest": config_digest,
            "deps_digest": deps_digest,
            "toolchain_digest": toolchain_digest,
        },
        namespace="diff_side_snapshot",
    )
    return SideSnapshot(
        commit=commit,
        rel_path=rel_path,
        blob_sha=blob_sha,
        source_digest=source_digest,
        config_digest=config_digest,
        deps_digest=deps_digest,
        toolchain_digest=toolchain_digest,
        snapshot_digest=snapshot_digest,
        snapshot_complete=not dedup_reasons,
        incomplete_reasons=dedup_reasons,
        source="git_commit",
    )


def _extract_base_snapshots(
    base_ref: str,
    changed_files: list[Path],
    repo_dir: Path,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    deleted_rel_paths: list[str] | None = None,
    rename_map: dict[Path, str] | None = None,
    base_notes_out: list[str] | None = None,
    *,
    status_by_file: dict[Path, str] | None = None,
    tree_blobs: dict[str, str] | None = None,
    read_errors_out: list[str] | None = None,
    base_lake_root: Path | None = None,
) -> tuple[
    dict[Path, dict[str, str]],
    dict[Path, dict[str, str]],
    dict[Path, dict[str, DeclIR]],
    dict[Path, list[LocalDefIR]],
    dict[Path, str],
    dict[str, ProbeOutput],
]:
    """Extract BASE fingerprints, types, DeclIRs, LocalDefIRs, and raw sources for diff auditing."""
    tmp_to_orig: dict[Path, Path] = {}
    tmp_to_deleted: dict[Path, str] = {}
    sources_out: dict[Path, str] = {}
    snap_dir: Path | None = None
    rmap = rename_map or {}
    smap = status_by_file or {}
    repo_root = repo_dir.resolve()
    try:
        to_extract: list[Path] = []
        lake_prefixes: set[str] = set()
        for lf in changed_files:
            resolved_lf = lf.resolve()
            # Added files (including non-.lean -> .lean renames) have no base `.lean` object.
            if smap.get(resolved_lf) == "A":
                continue
            if resolved_lf in rmap:
                rel_posix = rmap[resolved_lf]
            else:
                try:
                    rel_posix = resolved_lf.relative_to(repo_root).as_posix()
                except ValueError:
                    continue
            raw_bytes, existed, err = _read_commit_blob_bytes(
                base_ref, rel_posix, repo_root, tree_blobs
            )
            if err is not None:
                if read_errors_out is not None:
                    read_errors_out.append(err)
                elif base_notes_out is not None:
                    base_notes_out.append(err)
                continue
            if not existed or raw_bytes is None:
                if smap.get(resolved_lf) in ("M", "R"):
                    msg = f"Expected base object {base_ref[:12]}:{rel_posix} missing for status {smap[resolved_lf]}."
                    if read_errors_out is not None:
                        read_errors_out.append(msg)
                    elif base_notes_out is not None:
                        base_notes_out.append(msg)
                continue
            try:
                blob = raw_bytes.decode("utf-8", errors="strict")
            except UnicodeDecodeError as exc:
                msg = f"Invalid UTF-8 in base object {base_ref[:12]}:{rel_posix}: {exc}"
                if read_errors_out is not None:
                    read_errors_out.append(msg)
                elif base_notes_out is not None:
                    base_notes_out.append(msg)
                continue
            if snap_dir is None:
                snap_dir = Path(tempfile.mkdtemp(prefix="lean_faith_base_")).resolve()
            tmp_path = (snap_dir / rel_posix).resolve()
            tmp_path.parent.mkdir(parents=True, exist_ok=True)
            tmp_path.write_bytes(raw_bytes)
            tmp_to_orig[tmp_path] = resolved_lf
            sources_out[resolved_lf] = blob
            to_extract.append(tmp_path)
            if tree_blobs is not None:
                lp = _find_lake_rel_prefix(rel_posix, tree_blobs)
                if lp is not None:
                    lake_prefixes.add(lp)

        for del_rel in deleted_rel_paths or []:
            raw_bytes, existed, err = _read_commit_blob_bytes(
                base_ref, del_rel, repo_root, tree_blobs
            )
            if err is not None:
                if read_errors_out is not None:
                    read_errors_out.append(err)
                elif base_notes_out is not None:
                    base_notes_out.append(err)
                continue
            if not existed or raw_bytes is None:
                msg = f"Expected base object {base_ref[:12]}:{del_rel} missing for deleted file."
                if read_errors_out is not None:
                    read_errors_out.append(msg)
                elif base_notes_out is not None:
                    base_notes_out.append(msg)
                continue
            if snap_dir is None:
                snap_dir = Path(tempfile.mkdtemp(prefix="lean_faith_base_")).resolve()
            tmp_path = (snap_dir / del_rel).resolve()
            tmp_path.parent.mkdir(parents=True, exist_ok=True)
            tmp_path.write_bytes(raw_bytes)
            tmp_to_deleted[tmp_path] = del_rel
            to_extract.append(tmp_path)
            if tree_blobs is not None:
                lp = _find_lake_rel_prefix(del_rel, tree_blobs)
                if lp is not None:
                    lake_prefixes.add(lp)

        if not to_extract or snap_dir is None:
            return {}, {}, {}, {}, sources_out, {}

        repo_lake_root = base_lake_root if base_lake_root is not None else find_lake_root(repo_root)
        eff_lake_root = repo_lake_root
        if tree_blobs is not None and len(lake_prefixes) == 1:
            only_prefix = next(iter(lake_prefixes))
            src_lr = (repo_root / only_prefix).resolve() if only_prefix else repo_root
            linked = _materialize_lake_metadata(
                commit=base_ref,
                repo_root=repo_root,
                lake_rel_prefix=only_prefix,
                tree_blobs=tree_blobs,
                snap_dir=snap_dir,
                src_lake_root=src_lr if (src_lr / ".lake").is_dir() else repo_lake_root,
            )
            if linked is not None:
                eff_lake_root = linked

        base_ir = extract_files_batch(
            to_extract,
            extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
            timeout_s=max(cfg.extract_timeout_s, 180.0),
            allow_meta_exec=project_cfg.allow_metaprogramming,
            lake_root=eff_lake_root,
        )
        fps_out: dict[Path, dict[str, str]] = {}
        types_out: dict[Path, dict[str, str]] = {}
        decls_out: dict[Path, dict[str, DeclIR]] = {}
        defs_out: dict[Path, list[LocalDefIR]] = {}
        deleted_probes: dict[str, ProbeOutput] = {}

        for tmp_p, orig_p in tmp_to_orig.items():
            po = base_ir.get(tmp_p)
            if po is None or not po.ok:
                if base_notes_out is not None:
                    err_txt = (po.error if po is not None else "no output") or "unknown error"
                    base_notes_out.append(
                        f"BASE snapshot elaboration failed for {orig_p.name} ({base_ref}): {err_txt[:160]}"
                    )
                continue
            fps: dict[str, str] = {}
            tys: dict[str, str] = {}
            decls_map: dict[str, DeclIR] = {}
            for decl in po.declarations:
                spec_text, _ = resolve_spec(
                    decl=decl,
                    file_path=orig_p,
                    explicit_spec_path=cfg.spec_path,
                    inline_spec_text=cfg.inline_spec,
                )
                fps[decl.declName] = compute_fingerprint(decl, spec_text=spec_text)
                tys[decl.declName] = decl.probeType or decl.prettyType
                decls_map[decl.declName] = decl
            fps_out[orig_p] = fps
            types_out[orig_p] = tys
            decls_out[orig_p] = decls_map
            defs_out[orig_p] = list(po.definitions)

        for tmp_p, del_rel in tmp_to_deleted.items():
            po = base_ir.get(tmp_p)
            if po is not None and po.ok:
                deleted_probes[del_rel] = po
            elif base_notes_out is not None:
                err_txt = (po.error if po is not None else "no output") or "unknown error"
                base_notes_out.append(
                    f"BASE snapshot elaboration failed for deleted file {del_rel} ({base_ref}): {err_txt[:160]}"
                )

        return fps_out, types_out, decls_out, defs_out, sources_out, deleted_probes
    finally:
        _cleanup_snapshot_dir(snap_dir)


def _format_config_finding(
    *,
    decl_name: str,
    file_path: Path,
    fingerprint: str,
    sci_category: str,
    title: str,
    detail: str,
    evidence: str,
) -> DeclAuditResult:
    return DeclAuditResult(
        decl_name=decl_name,
        file_path=str(file_path),
        lifecycle_stage="post-proof",
        fingerprint=fingerprint,
        pretty_type="lean-faith.toml",
        probe_status="complete",
        findings=[
            Finding(
                rule_id="LSG017",
                layer="L1-static",
                severity=Severity.CRITICAL,
                sci_dimension=SCIDimension.HYGIENE,
                sci_category=sci_category,
                title=title,
                detail=detail,
                evidence=evidence,
                machine_verified=True,
            )
        ],
    )


def _remap_result_paths(
    results: list[DeclAuditResult],
    tmp_path: Path,
    logical_path: Path,
) -> list[DeclAuditResult]:
    tmp_str = str(tmp_path)
    tmp_posix = tmp_path.as_posix()
    logical_str = str(logical_path)
    out: list[DeclAuditResult] = []
    for r in results:
        if r.file_path in (tmp_str, tmp_posix):
            out.append(r.model_copy(update={"file_path": logical_str}))
        else:
            out.append(r)
    return out


def _remap_error_paths(errors: list[str], tmp_path: Path, logical_path: Path) -> list[str]:
    tmp_str = str(tmp_path)
    tmp_posix = tmp_path.as_posix()
    logical_str = str(logical_path)
    logical_posix = logical_path.as_posix()
    return [
        e.replace(tmp_str, logical_str).replace(tmp_posix, logical_posix)
        for e in errors
    ]


def _append_unique(items: list[str], message: str) -> None:
    if message and message not in items:
        items.append(message)


def audit_git_diff_bundle(
    base_ref: str,
    repo_dir: Path,
    cfg: AuditConfig,
    *,
    v2_file_collector: list | None = None,
    attach_external_gates: bool = True,
    v2_def_collector: dict[Path, list[tuple[str, str, str]]] | None = None,
) -> tuple[AuditReport, DiffExecutionMeta]:
    """Run git diff audit returning both v1 :class:`AuditReport` and structured v2 metadata."""
    from lean_faith import pipeline as _pl

    repo = repo_dir.resolve()
    combined = AuditReport(target=f"git-diff:{base_ref}")
    meta = DiffExecutionMeta(git_base=base_ref)

    diff_status = inspect_git_diff_status(base_ref, repo)
    meta.merge_base = diff_status.merge_base
    meta.head = diff_status.head
    meta.base_commit = diff_status.base_commit
    meta.error_code = diff_status.error_code
    meta.hint = diff_status.hint
    meta.status_by_file = dict(diff_status.status_by_file)
    meta.rename_map = dict(diff_status.rename_map)
    meta.config_changed = diff_status.config_changed
    if not diff_status.ok:
        err_msg = diff_status.error or f"git diff failed for base {base_ref!r}"
        if diff_status.hint and diff_status.hint not in err_msg:
            full_err = f"{err_msg} Hint: {diff_status.hint}"
        else:
            full_err = err_msg
        combined.errors.append(full_err)
        meta.fatal_error = full_err
        return combined, meta

    # Real git resolution always sets base_commit to a resolved commit SHA.
    # Direct unit-test mocks of `inspect_git_diff_status` omit base_commit.
    use_commit_snapshots = diff_status.base_commit is not None
    merge_base_commit = diff_status.merge_base or base_ref
    head_commit = diff_status.head or "HEAD"

    base_tree: dict[str, str] | None = None
    head_tree: dict[str, str] | None = None
    if use_commit_snapshots:
        base_tree, bt_err = _collect_commit_tree_blobs(merge_base_commit, repo)
        if bt_err:
            _append_unique(meta.read_errors, bt_err)
            _append_unique(combined.errors, bt_err)
        head_tree, ht_err = _collect_commit_tree_blobs(head_commit, repo)
        if ht_err:
            _append_unique(meta.read_errors, ht_err)
            _append_unique(combined.errors, ht_err)

    # Check config changes BEFORE deciding whether the diff is `no_changes`.
    head_toml_path = repo / "lean-faith.toml"
    base_cfg = ProjectConfig()
    if use_commit_snapshots:
        base_toml_bytes, base_toml_existed, base_toml_err = _read_commit_blob_bytes(
            merge_base_commit, "lean-faith.toml", repo, base_tree
        )
        head_toml_bytes, head_toml_existed, head_toml_err = _read_commit_blob_bytes(
            head_commit, "lean-faith.toml", repo, head_tree
        )
        meta.base_config_digest = _sha256_bytes(base_toml_bytes) if base_toml_bytes is not None else None
        meta.head_config_digest = _sha256_bytes(head_toml_bytes) if head_toml_bytes is not None else None
        if base_toml_err:
            _append_unique(meta.read_errors, base_toml_err)
            _append_unique(combined.errors, base_toml_err)
        if head_toml_err:
            _append_unique(meta.read_errors, head_toml_err)
            _append_unique(combined.errors, head_toml_err)

        base_toml_text: str | None = None
        if base_toml_existed and base_toml_bytes is not None:
            try:
                base_toml_text = base_toml_bytes.decode("utf-8", errors="strict")
                base_cfg = parse_project_config_text(base_toml_text)
            except Exception as exc:
                msg = f"Failed to parse base lean-faith.toml ({merge_base_commit[:12]}): {exc}"
                _append_unique(meta.read_errors, msg)
                _append_unique(combined.errors, msg)

        if cfg.config_path is None:
            if head_toml_existed and head_toml_bytes is not None:
                try:
                    head_toml_text = head_toml_bytes.decode("utf-8", errors="strict")
                    head_cfg = parse_project_config_text(
                        head_toml_text,
                        source_path=head_toml_path,
                    )
                    weakening = detect_config_weakening(base_cfg, head_cfg)
                    if weakening:
                        meta.config_changed = True
                        combined.results.append(
                            _format_config_finding(
                                decl_name="lean-faith.toml",
                                file_path=head_toml_path,
                                fingerprint="config-weakened:lean-faith.toml",
                                sci_category="H-ConfigWeakenedInPR",
                                title="PR weakened `lean-faith.toml` audit configuration",
                                detail=(
                                    "Head commit modified or added `lean-faith.toml` in a way that "
                                    "disables rules, downgrades severities, or excludes paths compared "
                                    "to the merge-base commit. Base branch config is enforced instead."
                                ),
                                evidence="; ".join(weakening),
                            )
                        )
                except Exception as exc:
                    msg = f"Failed to parse HEAD lean-faith.toml ({head_commit[:12]}): {exc}"
                    _append_unique(meta.read_errors, msg)
                    _append_unique(combined.errors, msg)
            elif base_toml_text is not None and head_toml_err is None:
                meta.config_changed = True
                weakening = detect_config_weakening(base_cfg, ProjectConfig())
                combined.results.append(
                    _format_config_finding(
                        decl_name="lean-faith.toml",
                        file_path=head_toml_path,
                        fingerprint="config-deleted:lean-faith.toml",
                        sci_category="H-ConfigDeletedInPR",
                        title="PR deleted `lean-faith.toml` audit configuration",
                        detail=(
                            "Head commit deleted `lean-faith.toml` that existed on the merge-base commit. "
                            "Base branch config is enforced instead and deletion is flagged as CRITICAL."
                        ),
                        evidence="; ".join(weakening) if weakening else "deleted lean-faith.toml",
                    )
                )

        if cfg.config_path is not None:
            project_cfg = load_project_config(repo, explicit_config=cfg.config_path)
        elif cfg.ignore_repo_config or cfg.strict:
            project_cfg = ProjectConfig()
        else:
            project_cfg = base_cfg
    else:
        # Legacy path for unit tests that mock `inspect_git_diff_status` directly.
        if cfg.config_path is not None:
            project_cfg = load_project_config(repo, explicit_config=cfg.config_path)
        elif cfg.ignore_repo_config or cfg.strict:
            project_cfg = ProjectConfig()
        else:
            base_toml = _read_git_blob(merge_base_commit, "lean-faith.toml", repo)
            base_cfg = parse_project_config_text(base_toml) if base_toml else ProjectConfig()
            if head_toml_path.is_file():
                try:
                    head_cfg = parse_project_config_text(
                        head_toml_path.read_text(encoding="utf-8"),
                        source_path=head_toml_path,
                    )
                    weakening = detect_config_weakening(base_cfg, head_cfg)
                    if weakening:
                        meta.config_changed = True
                        combined.results.append(
                            _format_config_finding(
                                decl_name="lean-faith.toml",
                                file_path=head_toml_path,
                                fingerprint="config-weakened:lean-faith.toml",
                                sci_category="H-ConfigWeakenedInPR",
                                title="PR weakened `lean-faith.toml` audit configuration",
                                detail=(
                                    "Head branch modified or added `lean-faith.toml` in a way that "
                                    "disables rules, downgrades severities, or excludes paths compared "
                                    "to the base branch. Base branch config is enforced instead."
                                ),
                                evidence="; ".join(weakening),
                            )
                        )
                except Exception as exc:
                    combined.errors.append(f"Failed to parse HEAD lean-faith.toml: {exc}")
            elif base_toml is not None:
                meta.config_changed = True
                weakening = detect_config_weakening(base_cfg, ProjectConfig())
                combined.results.append(
                    _format_config_finding(
                        decl_name="lean-faith.toml",
                        file_path=head_toml_path,
                        fingerprint="config-deleted:lean-faith.toml",
                        sci_category="H-ConfigDeletedInPR",
                        title="PR deleted `lean-faith.toml` audit configuration",
                        detail=(
                            "Head branch deleted `lean-faith.toml` that existed on the base branch. "
                            "Base branch config is enforced instead and deletion is flagged as CRITICAL."
                        ),
                        evidence="; ".join(weakening) if weakening else "deleted lean-faith.toml",
                    )
                )
            project_cfg = base_cfg

    meta.project_cfg = project_cfg
    meta.config_finding_results = list(combined.results)

    all_changed, all_deleted, rename_map = diff_status.files, diff_status.deleted, diff_status.rename_map
    changed = [
        p for p in all_changed if not project_cfg.is_path_excluded(p, base_dir=repo)
    ]
    deleted_rels = [
        rel
        for rel in all_deleted
        if not project_cfg.is_path_excluded((repo / rel), base_dir=repo)
    ]
    if (all_changed or all_deleted) and not changed and not deleted_rels:
        err_msg = "All changed/deleted .lean files in git diff were excluded by lean-faith.toml paths.exclude."
        combined.errors.append(err_msg)
        meta.fatal_error = err_msg
        meta.error_code = "all_files_excluded"
        return combined, meta
    if not changed and not deleted_rels:
        if not combined.results and not combined.errors and not meta.read_errors:
            meta.empty_reason = "no_changes"
        return combined, meta

    head_snap_dir: Path | None = None
    try:
        head_tmp_to_logical: dict[Path, Path] = {}
        logical_to_head_tmp: dict[Path, Path] = {}
        head_sources_by_file: dict[Path, str] = {}
        base_read_errors: list[str] = []
        base_notes: list[str] = []
        snap_blob_cache: dict[tuple[str, str], tuple[bytes | None, bool, str | None]] = {}
        snap_env_cache: dict[str, Any] = {}

        if use_commit_snapshots:
            # Build committed HEAD snapshot temp directory (never reads working-tree .lean sources).
            head_extract_paths: list[Path] = []
            head_lake_prefixes: set[str] = set()
            for logical_p in changed:
                resolved_lp = logical_p.resolve()
                try:
                    rel_posix = resolved_lp.relative_to(repo).as_posix()
                except ValueError:
                    msg = f"Changed file path outside repository root: {resolved_lp}"
                    _append_unique(meta.read_errors, msg)
                    _append_unique(combined.errors, msg)
                    continue
                raw_bytes, existed, read_err = _read_commit_blob_bytes(
                    head_commit, rel_posix, repo, head_tree
                )
                if read_err is not None or not existed or raw_bytes is None:
                    msg = read_err or f"Expected HEAD object {head_commit[:12]}:{rel_posix} missing."
                    _append_unique(meta.read_errors, msg)
                    _append_unique(combined.errors, msg)
                    meta.head_snapshots[resolved_lp] = _build_side_snapshot(
                        commit=head_commit,
                        rel_path=rel_posix,
                        raw_bytes=None,
                        source_text=None,
                        blob_sha=head_tree.get(rel_posix) if head_tree else None,
                        config_digest=meta.head_config_digest,
                        tree_blobs=head_tree,
                        repo_root=repo,
                        side_label="HEAD",
                        blob_cache=snap_blob_cache,
                    env_cache=snap_env_cache,
                        initial_error=msg,
                    )
                    continue
                try:
                    source_text = raw_bytes.decode("utf-8", errors="strict")
                except UnicodeDecodeError as exc:
                    msg = f"Invalid UTF-8 in HEAD object {head_commit[:12]}:{rel_posix}: {exc}"
                    _append_unique(meta.read_errors, msg)
                    _append_unique(combined.errors, msg)
                    meta.head_snapshots[resolved_lp] = _build_side_snapshot(
                        commit=head_commit,
                        rel_path=rel_posix,
                        raw_bytes=raw_bytes,
                        source_text=None,
                        blob_sha=head_tree.get(rel_posix) if head_tree else None,
                        config_digest=meta.head_config_digest,
                        tree_blobs=head_tree,
                        repo_root=repo,
                        side_label="HEAD",
                        blob_cache=snap_blob_cache,
                    env_cache=snap_env_cache,
                        initial_error=msg,
                    )
                    continue

                if head_snap_dir is None:
                    head_snap_dir = Path(tempfile.mkdtemp(prefix="lean_faith_head_")).resolve()
                tmp_p = (head_snap_dir / rel_posix).resolve()
                tmp_p.parent.mkdir(parents=True, exist_ok=True)
                tmp_p.write_bytes(raw_bytes)
                head_tmp_to_logical[tmp_p] = resolved_lp
                logical_to_head_tmp[resolved_lp] = tmp_p
                head_extract_paths.append(tmp_p)
                head_sources_by_file[resolved_lp] = source_text
                if head_tree is not None:
                    lp = _find_lake_rel_prefix(rel_posix, head_tree)
                    if lp is not None:
                        head_lake_prefixes.add(lp)

                meta.head_snapshots[resolved_lp] = _build_side_snapshot(
                    commit=head_commit,
                    rel_path=rel_posix,
                    raw_bytes=raw_bytes,
                    source_text=source_text,
                    blob_sha=head_tree.get(rel_posix) if head_tree else None,
                    config_digest=meta.head_config_digest,
                    tree_blobs=head_tree,
                    repo_root=repo,
                    side_label="HEAD",
                    blob_cache=snap_blob_cache,
                    env_cache=snap_env_cache,
                )

            head_lake_root = find_lake_root(repo)
            if head_snap_dir is not None and head_tree is not None and len(head_lake_prefixes) == 1:
                only_prefix = next(iter(head_lake_prefixes))
                src_lr = (repo / only_prefix).resolve() if only_prefix else repo
                linked = _materialize_lake_metadata(
                    commit=head_commit,
                    repo_root=repo,
                    lake_rel_prefix=only_prefix,
                    tree_blobs=head_tree,
                    snap_dir=head_snap_dir,
                    src_lake_root=src_lr if (src_lr / ".lake").is_dir() else head_lake_root,
                )
                if linked is not None:
                    head_lake_root = linked

            meta.head_sources_by_file = dict(head_sources_by_file)

            if head_extract_paths and (os.cpu_count() or 1) > 1:
                with ThreadPoolExecutor(max_workers=2) as extract_pool:
                    fut_head = extract_pool.submit(
                        extract_files_batch,
                        head_extract_paths,
                        decl_name=cfg.decl_name,
                        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
                        timeout_s=max(cfg.extract_timeout_s, 180.0),
                        allow_meta_exec=project_cfg.allow_metaprogramming,
                        lake_root=head_lake_root,
                    )
                    fut_base = extract_pool.submit(
                        _extract_base_snapshots,
                        merge_base_commit,
                        changed,
                        repo,
                        cfg,
                        project_cfg,
                        deleted_rel_paths=deleted_rels,
                        rename_map=rename_map,
                        base_notes_out=base_notes,
                        status_by_file=diff_status.status_by_file,
                        tree_blobs=base_tree,
                        read_errors_out=base_read_errors,
                        base_lake_root=find_lake_root(repo),
                    )
                    raw_head_ir = fut_head.result()
                    (
                        base_fps_by_file,
                        base_types_by_file,
                        base_decls_by_file,
                        base_defs_by_file,
                        base_sources_by_file,
                        deleted_probes,
                    ) = fut_base.result()
            else:
                raw_head_ir = (
                    extract_files_batch(
                        head_extract_paths,
                        decl_name=cfg.decl_name,
                        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
                        timeout_s=max(cfg.extract_timeout_s, 180.0),
                        allow_meta_exec=project_cfg.allow_metaprogramming,
                        lake_root=head_lake_root,
                    )
                    if head_extract_paths
                    else {}
                )
                (
                    base_fps_by_file,
                    base_types_by_file,
                    base_decls_by_file,
                    base_defs_by_file,
                    base_sources_by_file,
                    deleted_probes,
                ) = _extract_base_snapshots(
                    merge_base_commit,
                    changed,
                    repo,
                    cfg,
                    project_cfg,
                    deleted_rel_paths=deleted_rels,
                    rename_map=rename_map,
                    base_notes_out=base_notes,
                    status_by_file=diff_status.status_by_file,
                    tree_blobs=base_tree,
                    read_errors_out=base_read_errors,
                    base_lake_root=find_lake_root(repo),
                )

            head_ir: dict[Path, ProbeOutput] = {}
            for tmp_p, po in raw_head_ir.items():
                logical_p = head_tmp_to_logical.get(tmp_p.resolve(), tmp_p.resolve())
                head_ir[logical_p] = po

            # Build BASE SideSnapshot metadata (for M/R and D files; A files are single-sided).
            for logical_p in changed:
                resolved_lp = logical_p.resolve()
                if diff_status.status_by_file.get(resolved_lp) == "A":
                    continue
                if resolved_lp in rename_map:
                    rel_posix = rename_map[resolved_lp]
                else:
                    try:
                        rel_posix = resolved_lp.relative_to(repo).as_posix()
                    except ValueError:
                        continue
                bsrc = base_sources_by_file.get(resolved_lp)
                raw_b, _, b_err = _read_commit_blob_bytes(
                    merge_base_commit, rel_posix, repo, base_tree
                ) if bsrc is not None else (None, False, f"Base snapshot unavailable for {merge_base_commit[:12]}:{rel_posix}")
                meta.base_snapshots[resolved_lp] = _build_side_snapshot(
                    commit=merge_base_commit,
                    rel_path=rel_posix,
                    raw_bytes=raw_b,
                    source_text=bsrc,
                    blob_sha=base_tree.get(rel_posix) if base_tree else None,
                    config_digest=meta.base_config_digest,
                    tree_blobs=base_tree,
                    repo_root=repo,
                    side_label="BASE",
                    blob_cache=snap_blob_cache,
                    env_cache=snap_env_cache,
                    initial_error=b_err,
                )

            for del_rel in deleted_rels:
                raw_d, d_ok, d_err = _read_commit_blob_bytes(
                    merge_base_commit, del_rel, repo, base_tree
                )
                dsrc = None
                if d_ok and raw_d is not None and d_err is None:
                    with contextlib.suppress(UnicodeDecodeError):
                        dsrc = raw_d.decode("utf-8", errors="strict")
                meta.deleted_snapshots[del_rel] = _build_side_snapshot(
                    commit=merge_base_commit,
                    rel_path=del_rel,
                    raw_bytes=raw_d,
                    source_text=dsrc,
                    blob_sha=base_tree.get(del_rel) if base_tree else None,
                    config_digest=meta.base_config_digest,
                    tree_blobs=base_tree,
                    repo_root=repo,
                    side_label="BASE",
                    blob_cache=snap_blob_cache,
                    env_cache=snap_env_cache,
                    initial_error=d_err,
                )

            meta.base_sources_by_file = dict(base_sources_by_file)
            for re_err in base_read_errors:
                _append_unique(meta.read_errors, re_err)
                _append_unique(combined.errors, re_err)
        else:
            # Legacy mock path (tests mocking `inspect_git_diff_status` without `base_commit`).
            if changed and (os.cpu_count() or 1) > 1:
                with ThreadPoolExecutor(max_workers=2) as extract_pool:
                    fut_head = extract_pool.submit(
                        extract_files_batch,
                        changed,
                        decl_name=cfg.decl_name,
                        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
                        timeout_s=max(cfg.extract_timeout_s, 180.0),
                        allow_meta_exec=project_cfg.allow_metaprogramming,
                    )
                    fut_base = extract_pool.submit(
                        _extract_base_snapshots,
                        merge_base_commit,
                        changed,
                        repo,
                        cfg,
                        project_cfg,
                        deleted_rel_paths=deleted_rels,
                        rename_map=rename_map,
                        base_notes_out=base_notes,
                    )
                    head_ir = fut_head.result()
                    (
                        base_fps_by_file,
                        base_types_by_file,
                        base_decls_by_file,
                        base_defs_by_file,
                        base_sources_by_file,
                        deleted_probes,
                    ) = fut_base.result()
            else:
                head_ir = (
                    extract_files_batch(
                        changed,
                        decl_name=cfg.decl_name,
                        extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
                        timeout_s=max(cfg.extract_timeout_s, 180.0),
                        allow_meta_exec=project_cfg.allow_metaprogramming,
                    )
                    if changed
                    else {}
                )
                (
                    base_fps_by_file,
                    base_types_by_file,
                    base_decls_by_file,
                    base_defs_by_file,
                    base_sources_by_file,
                    deleted_probes,
                ) = _extract_base_snapshots(
                    merge_base_commit,
                    changed,
                    repo,
                    cfg,
                    project_cfg,
                    deleted_rel_paths=deleted_rels,
                    rename_map=rename_map,
                    base_notes_out=base_notes,
                )

        if base_notes:
            combined.external_gate_notes.extend(base_notes)
        meta.base_decls_by_file = dict(base_decls_by_file)
        meta.head_ir_by_file = dict(head_ir)
        meta.deleted_probes = dict(deleted_probes)

        # Detect snapshot-incomplete modified files (relation checks cannot be certified).
        for logical_p in changed:
            resolved_lp = logical_p.resolve()
            if diff_status.status_by_file.get(resolved_lp) == "A":
                continue
            reasons: list[str] = []
            bsnap = meta.base_snapshots.get(resolved_lp)
            hsnap = meta.head_snapshots.get(resolved_lp)
            if bsnap is not None and not bsnap.snapshot_complete:
                reasons.extend(bsnap.incomplete_reasons)
            if hsnap is not None and not hsnap.snapshot_complete:
                reasons.extend(hsnap.incomplete_reasons)
            if reasons:
                meta.snapshot_incomplete_files[resolved_lp] = list(dict.fromkeys(reasons))
                note = (
                    f"Diff snapshot incomplete for {resolved_lp.name}: "
                    + "; ".join(meta.snapshot_incomplete_files[resolved_lp])
                )
                _append_unique(combined.external_gate_notes, note)
                if cfg.check_diff_equiv:
                    _append_unique(combined.errors, note)

        for del_rel, dprobe in sorted(deleted_probes.items()):
            if dprobe.leanVersion and not combined.lean_version:
                combined.lean_version = dprobe.leanVersion
            deleted_decl_names = {d.declName for d in dprobe.declarations}
            for bdecl in dprobe.declarations:
                combined.results.append(
                    DeclAuditResult(
                        decl_name=bdecl.declName,
                        file_path=str((repo / del_rel).resolve()),
                        lifecycle_stage="post-proof",
                        fingerprint=f"deleted-file:{del_rel}:{bdecl.declName}",
                        pretty_type=bdecl.prettyType,
                        probe_status="complete",
                        findings=[
                            Finding(
                                rule_id="LSG208",
                                layer="L2-probe",
                                severity=Severity.CRITICAL,
                                sci_dimension=SCIDimension.SEMANTIC,
                                sci_category="S-TheoremDeletedInPR",
                                title=f"Theorem `{bdecl.declName}` removed by deleting `{del_rel}`",
                                detail=(
                                    f"File `{del_rel}` containing `{bdecl.declName}` was deleted in this PR."
                                ),
                                evidence=f"Deleted file `{del_rel}`: {bdecl.declName} : {bdecl.prettyType}",
                                machine_verified=True,
                            )
                        ],
                    )
                )
            for bdef in dprobe.definitions:
                if bdef.kind == "prop_axiom" and bdef.name in deleted_decl_names:
                    continue
                combined.results.append(
                    DeclAuditResult(
                        decl_name=bdef.name,
                        file_path=str((repo / del_rel).resolve()),
                        lifecycle_stage="post-proof",
                        fingerprint=f"deleted-file-def:{del_rel}:{bdef.name}",
                        pretty_type=bdef.prettyType,
                        probe_status="complete",
                        findings=[
                            Finding(
                                rule_id="LSG209",
                                layer="L2-probe",
                                severity=Severity.CRITICAL,
                                sci_dimension=SCIDimension.SEMANTIC,
                                sci_category="S-DefinitionDeletedInPR",
                                title=f"Definition `{bdef.name}` removed by deleting `{del_rel}`",
                                detail=(
                                    f"File `{del_rel}` containing {bdef.kind} `{bdef.name}` was deleted in this PR."
                                ),
                                evidence=f"Deleted file `{del_rel}`: {bdef.kind} {bdef.name} : {bdef.prettyType}",
                                machine_verified=True,
                            )
                        ],
                    )
                )

        if not changed:
            if v2_file_collector is not None:
                meta.execution_plan = _pl._preplan_diff_run(
                    repo=repo,
                    cfg=cfg,
                    project_cfg=project_cfg,
                    changed=[],
                    head_ir={},
                    base_fps_by_file={},
                    base_decls_by_file={},
                    base_defs_by_file={},
                    base_sources_by_file={},
                    extra_results=combined.results,
                    include_external_gates=bool(
                        cfg.with_axiom_audit or cfg.comparator_config is not None
                    ),
                    head_sources_by_file={},
                    snapshot_overrides=_build_snapshot_overrides(meta, repo),
                )
            if attach_external_gates:
                _pl._attach_external_gates(combined, repo, cfg)
            return combined, meta

        missing_head_files: list[Path] = []
        for lf in changed:
            if lf.resolve() not in head_ir:
                missing_head_files.append(lf.resolve())
        meta.missing_head_files = list(missing_head_files)

        pre_plan = None
        if v2_file_collector is not None:
            pre_plan = _pl._preplan_diff_run(
                repo=repo,
                cfg=cfg,
                project_cfg=project_cfg,
                changed=changed,
                head_ir=head_ir,
                base_fps_by_file=base_fps_by_file,
                base_decls_by_file=base_decls_by_file,
                base_defs_by_file=base_defs_by_file,
                base_sources_by_file=base_sources_by_file,
                extra_results=combined.results,
                include_external_gates=bool(
                    cfg.with_axiom_audit or cfg.comparator_config is not None
                ),
                head_sources_by_file=head_sources_by_file if use_commit_snapshots else None,
                snapshot_overrides=_build_snapshot_overrides(meta, repo) if use_commit_snapshots else None,
            )
            meta.execution_plan = pre_plan

        cache = VerdictCache(cfg.cache_dir) if (cfg.run_llm and cfg.use_cache) else None
        block_cache: dict[Path, list[DeclBlock]] = {}
        block_cache_lock = threading.Lock()
        collector_lock = threading.Lock()

        def _run_diff_file(lf: Path) -> tuple[str, list[DeclAuditResult], list[ExcludedConstIR], int, list[str]]:
            resolved_lf = lf.resolve()
            probe = head_ir.get(resolved_lf)
            if probe is None:
                return "", [], [], 0, [f"Batch IR extraction returned no result for {resolved_lf}"]
            pre_targets = (
                pre_plan.targets_by_file.get(resolved_lf)
                if pre_plan is not None
                else None
            )
            audit_path = logical_to_head_tmp.get(resolved_lf, resolved_lf)
            file_cfg = (
                replace(cfg, check_diff_equiv=False)
                if (cfg.check_diff_equiv and resolved_lf in meta.snapshot_incomplete_files)
                else cfg
            )
            local_v2: list | None = [] if v2_file_collector is not None else None
            local_defs: dict[Path, list[tuple[str, str, str]]] | None = (
                {} if v2_def_collector is not None else None
            )
            res, sk, errs = _pl._audit_extracted_file(
                audit_path,
                probe,
                file_cfg,
                project_cfg,
                cache=cache,
                base_fingerprints=base_fps_by_file.get(resolved_lf),
                base_types=base_types_by_file.get(resolved_lf),
                base_decls=base_decls_by_file.get(resolved_lf),
                base_defs=base_defs_by_file.get(resolved_lf),
                base_source=base_sources_by_file.get(resolved_lf),
                is_diff_mode=True,
                block_cache=block_cache,
                block_cache_lock=block_cache_lock,
                v2_collector=local_v2,
                preallocated_targets=pre_targets,
                v2_def_collector=local_defs,
            )
            if audit_path != resolved_lf:
                res = _remap_result_paths(res, audit_path, resolved_lf)
                errs = _remap_error_paths(errs, audit_path, resolved_lf)
            if v2_file_collector is not None and local_v2:
                with collector_lock:
                    for rec in local_v2:
                        if rec.file_path != resolved_lf:
                            rec.file_path = resolved_lf
                        v2_file_collector.append(rec)
            if v2_def_collector is not None and local_defs:
                with collector_lock:
                    for k, val in local_defs.items():
                        mapped_k = resolved_lf if k.resolve() == audit_path.resolve() else k
                        v2_def_collector[mapped_k] = val
            return probe.leanVersion, res, list(probe.excludedConstants), sk, errs

        workers = min(len(changed), max(1, min(6, os.cpu_count() or 1)))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for lver, results, excluded, skipped, errors in pool.map(_run_diff_file, changed):
                if lver and not combined.lean_version:
                    combined.lean_version = lver
                combined.results.extend(results)
                combined.excluded_constants.extend(excluded)
                combined.skipped_unchanged_decls += skipped
                combined.errors.extend(errors)
        if attach_external_gates:
            _pl._attach_external_gates(combined, repo, cfg)
        return combined, meta
    finally:
        _cleanup_snapshot_dir(head_snap_dir)


def _build_snapshot_overrides(
    meta: DiffExecutionMeta,
    repo: Path,
) -> dict[Path, tuple[str, bool]]:
    """Map logical repo file paths to `(snapshot_digest, snapshot_complete)` from committed snapshots."""
    overrides: dict[Path, tuple[str, bool]] = {}
    for lp, hsnap in meta.head_snapshots.items():
        inc = lp in meta.snapshot_incomplete_files
        overrides[lp.resolve()] = (hsnap.snapshot_digest, hsnap.snapshot_complete and not inc)
    for del_rel, dsnap in meta.deleted_snapshots.items():
        overrides[(repo / del_rel).resolve()] = (dsnap.snapshot_digest, dsnap.snapshot_complete)
    if meta.head_config_digest or meta.base_config_digest:
        cfg_digest = meta.head_config_digest or meta.base_config_digest or ""
        overrides[(repo / "lean-faith.toml").resolve()] = (cfg_digest, True)
    return overrides


def audit_git_diff(base_ref: str, repo_dir: Path, cfg: AuditConfig) -> AuditReport:
    """Incrementally audit ONLY added/changed/deleted declarations since `base_ref` (+ BASE-vs-HEAD checks)."""
    report, _ = audit_git_diff_bundle(base_ref, repo_dir, cfg)
    return report
