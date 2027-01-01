"""Canonical benchmark manifest, offline mode resolution, and identity hashing.

Implements the D1 reproducibility protocol:
- Unified tri-state mode resolution across `seed`, `mixed`, and `leanreviewbench`.
- Canonical UTF-8 JSON serialization and SHA-256 digests excluding timestamps,
  `run_id`, credentials, and absolute temporary directory paths.
- Three distinct identities per case/experiment:
  1. `pair_key`: stable cross-mode pairing key (case_id, target, canonical source, gold).
  2. `experiment_key`: mode + effective config + toolchain + lockfile + ordered manifest.
  3. `resume_key`: experiment_key + pair_key + actual executed files + dependency env + model slice.
- Explicit `retention` policy defaulting to `digest_only` (no raw specs/code/prompts persisted).
"""

from __future__ import annotations

import hashlib
import json
import os
import platform
import random
import subprocess
from collections import deque
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any, Literal
from urllib.parse import urlsplit

from lean_faith import __version__
from lean_faith.audit_result import canonical_digest, canonical_json, normalize_rel_path
from lean_faith.bench_metrics import (
    _extract_project_group,
    partition_items_by_project,
    sanitize_source_label,
)
from lean_faith.ir import Severity

BENCH_PROTOCOL_VERSION = "2.0"
BENCH_PROMPT_VERSION = "formalrx-cc-v1"
MIXED_DEFAULT_LIMIT = 30
DEFAULT_RETENTION: Literal["digest_only", "replay_allowed"] = "digest_only"

SingleBenchMode = Literal["static", "kernel", "llm"]
AblationOption = Literal["auto", "static", "kernel", "llm", "all"]
RetentionMode = Literal["digest_only", "replay_allowed"]

VALID_ABLATIONS: tuple[str, ...] = ("auto", "static", "kernel", "llm", "all")
SINGLE_MODES: tuple[SingleBenchMode, ...] = ("static", "kernel", "llm")

_PROJECT_DEP_FILENAMES: tuple[str, ...] = (
    "lakefile.toml",
    "lakefile.lean",
    "lake-manifest.json",
    "lean-toolchain",
)

_LOCKFILE_CANDIDATES: tuple[str, ...] = (
    "uv.lock",
    "pyproject.toml",
    "lean/lakefile.toml",
    "lean/lake-manifest.json",
    "lean/lean-toolchain",
)

_FORBIDDEN_CONFIG_KEY_PARTS: tuple[str, ...] = (
    "api_key",
    "apikey",
    "token",
    "secret",
    "password",
    "authorization",
    "bearer",
    "credential",
)

_IGNORED_DEP_DIRS: frozenset[str] = frozenset(
    {
        ".git",
        ".lake",
        ".lean-faith-bench",
        ".lean-faith-cache",
        ".mypy_cache",
        ".pytest_cache",
        ".ruff_cache",
        "__pycache__",
        "build",
        "dist",
        "node_modules",
        "out",
        "reports",
        "results",
    }
)

_BUILTIN_LEAN_ROOTS: frozenset[str] = frozenset({"Init", "Lake", "Lean", "Std"})

_HEADER_IMPORT_MODIFIERS: frozenset[str] = frozenset({"public", "meta", "private"})

_HEADER_KEYWORDS: frozenset[str] = frozenset(
    {"module", "prelude", "public", "meta", "private", "import"}
)

_BODY_CMD_STARTERS: frozenset[str] = frozenset(
    {
        "abbrev",
        "attribute",
        "axiom",
        "builtin_initialize",
        "class",
        "coinductive",
        "declare_syntax_cat",
        "def",
        "elab",
        "elab_rules",
        "end",
        "example",
        "export",
        "extends",
        "inductive",
        "infix",
        "infixl",
        "infixr",
        "initialize",
        "instance",
        "lemma",
        "local",
        "macro",
        "macro_rules",
        "mutual",
        "namespace",
        "noncomputable",
        "notation",
        "opaque",
        "open",
        "partial",
        "postfix",
        "prefix",
        "register_option",
        "scoped",
        "section",
        "set_option",
        "structure",
        "syntax",
        "theorem",
        "universe",
        "universes",
        "variable",
        "variables",
        "where",
    }
)

_LEAN_ID_FORBIDDEN_CHARS: frozenset[str] = frozenset("()[]{},;:\"\u00ab\u00bb/\\@#`$=+*<>")

_IMPL_PKG_EXCLUDED_DIRS: frozenset[str] = frozenset({"_seed_cases"})

_IMPL_SOURCE_SCOPES: tuple[str, ...] = ("src/lean_faith", "lean")

_IMPL_LEAN_META_FILES: tuple[str, ...] = (
    "lean/lakefile.toml",
    "lean/lakefile.lean",
    "lean/lake-manifest.json",
    "lean/lean-toolchain",
)

_VALID_DATASET_KINDS: frozenset[str] = frozenset({"seed", "mixed", "leanreviewbench"})

_TOOL_VERSION_CACHE: dict[str, str | None] = {}


def normalize_text(text: str) -> str:
    """Normalize line endings to LF for cross-platform canonical hashing."""
    return text.replace("\r\n", "\n").replace("\r", "\n")


def hash_text_normalized(text: str) -> str:
    """Compute SHA-256 digest over LF-normalized UTF-8 text."""
    return "sha256:" + hashlib.sha256(normalize_text(text).encode("utf-8")).hexdigest()


def hash_file_normalized(path: Path) -> tuple[str, int]:
    """Compute SHA-256 digest over a file (LF-normalized for UTF-8 text, raw for binary)."""
    raw = path.read_bytes()
    try:
        text = raw.decode("utf-8")
        encoded = normalize_text(text).encode("utf-8")
    except UnicodeDecodeError:
        encoded = raw
    return "sha256:" + hashlib.sha256(encoded).hexdigest(), len(raw)


def sanitize_base_url(url: str | None) -> str | None:
    """Strip credentials, paths, query strings, and fragments from a base URL."""
    if not url or not url.strip():
        return None
    parts = urlsplit(url.strip())
    if not parts.scheme or not parts.hostname:
        return None
    host = parts.hostname
    if ":" in host and not host.startswith("["):
        host = f"[{host}]"
    port = f":{parts.port}" if parts.port is not None else ""
    return f"{parts.scheme}://{host}{port}"


def _strip_secret_fields(mapping: Mapping[str, Any]) -> dict[str, Any]:
    cleaned: dict[str, Any] = {}
    for key in sorted(mapping):
        low = str(key).lower()
        if any(part in low for part in _FORBIDDEN_CONFIG_KEY_PARTS):
            continue
        val = mapping[key]
        if isinstance(val, Mapping):
            cleaned[str(key)] = _strip_secret_fields(val)
        else:
            cleaned[str(key)] = val
    return cleaned


def resolve_retention(
    retention: str | None = None,
    *,
    allow_raw_retention: bool = False,
) -> RetentionMode:
    """Resolve explicit manifest retention policy; defaults to `digest_only`."""
    if retention is None or not str(retention).strip():
        return "replay_allowed" if allow_raw_retention else DEFAULT_RETENTION
    norm = str(retention).strip().lower()
    if norm == "digest_only":
        return "digest_only"
    if norm == "replay_allowed":
        return "replay_allowed"
    raise ValueError(
        f"Unknown retention policy `{retention}` (expected `digest_only` or `replay_allowed`)."
    )


def resolve_bench_modes(
    ablation: str | None = "auto",
    llm_preference: bool | None = None,
) -> tuple[list[SingleBenchMode], Literal["unspecified", "allow", "forbid"]]:
    """Resolve requested ablation and tri-state LLM preference into concrete modes.

    Rules:
    - `auto` (or `None`): `kernel` unless `llm_preference is True`, which selects `llm`.
    - `all`: `["static", "kernel"]` unless `llm_preference is True`, which appends `"llm"`.
    - Explicit `static` or `kernel`: keeps that exact scope regardless of `llm_preference`.
    - Explicit `llm`: authorized unless `llm_preference is False`, which raises `ValueError`.
    """
    raw = "auto" if ablation is None else ablation.strip().lower()
    if raw not in VALID_ABLATIONS:
        raise ValueError(
            f"Unknown ablation mode `{ablation}` (use `auto`, `static`, `kernel`, `llm`, or `all`)."
        )

    pref_label: Literal["unspecified", "allow", "forbid"]
    if llm_preference is True:
        pref_label = "allow"
    elif llm_preference is False:
        pref_label = "forbid"
    else:
        pref_label = "unspecified"

    if raw == "auto":
        modes: list[SingleBenchMode] = ["llm"] if llm_preference is True else ["kernel"]
    elif raw == "all":
        modes = ["static", "kernel", "llm"] if llm_preference is True else ["static", "kernel"]
    elif raw == "static":
        modes = ["static"]
    elif raw == "kernel":
        modes = ["kernel"]
    else:  # raw == "llm"
        if llm_preference is False:
            raise ValueError(
                "Conflicting options: explicit `llm` mode cannot be combined with `--no-llm`."
            )
        modes = ["llm"]

    return modes, pref_label


def resolve_effective_limit(
    dataset: str,
    requested_limit: int | None,
) -> tuple[int | None, bool]:
    """Distinguish omitted `--limit` from an explicit limit (including explicit `30`)."""
    if requested_limit is not None and requested_limit < 0:
        raise ValueError(f"limit must be >= 0 (got {requested_limit}).")
    limit_explicit = requested_limit is not None
    if dataset == "mixed":
        return (requested_limit if limit_explicit else MIXED_DEFAULT_LIMIT), limit_explicit
    return requested_limit, limit_explicit


def resolve_mode_workers(
    dataset_kind: Literal["seed", "mixed", "leanreviewbench"],
    mode: SingleBenchMode,
    case_count: int,
    requested_workers: int | None = None,
    cpu_count: int | None = None,
) -> int:
    """Canonical worker budget shared by manifest generation and runtime execution."""
    n = max(1, int(case_count))
    if dataset_kind == "seed":
        if mode == "llm":
            return 1
        cpus = cpu_count if cpu_count is not None else (os.cpu_count() or 4)
        return min(n, max(2, min(6, int(cpus))))
    req = max(1, int(requested_workers if requested_workers is not None else 4))
    return min(req, n)


def _probe_cli_version(binary: str) -> str | None:
    if binary in _TOOL_VERSION_CACHE:
        return _TOOL_VERSION_CACHE[binary]
    try:
        proc = subprocess.run(
            [binary, "--version"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
            encoding="utf-8",
            errors="replace",
        )
        out = (proc.stdout or proc.stderr or "").strip().splitlines()
        val = out[0].strip() if proc.returncode == 0 and out else None
    except (OSError, subprocess.SubprocessError):
        val = None
    _TOOL_VERSION_CACHE[binary] = val
    return val


def resolve_prompt_info() -> dict[str, str]:
    """Return prompt template version and canonical digest without creating any client."""
    try:
        from lean_faith import llm_auditor

        payload = {
            "blind": normalize_text(getattr(llm_auditor, "_BLIND_SYSTEM_PROMPT", "")),
            "judge": normalize_text(getattr(llm_auditor, "_JUDGE_SYSTEM_PROMPT", "")),
            "arbiter": normalize_text(getattr(llm_auditor, "_ARBITER_SYSTEM_PROMPT", "")),
        }
    except Exception:
        payload = {"blind": "", "judge": "", "arbiter": ""}
    return {
        "prompt_version": BENCH_PROMPT_VERSION,
        "prompt_digest": canonical_digest(payload, namespace="bench_prompt_templates"),
    }


def collect_toolchain_info(
    *,
    python_version: str | None = None,
    lean_version: str | None = ...,  # type: ignore[assignment]
    lake_version: str | None = ...,  # type: ignore[assignment]
) -> dict[str, Any]:
    """Collect normalized toolchain versions and a stable toolchain digest."""
    py_ver = python_version if python_version is not None else platform.python_version()
    lean_ver = _probe_cli_version("lean") if lean_version is ... else lean_version
    lake_ver = _probe_cli_version("lake") if lake_version is ... else lake_version

    limitations: list[str] = []
    if not lean_ver:
        limitations.append("lean version unavailable; toolchain reproduction incomplete")
    if not lake_ver:
        limitations.append("lake version unavailable; toolchain reproduction incomplete")

    payload = {
        "lake_version": lake_ver,
        "lean_version": lean_ver,
        "python_version": py_ver,
    }
    return {
        **payload,
        "digest": canonical_digest(payload, namespace="bench_toolchain"),
        "limitations": limitations,
    }


def _is_impl_source_relpath(rel_posix: str) -> bool:
    parts = Path(rel_posix).parts
    if any(part in _IGNORED_DEP_DIRS for part in parts):
        return False
    if rel_posix.startswith("src/lean_faith/"):
        if any(part in _IMPL_PKG_EXCLUDED_DIRS for part in parts):
            return False
        if rel_posix.endswith((".py", ".lean")):
            return True
        if rel_posix == "src/lean_faith/junk_registry.toml":
            return True
        return Path(rel_posix).name in _PROJECT_DEP_FILENAMES
    if rel_posix.startswith("lean/") and rel_posix.endswith(".lean"):
        return True
    return rel_posix in _IMPL_LEAN_META_FILES


def _collect_pkg_impl_entries(
    pkg_root: Path,
    logical_prefix: str,
    seen: set[str],
    entries: list[dict[str, str]],
) -> None:
    if not pkg_root.is_dir():
        return
    for fp in pkg_root.rglob("*"):
        if not fp.is_file():
            continue
        rel_sub = fp.relative_to(pkg_root).as_posix()
        rel = f"{logical_prefix}/{rel_sub}"
        if not _is_impl_source_relpath(rel) or rel in seen:
            continue
        seen.add(rel)
        digest, _ = hash_file_normalized(fp)
        entries.append({"path": rel, "sha256": digest})


def collect_implementation_info(repo_dir: Path | None = None) -> dict[str, Any]:
    """Hash audit implementation sources (Python, bundled Lean probes, and repo Lean files).

    Covers both source checkouts (`src/lean_faith/**` including `lean_probe/Extract.lean`,
    plus `lean/**`) and installed wheels (falling back to the live `lean_faith` package
    directory when `repo_dir` is omitted). Excludes `_seed_cases`, generated reports, and
    build caches so unrelated files and relocated paths do not perturb the digest.
    """
    entries: list[dict[str, str]] = []
    seen: set[str] = set()

    if repo_dir is not None:
        root = repo_dir.resolve()
        _collect_pkg_impl_entries(root / "src" / "lean_faith", "src/lean_faith", seen, entries)
    else:
        root = Path(__file__).resolve().parents[2]
        src_pkg = root / "src" / "lean_faith"
        if src_pkg.is_dir():
            _collect_pkg_impl_entries(src_pkg, "src/lean_faith", seen, entries)
        else:
            # Installed wheel/package fallback: hash live package Python & Lean probe files.
            _collect_pkg_impl_entries(Path(__file__).resolve().parent, "src/lean_faith", seen, entries)

    lean_root = root / "lean"
    if lean_root.is_dir():
        for fp in lean_root.rglob("*.lean"):
            if not fp.is_file():
                continue
            rel = fp.relative_to(root).as_posix()
            if not _is_impl_source_relpath(rel) or rel in seen:
                continue
            seen.add(rel)
            digest, _ = hash_file_normalized(fp)
            entries.append({"path": rel, "sha256": digest})

    for meta_rel in _IMPL_LEAN_META_FILES:
        fp = root / meta_rel
        if fp.is_file() and meta_rel not in seen:
            seen.add(meta_rel)
            digest, _ = hash_file_normalized(fp)
            entries.append({"path": meta_rel, "sha256": digest})

    entries.sort(key=lambda e: e["path"])
    if not entries:
        return {
            "available": False,
            "file_count": 0,
            "has_python": False,
            "has_lean": False,
            "digest": None,
            "limitations": ["audit implementation metadata unavailable; cases cannot be verified as reusable"],
        }
    has_python = any(e["path"].endswith(".py") for e in entries)
    has_lean = any(e["path"].endswith(".lean") for e in entries)
    lims: list[str] = []
    if not has_lean:
        lims.append("no Lean probe/linter implementation sources found in implementation digest")
    return {
        "available": True,
        "file_count": len(entries),
        "has_python": has_python,
        "has_lean": has_lean,
        "digest": canonical_digest(entries, namespace="bench_implementation"),
        "limitations": lims,
    }


def collect_git_info(repo_dir: Path | None = None) -> dict[str, Any]:
    """Collect git HEAD SHA and source-scoped worktree digest safely without mutating the repo.

    Scopes status/diff/untracked hashing strictly to implementation sources under
    `src/lean_faith` and `lean` so generated reports or unrelated dirty files do
    not perturb `worktree_digest`.
    """
    root = (repo_dir or Path(__file__).resolve().parents[2]).resolve()
    safe_dir = root.as_posix()

    def _run_git(*args: str) -> subprocess.CompletedProcess[str] | None:
        try:
            return subprocess.run(
                ["git", "-c", "core.quotepath=false", "-c", f"safe.directory={safe_dir}", *args],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
                encoding="utf-8",
                errors="replace",
            )
        except (OSError, subprocess.SubprocessError):
            return None

    head_proc = _run_git("rev-parse", "HEAD")
    if head_proc is None or head_proc.returncode != 0:
        return {
            "commit": None,
            "dirty": None,
            "worktree_digest": None,
            "limitations": ["git commit metadata unavailable"],
        }

    commit = head_proc.stdout.strip() or None
    status_proc = _run_git("status", "--porcelain", "-uall", "--", *_IMPL_SOURCE_SCOPES)
    diff_proc = _run_git("diff", "HEAD", "--", *_IMPL_SOURCE_SCOPES)
    untracked_proc = _run_git("ls-files", "--others", "--exclude-standard", "--", *_IMPL_SOURCE_SCOPES)
    if status_proc is None or status_proc.returncode != 0:
        return {
            "commit": commit,
            "dirty": None,
            "worktree_digest": None,
            "limitations": ["git worktree status unavailable"],
        }

    status_lines = [
        line
        for line in normalize_text(status_proc.stdout).splitlines()
        if line.strip()
        and (
            _is_impl_source_relpath(line[3:].strip().replace("\\", "/").strip('"'))
            if len(line) > 3
            else False
        )
    ]
    status_text = "\n".join(status_lines)
    untracked_entries: list[dict[str, str]] = []
    if untracked_proc is not None and untracked_proc.returncode == 0:
        for raw_rel in normalize_text(untracked_proc.stdout).splitlines():
            rel = raw_rel.strip().replace("\\", "/")
            if not rel or not _is_impl_source_relpath(rel):
                continue
            fp = root / rel
            if fp.is_file():
                digest, _ = hash_file_normalized(fp)
                untracked_entries.append({"path": rel, "sha256": digest})
        untracked_entries.sort(key=lambda e: e["path"])

    dirty = bool(status_text or untracked_entries)
    diff_text = normalize_text(diff_proc.stdout) if (diff_proc and diff_proc.returncode == 0) else ""
    worktree_digest = canonical_digest(
        {
            "commit": commit,
            "dirty": dirty,
            "status": status_text,
            "diff_digest": hash_text_normalized(diff_text),
            "untracked_sources": untracked_entries,
        },
        namespace="bench_worktree",
    )
    return {
        "commit": commit,
        "dirty": dirty,
        "worktree_digest": worktree_digest,
        "limitations": [],
    }


def collect_lockfile_info(repo_dir: Path | None = None) -> dict[str, Any]:
    """Hash repository lockfiles and Lean dependency manifests relative to `repo_dir`."""
    root = repo_dir or Path(__file__).resolve().parents[2]
    entries: list[dict[str, str]] = []
    for rel in _LOCKFILE_CANDIDATES:
        candidate = root / rel
        if candidate.is_file():
            digest, _ = hash_file_normalized(candidate)
            entries.append({"path": normalize_rel_path(rel), "sha256": digest})
    if not entries:
        return {
            "available": False,
            "files": [],
            "digest": None,
            "limitations": ["lockfile metadata unavailable"],
        }
    return {
        "available": True,
        "files": entries,
        "digest": canonical_digest(entries, namespace="bench_lockfile"),
        "limitations": [],
    }


def _strip_lean_comments(text: str) -> str:
    """Strip Lean 4 line (`--`) and nested block (`/- ... -/`) comments, skipping strings."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif ch == "/" and nxt == "-":
            # Emit a single space so block comments never glue adjacent header tokens.
            out.append(" ")
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
        elif ch == '"':
            in_str = True
            out.append('"')
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _parse_lean_module_parts(spec: str) -> list[str] | None:
    """Parse a Lean 4 dotted module name supporting Unicode and `\u00abescaped\u00bb` segments.

    Returns `None` when the syntax is malformed or contains path traversal tokens.
    """
    s = spec.strip()
    if not s:
        return None
    parts: list[str] = []
    i = 0
    n = len(s)
    while i < n:
        if s[i] == "\u00ab":
            end = s.find("\u00bb", i + 1)
            if end == -1:
                return None
            seg = s[i + 1 : end]
            if not seg or seg in (".", "..") or "/" in seg or "\\" in seg or "\x00" in seg:
                return None
            parts.append(seg)
            i = end + 1
        else:
            start = i
            while i < n and s[i] != ".":
                ch = s[i]
                if ch.isspace() or ch in _LEAN_ID_FORBIDDEN_CHARS:
                    return None
                i += 1
            seg = s[start:i]
            if not seg or seg in (".", ".."):
                return None
            first = seg[0]
            if first.isdigit() or first == "'":
                return None
            parts.append(seg)
        if i == n:
            break
        if s[i] != ".":
            return None
        i += 1
        if i == n:
            # Trailing dot like `Foo.`
            return None
    return parts if parts else None


def _skip_lean_ws(text: str, pos: int) -> tuple[int, bool]:
    n = len(text)
    crossed_nl = False
    while pos < n and text[pos].isspace():
        if text[pos] == "\n":
            crossed_nl = True
        pos += 1
    return pos, crossed_nl


def _read_lean_header_word(text: str, pos: int) -> tuple[str, int]:
    n = len(text)
    start = pos
    while pos < n and not text[pos].isspace() and text[pos] not in _LEAN_ID_FORBIDDEN_CHARS:
        pos += 1
    return text[start:pos], pos


def _read_lean_module_spec(text: str, pos: int) -> tuple[str | None, int, bool]:
    """Read a Lean module spec starting at non-whitespace `pos`.

    Supports `\u00abescaped\u00bb` segments containing spaces and stops at unescaped
    whitespace. Returns `(spec_or_none, end_pos, unclosed_guillemet)`.
    """
    n = len(text)
    i = pos
    while i < n:
        ch = text[i]
        if ch == "\u00ab":
            end = text.find("\u00bb", i + 1)
            nl = text.find("\n", i + 1)
            if end == -1 or (nl != -1 and nl < end):
                return None, (nl if nl != -1 else n), True
            i = end + 1
        elif ch.isspace():
            break
        else:
            i += 1
    return text[pos:i], i, False


def _line_bounds(text: str, pos: int) -> tuple[int, int]:
    start = text.rfind("\n", 0, pos) + 1
    end = text.find("\n", pos)
    if end == -1:
        end = len(text)
    return start, end


def _is_lean_body_cmd_start(text: str, pos: int, word: str) -> bool:
    if pos >= len(text):
        return False
    if text[pos] == "#" or text[pos : pos + 2] == "@[":
        return True
    return word in _BODY_CMD_STARTERS


def _parse_lean_imports(text: str) -> tuple[list[list[str]], list[str]]:
    """Extract `(parsed_module_parts, unparseable_import_lines)` from a Lean 4 header.

    Scans the module header token stream (after stripping comments and blanking string
    contents) so same-line forms such as `prelude import Init import Defs` and
    `module public import Defs` are parsed accurately. Supports Unicode identifiers,
    `\u00abescaped\u00bb` segments, `module`/`prelude`, `public`/`meta`/`private`
    modifiers, and `import all`. Malformed import clauses are returned conservatively in
    `unparseable_import_lines` so callers never silently treat them as import-free.
    """
    cleaned = _strip_lean_comments(normalize_text(text))
    n = len(cleaned)
    seen: set[tuple[str, ...]] = set()
    mods: list[list[str]] = []
    unparseable: list[str] = []
    unparseable_seen: set[str] = set()

    def _record_bad(start_pos: int, end_pos: int | None = None) -> int:
        line_start, line_end = _line_bounds(cleaned, start_pos)
        label = cleaned[line_start : (line_end if end_pos is None else end_pos)].strip()
        if not label:
            label = cleaned[line_start:line_end].strip() or "import"
        if label not in unparseable_seen:
            unparseable_seen.add(label)
            unparseable.append(label)
        return line_end

    pos, _ = _skip_lean_ws(cleaned, 0)
    seen_module = False
    seen_prelude = False
    seen_any_import = False

    while pos < n:
        clause_start = pos
        word, word_end = _read_lean_header_word(cleaned, pos)

        if word == "module":
            if seen_module or seen_prelude or seen_any_import:
                line_end = _record_bad(clause_start)
                pos, _ = _skip_lean_ws(cleaned, line_end)
                continue
            seen_module = True
            pos, _ = _skip_lean_ws(cleaned, word_end)
            continue

        if word == "prelude":
            if seen_prelude or seen_any_import:
                line_end = _record_bad(clause_start)
                pos, _ = _skip_lean_ws(cleaned, line_end)
                continue
            seen_prelude = True
            pos, _ = _skip_lean_ws(cleaned, word_end)
            continue

        if word not in _HEADER_IMPORT_MODIFIERS and word != "import":
            break

        # Consume zero or more import modifiers (`public`/`meta`/`private`).
        scan = pos
        cur_word, cur_end = word, word_end
        while cur_word in _HEADER_IMPORT_MODIFIERS:
            scan, _ = _skip_lean_ws(cleaned, cur_end)
            if scan >= n:
                break
            cur_word, cur_end = _read_lean_header_word(cleaned, scan)

        if cur_word != "import":
            # Normal body declaration such as `public def`, `meta def`, or `private theorem`.
            break

        seen_any_import = True
        p, crossed_nl = _skip_lean_ws(cleaned, cur_end)
        if p >= n:
            _record_bad(clause_start)
            break

        next_word, next_end = _read_lean_header_word(cleaned, p)
        if next_word in _HEADER_KEYWORDS:
            # Dangling `import` before another header keyword (e.g. `prelude import Init import`).
            _record_bad(clause_start, cur_end)
            pos = p
            continue
        if crossed_nl and _is_lean_body_cmd_start(cleaned, p, next_word):
            # Dangling `import` followed by a body command on the next line.
            _record_bad(clause_start, cur_end)
            break

        if next_word == "all" and p < n and cleaned[p] != "\u00ab":
            p_after_all, all_crossed_nl = _skip_lean_ws(cleaned, next_end)
            if p_after_all >= n:
                _record_bad(clause_start)
                break
            after_all_word, _ = _read_lean_header_word(cleaned, p_after_all)
            if after_all_word in _HEADER_KEYWORDS:
                _record_bad(clause_start, next_end)
                pos = p_after_all
                continue
            if all_crossed_nl and _is_lean_body_cmd_start(cleaned, p_after_all, after_all_word):
                _record_bad(clause_start, next_end)
                break
            p = p_after_all

        spec, spec_end, unclosed = _read_lean_module_spec(cleaned, p)
        if unclosed or spec is None:
            line_end = _record_bad(clause_start)
            pos, _ = _skip_lean_ws(cleaned, line_end)
            continue

        parts = _parse_lean_module_parts(spec)
        if parts is None:
            line_end = _record_bad(clause_start)
            pos, _ = _skip_lean_ws(cleaned, line_end)
            continue

        key = tuple(parts)
        if key not in seen:
            seen.add(key)
            mods.append(parts)

        after_pos, after_crossed_nl = _skip_lean_ws(cleaned, spec_end)
        if after_pos >= n:
            break
        if after_crossed_nl:
            pos = after_pos
            continue

        trail_word, _ = _read_lean_header_word(cleaned, after_pos)
        if trail_word in _HEADER_KEYWORDS:
            pos = after_pos
            continue
        if _is_lean_body_cmd_start(cleaned, after_pos, trail_word):
            break

        # Unexpected trailing token on the same line after an import (e.g. `import Foo Bar`).
        line_end = _record_bad(clause_start)
        pos, _ = _skip_lean_ws(cleaned, line_end)

    return mods, unparseable


def _load_lake_manifest_packages(dirs: Sequence[Path]) -> set[str]:
    """Return lowercase package names declared in any `lake-manifest.json` under `dirs`."""
    pkgs: set[str] = set()
    for base in dirs:
        mf = base / "lake-manifest.json"
        if not mf.is_file():
            continue
        try:
            data = json.loads(mf.read_text(encoding="utf-8", errors="replace"))
        except (OSError, json.JSONDecodeError):
            continue
        if isinstance(data, Mapping):
            for entry in data.get("packages") or ():
                if isinstance(entry, Mapping) and entry.get("name"):
                    pkgs.add(str(entry["name"]).strip().lower())
    return pkgs


def _collect_dir_dep_files(dirs: Sequence[Path]) -> list[dict[str, str]]:
    """Collect relative digests of Lean dependency manifests in candidate project dirs."""
    seen_rel: set[str] = set()
    entries: list[dict[str, str]] = []
    for base in dirs:
        if not base.is_dir():
            continue
        for name in _PROJECT_DEP_FILENAMES:
            fp = base / name
            if fp.is_file():
                rel = normalize_rel_path(name)
                if rel in seen_rel:
                    continue
                seen_rel.add(rel)
                digest, _ = hash_file_normalized(fp)
                entries.append({"rel_path": rel, "sha256": digest})
    entries.sort(key=lambda e: e["rel_path"])
    return entries


def _rel_label_for_path(fp: Path, roots: Sequence[Path]) -> str:
    resolved = fp.resolve()
    for root in roots:
        try:
            return normalize_rel_path(resolved.relative_to(root.resolve()).as_posix())
        except ValueError:
            continue
    return normalize_rel_path(fp.name)


def _resolve_local_lean_imports(
    entry_files: Sequence[Path],
    search_roots: Sequence[Path],
    *,
    rel_roots: Sequence[Path],
    manifest_packages: set[str],
    already_seen: set[Path] | None = None,
) -> tuple[list[tuple[Path, str, str, int]], list[str]]:
    """Transitively resolve local Lean imports across `search_roots`.

    Returns `(resolved_files, unverified_imports)` where each resolved tuple is
    `(resolved_path, rel_path, sha256, size_bytes)` excluding `entry_files` themselves.
    """
    seen: set[Path] = {p.resolve() for p in entry_files}
    if already_seen:
        seen.update(p.resolve() for p in already_seen)
    entry_set: set[Path] = {p.resolve() for p in entry_files}
    resolved_roots = [(root, root.resolve()) for root in search_roots]

    queue: deque[Path] = deque(entry_files)
    resolved_deps: list[tuple[Path, str, str, int]] = []
    unverified: list[str] = []
    unverified_seen: set[str] = set()

    while queue:
        cur = queue.popleft()
        try:
            text = cur.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        cur_rel = _rel_label_for_path(cur, rel_roots)
        parsed_mods, unparseable_lines = _parse_lean_imports(text)
        if unparseable_lines:
            bad_digests = sorted({hash_text_normalized(line) for line in unparseable_lines})
            bad_digest = canonical_digest(bad_digests, namespace="bench_import_diag")
            msg = (
                f"unparseable import statement(s) in {cur_rel} "
                f"(count={len(unparseable_lines)}, digest={bad_digest})"
            )
            if msg not in unverified_seen:
                unverified_seen.add(msg)
                unverified.append(msg)
        file_unverified_digests: set[str] = set()
        for mod_parts in parsed_mods:
            top = mod_parts[0]
            if top in _BUILTIN_LEAN_ROOTS:
                continue
            mod_label = ".".join(mod_parts)
            found: Path | None = None
            for root, root_res in resolved_roots:
                cand = root.joinpath(*mod_parts[:-1], f"{mod_parts[-1]}.lean")
                if not cand.is_file():
                    continue
                try:
                    cand_res = cand.resolve()
                except OSError:
                    continue
                if cand_res.is_file() and cand_res.is_relative_to(root_res):
                    found = cand_res
                    break
            if found is not None:
                if found not in seen and found not in entry_set:
                    seen.add(found)
                    digest, size_b = hash_file_normalized(found)
                    rel = _rel_label_for_path(found, rel_roots)
                    resolved_deps.append((found, rel, digest, size_b))
                    queue.append(found)
            elif top.lower() not in manifest_packages:
                file_unverified_digests.add(hash_text_normalized(mod_label))
        if file_unverified_digests:
            unv_list = sorted(file_unverified_digests)
            unv_digest = canonical_digest(unv_list, namespace="bench_import_diag")
            msg = (
                f"unverified import(s) in {cur_rel} "
                f"(count={len(unv_list)}, digest={unv_digest})"
            )
            if msg not in unverified_seen:
                unverified_seen.add(msg)
                unverified.append(msg)

    resolved_deps.sort(key=lambda t: t[1])
    return resolved_deps, unverified


def _safe_relative_source(item: Mapping[str, Any]) -> str:
    file_raw = item.get("file")
    return sanitize_source_label(
        str(item.get("source") or ""),
        file_rel=(str(file_raw) if file_raw else None),
    )


def _gold_payload(item: Mapping[str, Any]) -> dict[str, Any]:
    label = str(item.get("label") or "").strip()
    expected_rules = sorted(str(r) for r in (item.get("expected_rules") or []))
    err_cat = str(
        item.get("error_category")
        or item.get("sci_gold")
        or (expected_rules[0] if expected_rules else ("misaligned" if label == "misformalized" else "aligned"))
    ).strip()
    return {
        "error_category": err_cat,
        "expected_rules": expected_rules,
        "gold_version": str(item.get("gold_version") or "v1"),
        "label": label,
        "sci_gold": str(item.get("sci_gold") or ""),
    }


def compute_pair_key(
    *,
    case_id: str,
    project_group: str,
    target: str,
    canonical_source_digest: str,
    informal_spec_digest: str,
    gold_digest: str,
) -> str:
    """Compute cross-mode pairing key independent of mode, config, toolchain, and temp paths."""
    payload = {
        "canonical_source_digest": canonical_source_digest,
        "case_id": case_id,
        "gold_digest": gold_digest,
        "informal_spec_digest": informal_spec_digest,
        "project_group": project_group,
        "protocol_version": BENCH_PROTOCOL_VERSION,
        "target": target,
    }
    return canonical_digest(payload, namespace="bench_pair_key")


def compute_experiment_key(
    *,
    dataset: str,
    mode: SingleBenchMode,
    split: str,
    dev_ratio: float,
    seed: int,
    requested_limit: int | None,
    effective_limit: int | None,
    flag_threshold: str,
    toolchain_digest: str,
    lockfile_digest: str | None,
    config_digest: str,
    cases_digest: str,
    implementation_digest: str | None = None,
) -> str:
    """Compute experiment key binding mode, config, toolchain, lockfile, implementation, and manifest."""
    payload = {
        "cases_digest": cases_digest,
        "config_digest": config_digest,
        "dataset": dataset,
        "dev_ratio": round(float(dev_ratio), 6),
        "effective_limit": effective_limit,
        "flag_threshold": flag_threshold,
        "implementation_digest": implementation_digest,
        "lockfile_digest": lockfile_digest,
        "mode": mode,
        "protocol_version": BENCH_PROTOCOL_VERSION,
        "requested_limit": requested_limit,
        "seed": int(seed),
        "split": split,
        "toolchain_digest": toolchain_digest,
    }
    return canonical_digest(payload, namespace="bench_experiment_key")


def compute_resume_key(
    *,
    experiment_key: str,
    pair_key: str,
    execution_input_source: str,
    execution_files_digest: str,
    dependency_env_digest: str,
    model_slice_digest: str,
    input_verified: bool,
) -> str:
    """Compute per-case resume key binding experiment, actual executed files, env, and slice."""
    payload = {
        "dependency_env_digest": dependency_env_digest,
        "execution_files_digest": execution_files_digest,
        "execution_input_source": execution_input_source,
        "experiment_key": experiment_key,
        "input_verified": bool(input_verified),
        "model_slice_digest": model_slice_digest,
        "pair_key": pair_key,
        "protocol_version": BENCH_PROTOCOL_VERSION,
    }
    return canonical_digest(payload, namespace="bench_resume_key")


def fingerprint_case_inputs(
    item: Mapping[str, Any],
    *,
    base_dir: Path | None = None,
    formal_slice: str | None = None,
    informal_slice: str | None = None,
    toolchain_digest: str | None = None,
) -> dict[str, Any]:
    """Compute verified digests of the ACTUAL executed source, dependency env, slices, and gold.

    Never embeds absolute temporary directory paths in any returned digest or rel_path.
    When an expected file or `formal_dir` is missing, sets `input_verified=False` and
    `reusable=False` with an explicit limitation string.
    """
    limitations: list[str] = []
    execution_files: list[dict[str, Any]] = []
    dep_files: list[dict[str, str]] = []
    input_verified = True
    reusable = True

    file_rel_raw = item.get("file")
    formal_dir_raw = str(item.get("formal_dir") or "").strip()
    raw_formal_code = str(item.get("formal_code") or "")
    raw_informal = str(item.get("informal_spec") or "")

    if file_rel_raw:
        rel_str = normalize_rel_path(str(file_rel_raw))
        file_path = (base_dir / rel_str) if base_dir is not None else Path(rel_str)
        if file_path.is_file():
            digest, size_b = hash_file_normalized(file_path)
            execution_files.append({"rel_path": rel_str, "sha256": digest, "size_bytes": size_b})
            execution_input_source = "file"
            search_dirs = [file_path.parent]
            if base_dir is not None and base_dir.resolve() != file_path.parent.resolve():
                search_dirs.append(base_dir)
            dep_files = _collect_dir_dep_files(search_dirs)
            manifest_pkgs = _load_lake_manifest_packages(search_dirs)
            rel_roots = [base_dir, file_path.parent] if base_dir is not None else [file_path.parent]
            local_deps, unverified_imports = _resolve_local_lean_imports(
                [file_path],
                search_dirs,
                rel_roots=rel_roots,
                manifest_packages=manifest_pkgs,
            )
            for _, dep_rel, dep_sha, dep_size in local_deps:
                execution_files.append({"rel_path": dep_rel, "sha256": dep_sha, "size_bytes": dep_size})
                dep_files.append({"rel_path": dep_rel, "sha256": dep_sha})
            dep_files.sort(key=lambda e: e["rel_path"])
            if unverified_imports:
                input_verified = False
                reusable = False
                limitations.extend(unverified_imports)
        else:
            execution_input_source = "missing_file"
            input_verified = False
            reusable = False
            limitations.append(f"declared source file missing: {rel_str}")
    elif formal_dir_raw:
        fdir = Path(formal_dir_raw)
        if fdir.is_dir():
            execution_input_source = "formal_dir"
            dir_lean_files: list[Path] = []
            for lf in sorted(fdir.rglob("*.lean"), key=lambda p: p.relative_to(fdir).as_posix()):
                if not lf.is_file():
                    continue
                if any(part in _IGNORED_DEP_DIRS for part in lf.relative_to(fdir).parts):
                    continue
                rel = lf.relative_to(fdir).as_posix()
                digest, size_b = hash_file_normalized(lf)
                execution_files.append({"rel_path": rel, "sha256": digest, "size_bytes": size_b})
                dir_lean_files.append(lf)
            if not execution_files:
                input_verified = False
                reusable = False
                limitations.append("formal_dir contains no .lean files; actual input cannot be verified")
            search_dirs = [fdir, fdir.parent]
            dep_files = _collect_dir_dep_files(search_dirs)
            manifest_pkgs = _load_lake_manifest_packages(search_dirs)
            local_deps, unverified_imports = _resolve_local_lean_imports(
                dir_lean_files,
                search_dirs,
                rel_roots=[fdir, fdir.parent],
                manifest_packages=manifest_pkgs,
            )
            for _, dep_rel, dep_sha, dep_size in local_deps:
                execution_files.append({"rel_path": dep_rel, "sha256": dep_sha, "size_bytes": dep_size})
                dep_files.append({"rel_path": dep_rel, "sha256": dep_sha})
            dep_files.sort(key=lambda e: e["rel_path"])
            if unverified_imports:
                input_verified = False
                reusable = False
                limitations.extend(unverified_imports)
        else:
            execution_input_source = "missing_formal_dir"
            input_verified = False
            reusable = False
            limitations.append("formal_dir does not exist; actual executed input cannot be verified")
    elif not raw_formal_code.strip():
        execution_input_source = "empty_formal_code"
        input_verified = False
        reusable = False
        limitations.append("formal_code is missing or blank; actual executed input cannot be verified")
    else:
        execution_input_source = "embedded_formal_code"
        emb_digest = hash_text_normalized(raw_formal_code)
        execution_files.append(
            {
                "rel_path": "BenchCase.lean",
                "sha256": emb_digest,
                "size_bytes": len(normalize_text(raw_formal_code).encode("utf-8")),
            }
        )
        emb_mods, emb_unparseable = _parse_lean_imports(raw_formal_code)
        emb_unverified = [
            ".".join(parts) for parts in emb_mods if parts[0] not in _BUILTIN_LEAN_ROOTS
        ]
        if emb_unparseable:
            input_verified = False
            reusable = False
            bad_digests = sorted({hash_text_normalized(line) for line in emb_unparseable})
            bad_digest = canonical_digest(bad_digests, namespace="bench_import_diag")
            limitations.append(
                f"unparseable import statement(s) in embedded formal_code "
                f"(count={len(emb_unparseable)}, digest={bad_digest})"
            )
        if emb_unverified:
            input_verified = False
            reusable = False
            unv_digests = sorted({hash_text_normalized(mod) for mod in emb_unverified})
            unv_digest = canonical_digest(unv_digests, namespace="bench_import_diag")
            limitations.append(
                f"unverified import(s) in embedded formal_code "
                f"(count={len(unv_digests)}, digest={unv_digest})"
            )

    execution_files_digest = canonical_digest(
        {
            "execution_input_source": execution_input_source,
            "files": execution_files,
            "input_verified": input_verified,
        },
        namespace="bench_execution_files",
    )

    if formal_slice is not None:
        effective_formal_slice = formal_slice
    elif file_rel_raw and execution_files:
        effective_formal_slice = ""
        file_digest = execution_files[0]["sha256"]
        formal_slice_digest = file_digest
    else:
        effective_formal_slice = raw_formal_code
        formal_slice_digest = hash_text_normalized(effective_formal_slice)

    if formal_slice is not None or not (file_rel_raw and execution_files):
        formal_slice_digest = hash_text_normalized(effective_formal_slice)

    effective_informal = informal_slice if informal_slice is not None else raw_informal
    informal_spec_digest = hash_text_normalized(effective_informal)

    canonical_source_digest = canonical_digest(
        {
            "execution_files_digest": execution_files_digest,
            "execution_input_source": execution_input_source,
            "input_verified": input_verified,
        },
        namespace="bench_canonical_source",
    )

    dep_env_digest = canonical_digest(
        {
            "dependency_files": dep_files,
            "toolchain_digest": toolchain_digest,
        },
        namespace="bench_dependency_env",
    )

    gold = _gold_payload(item)
    gold_digest = canonical_digest(gold, namespace="bench_gold")

    case_id = str(item.get("id") or "").strip()
    sanitized_source = _safe_relative_source(item)
    group_item = dict(item)
    if sanitized_source:
        group_item["source"] = sanitized_source
    project_group = _extract_project_group(group_item)
    target = str(item.get("decl_root") or item.get("decl") or "").strip()
    pair_key = compute_pair_key(
        case_id=case_id,
        project_group=project_group,
        target=target,
        canonical_source_digest=canonical_source_digest,
        informal_spec_digest=informal_spec_digest,
        gold_digest=gold_digest,
    )

    return {
        "case_id": case_id,
        "project_group": project_group,
        "source": sanitized_source,
        "target": target,
        "gold_label": gold["label"],
        "gold_version": gold["gold_version"],
        "error_category": gold["error_category"],
        "expected_rules": gold["expected_rules"],
        "informal_spec_digest": informal_spec_digest,
        "formal_slice_digest": formal_slice_digest,
        "canonical_source_digest": canonical_source_digest,
        "execution_input_source": execution_input_source,
        "execution_files": execution_files,
        "execution_files_digest": execution_files_digest,
        "dependency_files": dep_files,
        "dependency_env_digest": dep_env_digest,
        "gold_digest": gold_digest,
        "input_verified": input_verified,
        "reusable": reusable,
        "limitations": limitations,
        "pair_key": pair_key,
    }


def _deterministic_select_seed(seed: int, split: str) -> int:
    digest = hashlib.sha256(f"bench_select:{int(seed)}:{split}".encode()).digest()
    return int.from_bytes(digest[:8], "big")


def prepare_benchmark_cases(
    raw_items: Sequence[Mapping[str, Any]],
    *,
    split: str = "all",
    dev_ratio: float = 0.3,
    seed: int = 42,
    limit: int | None = None,
    base_dir: Path | None = None,
    toolchain_digest: str | None = None,
    slice_fn: Any | None = None,
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Freeze raw items, partition by project group, then deterministically select & limit.

    Order of operations (invariant to input list permutation):
    1. Fingerprint and assign `project_group` to every raw item.
    2. Canonically sort ALL frozen entries before partitioning.
    3. Partition ALL frozen entries into disjoint `dev`/`test` project groups
       (single project group is fixed into `test`, leaving `dev` empty with a note).
    4. Filter to the requested `split` (`all`, `dev`, or `test`).
    5. Shuffle deterministically within the partition using `seed`.
    6. Apply `limit` (if not `None`) inside the partition.
    """
    norm_split = split.strip().lower()
    if norm_split not in ("all", "dev", "test"):
        raise ValueError(f"Unsupported split `{split}` (expected `all`, `dev`, or `test`).")
    if limit is not None and limit < 0:
        raise ValueError(f"limit must be >= 0 (got {limit}).")

    frozen: list[dict[str, Any]] = []
    for raw in raw_items:
        item = dict(raw)
        if item.get("source") or item.get("file"):
            item["source"] = _safe_relative_source(item)
        item["project_group"] = _extract_project_group(item)
        formal_slice: str | None = None
        informal_slice: str | None = None
        if slice_fn is not None:
            informal_slice, formal_slice = slice_fn(item)
        fp = fingerprint_case_inputs(
            item,
            base_dir=base_dir,
            formal_slice=formal_slice,
            informal_slice=informal_slice,
            toolchain_digest=toolchain_digest,
        )
        frozen.append({"_item": item, "_fp": fp, "project_group": item["project_group"]})

    # Step 2: canonical ordering independent of raw input order.
    frozen.sort(
        key=lambda e: (
            e["project_group"],
            e["_fp"]["case_id"],
            e["_fp"]["target"],
            e["_fp"]["pair_key"],
            canonical_json(
                {
                    "gold_digest": e["_fp"]["gold_digest"],
                    "source": e["_fp"]["source"],
                    "formal_slice_digest": e["_fp"]["formal_slice_digest"],
                }
            ),
        )
    )

    # Step 3: project-grouped dev/test partition over the full frozen pool.
    dev_entries, test_entries, split_meta = partition_items_by_project(
        frozen, dev_ratio=dev_ratio, seed=seed
    )
    for entry in dev_entries:
        entry["_assigned_split"] = "dev"
    for entry in test_entries:
        entry["_assigned_split"] = "test"

    # Step 4: pick requested partition.
    if norm_split == "dev":
        pool = list(dev_entries)
    elif norm_split == "test":
        pool = list(test_entries)
    else:
        pool = sorted(
            [*dev_entries, *test_entries],
            key=lambda e: (
                e["project_group"],
                e["_fp"]["case_id"],
                e["_fp"]["target"],
                e["_fp"]["pair_key"],
            ),
        )

    # Step 5: deterministic in-partition ordering by seed.
    rng = random.Random(_deterministic_select_seed(seed, norm_split))
    rng.shuffle(pool)

    # Step 6: apply limit inside the partition.
    selected_entries = pool[:limit] if limit is not None else pool

    selected_items: list[dict[str, Any]] = []
    case_records: list[dict[str, Any]] = []
    for rank, entry in enumerate(selected_entries):
        assigned = entry["_assigned_split"]
        reasons = [f"split={assigned}", f"seed={int(seed)}", f"rank={rank}"]
        if split_meta["single_group_fallback"]:
            reasons.append("single_group_fixed_test")
        if limit is not None:
            reasons.append(f"limit={limit}")
        rec = dict(entry["_fp"])
        rec["split"] = assigned
        rec["selection_reason"] = ";".join(reasons)
        case_records.append(rec)

        item_out = dict(entry["_item"])
        item_out["_bench_case_record"] = rec
        selected_items.append(item_out)

    selection_meta = {
        "split": norm_split,
        "dev_ratio": round(float(dev_ratio), 6),
        "seed": int(seed),
        "total_frozen": len(frozen),
        "partition_count": len(pool),
        "selected_count": len(selected_items),
        "dev_count": split_meta["dev_count"],
        "test_count": split_meta["test_count"],
        "dev_groups": split_meta["dev_groups"],
        "test_groups": split_meta["test_groups"],
        "single_group_fallback": split_meta["single_group_fallback"],
        "partition_note": split_meta["note"],
        "case_records": case_records,
    }
    return selected_items, selection_meta


SHARED_CASE_BASIS_KEYS: tuple[str, ...] = (
    "canonical_source_digest",
    "case_id",
    "execution_files_digest",
    "gold_digest",
    "informal_spec_digest",
    "pair_key",
    "project_group",
    "split",
    "target",
)


def compute_cases_digest(case_records: Sequence[Mapping[str, Any]]) -> str:
    """Compute D1's order-sensitive `bench_cases_manifest` digest over shared case basis fields."""
    shared_case_basis = [
        {key: r[key] for key in SHARED_CASE_BASIS_KEYS}
        for r in case_records
    ]
    return canonical_digest(shared_case_basis, namespace="bench_cases_manifest")


def _build_mode_config_digest(
    *,
    mode: SingleBenchMode,
    flag_threshold: str,
    model_config: dict[str, Any],
    budget: dict[str, Any],
    rules_version: str,
) -> str:
    payload: dict[str, Any] = {
        "budget": budget,
        "flag_threshold": flag_threshold,
        "mode": mode,
        "protocol_version": BENCH_PROTOCOL_VERSION,
        "rules_version": rules_version,
    }
    if mode == "llm":
        payload["model_config"] = _strip_secret_fields(model_config)
    return canonical_digest(payload, namespace="bench_mode_config")


def build_bench_manifest(
    *,
    dataset: str,
    dataset_kind: Literal["seed", "mixed", "leanreviewbench"],
    source_meta: dict[str, Any],
    selection_meta: dict[str, Any],
    modes: Sequence[SingleBenchMode],
    requested_ablation: str,
    llm_preference: Literal["unspecified", "allow", "forbid"],
    prepare_only: bool,
    requested_limit: int | None,
    limit_explicit: bool,
    effective_limit: int | None,
    flag_threshold: Severity | str,
    model: str = "gpt-5.4-mini",
    judge_model: str | None = None,
    escalate_model: str | None = None,
    provider: str | None = None,
    judge_provider: str | None = None,
    base_url: str | None = None,
    samples: int = 1,
    dealias: bool = True,
    workers: int | None = None,
    requested_workers: int | None = None,
    cpu_count: int | None = None,
    timeout_s: float | None = 180.0,
    retention: str | None = None,
    allow_raw_retention: bool = False,
    toolchain: dict[str, Any] | None = None,
    git_info: dict[str, Any] | None = None,
    lockfile_info: dict[str, Any] | None = None,
    implementation_info: dict[str, Any] | None = None,
    extra_config: Mapping[str, Any] | None = None,
    extra_limitations: Sequence[str] = (),
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Build canonical `manifest.json` and ordered `cases.jsonl` records.

    All modes in `modes` share the exact same ordered `cases.jsonl` list and per-case
    `pair_key`, while each mode receives an independent `experiment_key` and per-case
    `resume_key`.
    """
    eff_retention = resolve_retention(retention, allow_raw_retention=allow_raw_retention)
    flag_val = flag_threshold.value if isinstance(flag_threshold, Severity) else str(flag_threshold).lower()
    tc = toolchain if toolchain is not None else collect_toolchain_info()
    gi = git_info if git_info is not None else collect_git_info()
    li = lockfile_info if lockfile_info is not None else collect_lockfile_info()
    impl = implementation_info if implementation_info is not None else collect_implementation_info()
    impl_identity = canonical_digest(
        {
            "commit": gi.get("commit"),
            "implementation_digest": impl.get("digest"),
            "worktree_digest": gi.get("worktree_digest"),
        },
        namespace="bench_impl_identity",
    )
    prompt_info = resolve_prompt_info()

    model_config: dict[str, Any] = _strip_secret_fields(
        {
            "base_url_host": sanitize_base_url(base_url),
            "dealias": bool(dealias),
            "escalate_model": escalate_model,
            "judge_model": judge_model,
            "judge_provider": judge_provider,
            "model": model,
            "prompt_digest": prompt_info["prompt_digest"],
            "prompt_version": prompt_info["prompt_version"],
            "provider": provider,
            "samples": int(samples),
        }
    )

    # Order-stable canonical case records (copy before mutating resume_keys).
    raw_records: list[dict[str, Any]] = [dict(r) for r in selection_meta["case_records"]]
    cases_digest = compute_cases_digest(raw_records)

    impl_verified = bool(impl.get("available") and impl.get("digest"))
    for rec in raw_records:
        rec["resume_keys"] = {}
        if not impl_verified:
            rec["reusable"] = False

    experiments: dict[str, dict[str, Any]] = {}
    extra_clean = _strip_secret_fields(extra_config) if extra_config else None
    for mode in modes:
        mode_workers = (
            int(workers)
            if workers is not None
            else resolve_mode_workers(
                dataset_kind,
                mode,
                len(raw_records),
                requested_workers=requested_workers,
                cpu_count=cpu_count,
            )
        )
        mode_budget: dict[str, Any] = {
            "samples": int(samples),
            "timeout_s": timeout_s,
            "workers": mode_workers,
        }
        if extra_clean:
            mode_budget["extra"] = extra_clean
        mode_cfg_digest = _build_mode_config_digest(
            mode=mode,
            flag_threshold=flag_val,
            model_config=model_config,
            budget=mode_budget,
            rules_version=BENCH_PROTOCOL_VERSION,
        )
        exp_key = compute_experiment_key(
            dataset=dataset,
            mode=mode,
            split=selection_meta["split"],
            dev_ratio=selection_meta["dev_ratio"],
            seed=selection_meta["seed"],
            requested_limit=requested_limit,
            effective_limit=effective_limit,
            flag_threshold=flag_val,
            toolchain_digest=tc["digest"],
            lockfile_digest=li["digest"],
            config_digest=mode_cfg_digest,
            cases_digest=cases_digest,
            implementation_digest=impl_identity,
        )
        mode_resume_keys: list[str] = []
        for rec in raw_records:
            rk = compute_resume_key(
                experiment_key=exp_key,
                pair_key=rec["pair_key"],
                execution_input_source=rec["execution_input_source"],
                execution_files_digest=rec["execution_files_digest"],
                dependency_env_digest=rec["dependency_env_digest"],
                model_slice_digest=rec["formal_slice_digest"],
                input_verified=bool(rec["input_verified"]),
            )
            rec["resume_keys"][mode] = rk
            mode_resume_keys.append(rk)
        experiments[mode] = {
            "budget": mode_budget,
            "case_resume_keys_digest": canonical_digest(mode_resume_keys, namespace="bench_resume_list"),
            "cases_digest": cases_digest,
            "config_digest": mode_cfg_digest,
            "experiment_key": exp_key,
            "mode": mode,
        }

    limitations: list[str] = []
    for src_lim in (
        tc.get("limitations", ()),
        gi.get("limitations", ()),
        li.get("limitations", ()),
        impl.get("limitations", ()),
        extra_limitations,
    ):
        for msg in src_lim:
            if msg and msg not in limitations:
                limitations.append(str(msg))
    if selection_meta.get("partition_note"):
        note = str(selection_meta["partition_note"])
        if note not in limitations:
            limitations.append(note)
    if source_meta.get("note"):
        snote = str(source_meta["note"])
        if snote not in limitations:
            limitations.append(snote)
    if eff_retention == "digest_only":
        rnote = "retention=digest_only: raw specs, formal code, prompts, and model outputs are not persisted"
        if rnote not in limitations:
            limitations.append(rnote)
    if not impl_verified:
        limitations.append("audit implementation identity unavailable; cases marked non-reusable")
    unverified_count = sum(1 for r in raw_records if not r.get("input_verified"))
    if unverified_count:
        limitations.append(
            f"{unverified_count} case(s) have unverified actual inputs and are marked non-reusable"
        )

    selection_out = {k: v for k, v in selection_meta.items() if k != "case_records"}
    selection_out["requested_limit"] = requested_limit
    selection_out["limit_explicit"] = bool(limit_explicit)
    selection_out["effective_limit"] = effective_limit

    manifest: dict[str, Any] = {
        "budget": experiments[modes[0]]["budget"] if len(modes) == 1 else None,
        "cases_digest": cases_digest,
        "cases_file": "cases.jsonl",
        "dataset": dataset,
        "dataset_kind": dataset_kind,
        "experiment_key": experiments[modes[0]]["experiment_key"] if len(modes) == 1 else None,
        "experiments": experiments,
        "flag_threshold": flag_val,
        "git": {
            "commit": gi.get("commit"),
            "dirty": gi.get("dirty"),
            "worktree_digest": gi.get("worktree_digest"),
        },
        "implementation": {
            "available": impl.get("available"),
            "digest": impl.get("digest"),
            "file_count": impl.get("file_count"),
            "identity_digest": impl_identity,
        },
        "limitations": limitations,
        "llm_preference": llm_preference,
        "lockfile": {
            "available": li.get("available"),
            "digest": li.get("digest"),
            "files": li.get("files", []),
        },
        "model_config": model_config,
        "modes": list(modes),
        "prepare_only": bool(prepare_only),
        "protocol_version": BENCH_PROTOCOL_VERSION,
        "replay_allowed": eff_retention == "replay_allowed",
        "reusable": bool(impl_verified and all(bool(r.get("reusable")) for r in raw_records)),
        "requested_ablation": requested_ablation,
        "retention": eff_retention,
        "rules_version": BENCH_PROTOCOL_VERSION,
        "schema_version": BENCH_PROTOCOL_VERSION,
        "selection": selection_out,
        "source": dict(source_meta),
        "tool_version": __version__,
        "toolchain": {
            "digest": tc["digest"],
            "lake_version": tc.get("lake_version"),
            "lean_version": tc.get("lean_version"),
            "python_version": tc.get("python_version"),
        },
    }
    return manifest, raw_records


def _atomic_write_utf8(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    try:
        tmp.write_text(content, encoding="utf-8", newline="\n")
        os.replace(tmp, path)
    finally:
        if tmp.exists():
            tmp.unlink(missing_ok=True)


def default_manifest_dir(
    dataset_kind: Literal["seed", "mixed", "leanreviewbench"],
    *,
    out_path: Path | None = None,
    sample_path: Path | None = None,
) -> Path:
    """Return an isolated default directory for `manifest.json` and `cases.jsonl`."""
    if out_path is not None:
        stem = out_path.stem or "bench"
        return out_path.parent / f"{stem}_manifest"
    if dataset_kind == "mixed" and sample_path is not None:
        return Path(".lean-faith-bench") / "mixed" / (sample_path.stem or "default")
    return Path(".lean-faith-bench") / dataset_kind / "manifest"


def _is_d1_manifest_file(path: Path, expected_dataset_kind: str | None = None) -> tuple[bool, str | None]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return False, "existing manifest.json is not a valid lean-faith benchmark manifest"
    if not isinstance(data, Mapping):
        return False, "existing manifest.json is not a JSON object"
    if (
        data.get("protocol_version") != BENCH_PROTOCOL_VERSION
        or data.get("cases_file") != "cases.jsonl"
        or data.get("dataset_kind") not in _VALID_DATASET_KINDS
        or not isinstance(data.get("experiments"), Mapping)
        or not isinstance(data.get("modes"), list)
    ):
        return False, "existing manifest.json is unrelated to lean-faith benchmark protocol v2.0"
    if expected_dataset_kind is not None and data.get("dataset_kind") != expected_dataset_kind:
        return (
            False,
            f"existing manifest.json belongs to dataset_kind={data.get('dataset_kind')!r}, "
            f"not {expected_dataset_kind!r}",
        )
    return True, None


def _is_d1_cases_file(path: Path) -> tuple[bool, str | None]:
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return False, "existing cases.jsonl is not readable UTF-8 text"
    for idx, line in enumerate(text.splitlines(), start=1):
        if not line.strip():
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            return False, f"existing cases.jsonl line {idx} is not valid JSON"
        if not isinstance(obj, Mapping) or "pair_key" not in obj or "case_id" not in obj:
            return False, f"existing cases.jsonl line {idx} is not a lean-faith case record"
    return True, None


def preflight_manifest_targets(
    manifest_dir: Path,
    *,
    out_path: Path | None = None,
    source_paths: Sequence[Path] = (),
    dataset_kind: str | None = None,
) -> tuple[Path, Path]:
    """Verify manifest/cases targets do not conflict with inputs, `--out`, or unrelated files."""
    m_dir = manifest_dir.resolve()
    if m_dir.exists() and not m_dir.is_dir():
        raise ValueError(f"manifest_dir is an existing file, not a directory: {manifest_dir}")

    manifest_path = m_dir / "manifest.json"
    cases_path = m_dir / "cases.jsonl"

    protected_files: list[tuple[str, Path]] = []
    if out_path is not None:
        protected_files.append(("--out", out_path.resolve()))
    for sp in source_paths:
        sp_res = sp.resolve()
        if sp_res.is_dir():
            protected_files.append(("source directory manifest", (sp_res / "manifest.json").resolve()))
            protected_files.append(("source directory cases", (sp_res / "cases.jsonl").resolve()))
        else:
            protected_files.append(("sample source", sp_res))

    if out_path is not None:
        out_res = out_path.resolve()
        for label, prot in protected_files:
            if label != "--out" and out_res == prot:
                raise ValueError(f"Conflict: --out ({out_path}) would overwrite {label} ({prot}).")

    for target_label, target_path in (("manifest.json", manifest_path), ("cases.jsonl", cases_path)):
        t_res = target_path.resolve()
        for prot_label, prot in protected_files:
            if t_res == prot:
                raise ValueError(
                    f"Conflict: {target_label} ({target_path}) collides with {prot_label} ({prot})."
                )

    if manifest_path.exists():
        if not manifest_path.is_file():
            raise ValueError(f"Refusing to overwrite non-file path: {manifest_path}")
        ok, reason = _is_d1_manifest_file(manifest_path, expected_dataset_kind=dataset_kind)
        if not ok:
            raise ValueError(f"Refusing to overwrite {manifest_path}: {reason}")

    if cases_path.exists():
        if not cases_path.is_file():
            raise ValueError(f"Refusing to overwrite non-file path: {cases_path}")
        if not manifest_path.exists():
            raise ValueError(
                f"Refusing to overwrite existing unrelated cases.jsonl without a D1 manifest.json: {cases_path}"
            )
        ok, reason = _is_d1_cases_file(cases_path)
        if not ok:
            raise ValueError(f"Refusing to overwrite {cases_path}: {reason}")

    return manifest_path, cases_path


def write_bench_manifest(
    manifest_dir: Path,
    manifest: dict[str, Any],
    case_records: Sequence[Mapping[str, Any]],
    *,
    out_path: Path | None = None,
    source_paths: Sequence[Path] = (),
) -> tuple[Path, Path]:
    """Atomically write canonical UTF-8 `manifest.json` and `cases.jsonl` after preflight checks."""
    manifest_path, cases_path = preflight_manifest_targets(
        manifest_dir,
        out_path=out_path,
        source_paths=source_paths,
        dataset_kind=str(manifest.get("dataset_kind") or "") or None,
    )

    manifest_text = canonical_json(manifest) + "\n"
    cases_text = (
        "\n".join(canonical_json(dict(rec)) for rec in case_records) + "\n"
        if case_records
        else ""
    )
    _atomic_write_utf8(manifest_path, manifest_text)
    _atomic_write_utf8(cases_path, cases_text)
    return manifest_path, cases_path


def read_mode_budget(manifest: Mapping[str, Any], mode: SingleBenchMode) -> dict[str, Any]:
    """Read per-mode execution budget from `manifest['experiments'][mode]['budget']`.

    In multi-mode manifests top-level `manifest['budget']` is intentionally `None`.
    """
    experiments = manifest.get("experiments")
    if isinstance(experiments, Mapping):
        exp = experiments.get(mode)
        if isinstance(exp, Mapping) and isinstance(exp.get("budget"), Mapping):
            return dict(exp["budget"])
    raise ValueError(f"Manifest is missing experiments[{mode!r}].budget.")


def read_bench_manifest(manifest_dir: Path) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Load and validate canonical `manifest.json` and ordered `cases.jsonl`."""
    manifest_path = manifest_dir / "manifest.json"
    cases_path = manifest_dir / "cases.jsonl"
    ok_m, reason_m = _is_d1_manifest_file(manifest_path)
    if not ok_m:
        raise ValueError(f"Invalid manifest {manifest_path}: {reason_m}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    ok_c, reason_c = _is_d1_cases_file(cases_path)
    if not ok_c:
        raise ValueError(f"Invalid cases file {cases_path}: {reason_c}")
    cases: list[dict[str, Any]] = []
    for line in cases_path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            cases.append(json.loads(line))
    return manifest, cases


def verify_case_reusability(
    case_record: Mapping[str, Any],
    raw_item: Mapping[str, Any],
    *,
    mode: SingleBenchMode,
    experiment_key: str,
    base_dir: Path | None = None,
    formal_slice: str | None = None,
    informal_slice: str | None = None,
    toolchain_digest: str | None = None,
    expected_experiment_key: str | None = None,
    expected_impl_identity: str | None = None,
    current_impl_identity: str | None = None,
) -> tuple[bool, list[str], dict[str, Any]]:
    """Re-verify real inputs, dependencies, implementation identity, and mode key before reuse."""
    reasons: list[str] = []
    fresh_fp = fingerprint_case_inputs(
        raw_item,
        base_dir=base_dir,
        formal_slice=formal_slice,
        informal_slice=informal_slice,
        toolchain_digest=toolchain_digest,
    )
    if not bool(case_record.get("input_verified", False)):
        reasons.append("frozen_input_unverified")
    if not bool(case_record.get("reusable", False)):
        reasons.append("frozen_case_non_reusable")
    if not bool(fresh_fp.get("input_verified", False)):
        reasons.append("live_input_unverified")
    if not bool(fresh_fp.get("reusable", False)):
        reasons.append("live_case_non_reusable")
    if expected_experiment_key is not None and experiment_key != expected_experiment_key:
        reasons.append("experiment_key_mismatch")
    if (
        expected_impl_identity is not None
        and current_impl_identity is not None
        and expected_impl_identity != current_impl_identity
    ):
        reasons.append("implementation_identity_changed")
    for field_name in (
        "execution_files_digest",
        "dependency_env_digest",
        "canonical_source_digest",
        "pair_key",
    ):
        if case_record.get(field_name) and fresh_fp.get(field_name) != case_record.get(field_name):
            reasons.append(f"input_drift:{field_name}")
    resume_keys = case_record.get("resume_keys") or {}
    frozen_rk = resume_keys.get(mode) if isinstance(resume_keys, Mapping) else None
    if not frozen_rk:
        reasons.append(f"missing_resume_key:{mode}")
    else:
        fresh_rk = compute_resume_key(
            experiment_key=experiment_key,
            pair_key=str(fresh_fp["pair_key"]),
            execution_input_source=str(fresh_fp["execution_input_source"]),
            execution_files_digest=str(fresh_fp["execution_files_digest"]),
            dependency_env_digest=str(fresh_fp["dependency_env_digest"]),
            model_slice_digest=str(fresh_fp["formal_slice_digest"]),
            input_verified=bool(fresh_fp["input_verified"]),
        )
        if fresh_rk != frozen_rk:
            reasons.append("resume_key_drift")
    return (len(reasons) == 0), reasons, fresh_fp
