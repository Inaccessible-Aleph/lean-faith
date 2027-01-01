"""Cross-platform Lean 4 / Lake subprocess runner (Windows & Linux safe).

Automatically compiles `Extract.lean` once per `(lean_version, source_hash)` into a
cached native executable via `lake build` (`supportInterpreter = true`), delivering
~4-5x faster extraction compared to `lean --run`, with transparent fallback.
"""

from __future__ import annotations

import atexit
import contextlib
import hashlib
import hmac
import json
import os
import queue
import re
import secrets
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from contextvars import ContextVar
from dataclasses import dataclass, field
from functools import lru_cache
from importlib import resources
from pathlib import Path

from lean_faith.ir import ProbeOutput

_LAKEFILE_TEMPLATE = """name = "lean_faith_probe"
defaultTargets = ["extract"]

[[lean_exe]]
name = "extract"
root = "Extract"
supportInterpreter = true
"""


@dataclass
class LeanExecResult:
    returncode: int
    stdout: str
    stderr: str
    elapsed_ms: int
    timed_out: bool = False


def find_lake_root(start_path: Path) -> Path | None:
    """Walk upward from start_path to locate a Lake project root, if any."""
    cur = start_path.resolve()
    if cur.is_file():
        cur = cur.parent
    for candidate in [cur, *cur.parents]:
        if (candidate / "lakefile.toml").exists() or (candidate / "lakefile.lean").exists():
            return candidate
    return None


def get_extract_script_path() -> Path:
    """Resolve the bundled Extract.lean script path reliably (editable or installed wheel)."""
    pkg_probe = resources.files("lean_faith").joinpath("lean_probe/Extract.lean")
    return Path(str(pkg_probe)).resolve()


@lru_cache(maxsize=16)
def _get_lean_version_and_prefix(cwd_str: str = "") -> tuple[str, str]:
    lean_exe = shutil.which("lean")
    if not lean_exe:
        return ("unknown", "")
    run_cwd = cwd_str or None
    v_proc = subprocess.run(
        [lean_exe, "--version"],
        cwd=run_cwd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=30,
    )
    p_proc = subprocess.run(
        [lean_exe, "--print-prefix"],
        cwd=run_cwd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=30,
    )
    return (v_proc.stdout.strip(), p_proc.stdout.strip())


def _read_lean_toolchain(lake_root: Path | None) -> str:
    if lake_root is None:
        return ""
    cur = lake_root.resolve()
    for candidate in [cur, *cur.parents]:
        tc = candidate / "lean-toolchain"
        if tc.is_file():
            try:
                return tc.read_text(encoding="utf-8", errors="replace").strip()
            except OSError:
                return ""
    return ""


_NATIVE_CRASH_EXIT_CODES = frozenset(
    {3221225785, -1073741511, 3221225781, -1073741515, 3221225477, -1073741819, 127}
)


_SECRET_ENV_SUBSTRINGS = (
    "SECRET",
    "TOKEN",
    "PASSWORD",
    "PASSWD",
    "API_KEY",
    "APIKEY",
    "PRIVATE_KEY",
    "CREDENTIAL",
    "AUTH_HEADER",
)
_SECRET_ENV_SUFFIXES = (
    "_KEY",
    "_SECRET",
    "_TOKEN",
    "_PASSWORD",
    "_PASSWD",
    "_PAT",
    "_APIKEY",
    "_CREDENTIAL",
    "_CREDENTIALS",
)
_SAFE_ENV_ALLOWLIST = frozenset({
    "LEAN_PATH",
    "LEAN_SYSROOT",
    "ELAN_HOME",
    "PATH",
    "PATHEXT",
    "HOME",
    "USERPROFILE",
    "PYTHONUTF8",
    "LEAN_FAITH_CACHE_DIR",
    "LEAN_FAITH_NO_NATIVE_PROBE",
})


def _is_sensitive_env_var(name: str) -> bool:
    up = name.upper()
    if up in _SAFE_ENV_ALLOWLIST:
        return False
    if any(sub in up for sub in _SECRET_ENV_SUBSTRINGS):
        return True
    return any(up.endswith(suf) for suf in _SECRET_ENV_SUFFIXES)


_PROJECT_PATH: ContextVar[Path | None] = ContextVar("lean_project_path", default=None)


@contextlib.contextmanager
def isolated_lean_path(path: Path):
    """Scope imported modules to this evaluation, without changing process globals."""
    token = _PROJECT_PATH.set(path)
    try:
        yield
    finally:
        _PROJECT_PATH.reset(token)


def _base_env(cwd: Path | None = None) -> dict[str, str]:
    """Build a secret-scrubbed environment for untrusted Lean / Lake / Extract subprocesses.

    Lean elaboration is Turing-complete (`#eval`, macros, `initialize`); stripping API keys,
    tokens, and credentials from child Lean environments prevents untrusted PR code from
    exfiltrating CI or LLM secrets even when `--llm` is enabled in the parent process.
    """
    env = {k: v for k, v in os.environ.items() if not _is_sensitive_env_var(k)}
    env["PYTHONUTF8"] = "1"
    if (project := _PROJECT_PATH.get()) is not None:
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(project), env.get("LEAN_PATH"))))
    cwd_str = str(cwd.resolve()) if cwd is not None and cwd.exists() else ""
    _, prefix = _get_lean_version_and_prefix(cwd_str)
    if prefix:
        lean_bin = str(Path(prefix) / "bin")
        existing = env.get("PATH", "")
        if lean_bin not in existing:
            env["PATH"] = f"{lean_bin}{os.pathsep}{existing}"
    return env


def strip_lean_comments_and_strings_mask(source: str) -> list[bool]:
    """Return per-character mask where True means `source[i]` is executable code (outside strings/comments)."""
    n = len(source)
    mask = [True] * n
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    in_char = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if in_line_comment:
            mask[i] = False
            if ch == "\n":
                in_line_comment = False
            i += 1
            continue
        if block_depth > 0:
            mask[i] = False
            if ch == "/" and nxt == "-":
                mask[i + 1] = False
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                mask[i + 1] = False
                block_depth -= 1
                i += 2
                continue
            i += 1
            continue
        if in_string:
            mask[i] = False
            if ch == "\\" and i + 1 < n:
                mask[i + 1] = False
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if in_char:
            mask[i] = False
            if ch == "\\" and i + 1 < n:
                mask[i + 1] = False
                i += 2
                continue
            if ch == "'":
                in_char = False
            i += 1
            continue
        if ch == "-" and nxt == "-":
            mask[i] = False
            mask[i + 1] = False
            in_line_comment = True
            i += 2
            continue
        if ch == "/" and nxt == "-":
            mask[i] = False
            mask[i + 1] = False
            block_depth = 1
            i += 2
            continue
        if ch == '"':
            mask[i] = False
            in_string = True
            i += 1
            continue
        if ch == "'" and nxt and (
            (nxt == "\\" and i + 3 < n and source[i + 3] == "'")
            or (nxt != "'" and i + 2 < n and source[i + 2] == "'")
        ):
            mask[i] = False
            in_char = True
            i += 1
            continue
        i += 1
    return mask


_SKIP_KERNEL_TC_RE = re.compile(r"\b(set_option\s+debug\.skipKernelTC\s+)true\b")
_EVAL_ONLY_CMD_RE = re.compile(r"^(\s*)(?:#eval!|#eval)\b")
_BLOCKED_META_CMD_RE = re.compile(
    r"^(\s*)(?:(?:local|scoped|private|protected)\s+)*"
    r"(?:#eval!|#eval|run_cmd|run_meta|run_elab|initialize|builtin_initialize|elab_rules|elab)\b"
)
_RUN_TAC_RE = re.compile(r"\brun_tac\b")


def sanitize_lean_source_for_probe(source: str, allow_meta_exec: bool = False) -> str:
    """Neutralize `#eval`, `#eval!`, `run_cmd`, `run_meta`, `run_elab`, `run_tac`, `initialize`,
    `elab`, and `set_option debug.skipKernelTC true` in inlined probe context.

    When `allow_meta_exec=True` (trusted BASE config opt-in), preserves `elab`/`initialize`
    definitions while still stripping `#eval`/`#eval!` and blocking `debug.skipKernelTC true`.
    Preserves line count so Lean error line-span mapping stays accurate, and ignores
    occurrences inside Lean string literals or comments.
    """
    if source.startswith("\ufeff"):
        source = source[1:]
    mask = strip_lean_comments_and_strings_mask(source)
    cmd_re = _EVAL_ONLY_CMD_RE if allow_meta_exec else _BLOCKED_META_CMD_RE
    lines = source.splitlines(keepends=True)
    out_lines: list[str] = []
    offset = 0
    stripping_meta_indent: int | None = None

    for line in lines:
        line_len = len(line)
        line_mask = mask[offset : offset + line_len]
        offset += line_len
        eol = "\r\n" if line.endswith("\r\n") else ("\n" if line.endswith("\n") else "")
        body = line[: -len(eol)] if eol else line

        if stripping_meta_indent is not None:
            stripped = body.strip()
            indent = len(body) - len(body.lstrip(" \t"))
            if not stripped:
                out_lines.append("-- [lean-faith: meta-exec stripped]" + eol)
                continue
            if indent > stripping_meta_indent:
                out_lines.append("-- [lean-faith: meta-exec stripped]" + eol)
                continue
            stripping_meta_indent = None

        m_meta = cmd_re.match(body)
        if m_meta:
            col = len(m_meta.group(1))
            if col < len(line_mask) and line_mask[col]:
                stripping_meta_indent = col
                out_lines.append("-- [lean-faith: meta-exec stripped]" + eol)
                continue

        # Neutralize `set_option debug.skipKernelTC true` outside strings/comments
        def _repl_skip(m: re.Match[str], lmask: list[bool] = line_mask) -> str:
            pos = m.start()
            if pos < len(lmask) and lmask[pos]:
                return m.group(1) + "false"
            return m.group(0)

        sanitized_body = _SKIP_KERNEL_TC_RE.sub(_repl_skip, body)

        # Neutralize inline `run_tac` outside strings/comments (unless trusted BASE opt-in)
        if not allow_meta_exec:
            m_rt = _RUN_TAC_RE.search(sanitized_body)
            if m_rt and m_rt.start() < len(line_mask) and line_mask[m_rt.start()]:
                sanitized_body = sanitized_body[: m_rt.start()] + "sorry -- [lean-faith: run_tac stripped]"

        out_lines.append(sanitized_body + eol)

    return "".join(out_lines)


def _probe_cache_root() -> Path:
    override = os.environ.get("LEAN_FAITH_CACHE_DIR")
    if override:
        return Path(override).resolve()
    # Prefer a persistent per-user cache so `extract` is built once per machine instead of
    # rebuilding inside every working directory / `tmp_path` test directory.
    try:
        user_cache = (Path.home() / ".cache" / "lean-faith").resolve()
        user_cache.mkdir(parents=True, exist_ok=True)
        return user_cache
    except OSError:
        return Path(".lean-faith-cache").resolve()


_EXTRACT_BIN_LOCK = threading.Lock()
_EXTRACT_BIN_CACHE: dict[tuple[str, str], Path | None] = {}


def _build_tool_env(cwd_str: str = "") -> dict[str, str]:
    """Environment for compiling lean-faith's own trusted bundled Extract.lean via `lake build`."""
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    _, prefix = _get_lean_version_and_prefix(cwd_str)
    if prefix:
        lean_bin = str(Path(prefix) / "bin")
        existing = env.get("PATH", "")
        if lean_bin not in existing:
            env["PATH"] = f"{lean_bin}{os.pathsep}{existing}"
    return env


def ensure_extract_binary(lake_root: Path | None = None, timeout_s: float = 180.0) -> Path | None:
    """Build and cache native `extract` executable once per (toolchain, lean_version, Extract.lean hash).

    Propagates the target project's `lean-toolchain` into the cached probe directory so
    cross-toolchain Lake projects compile and link against their exact matching Lean runtime DLLs.
    Returns the executable path on success, or None to fall back to `lean --run`.
    """
    if os.environ.get("LEAN_FAITH_NO_NATIVE_PROBE") == "1":
        return None
    if shutil.which("lake") is None:
        return None

    extract_src = get_extract_script_path()
    src_bytes = extract_src.read_bytes()
    cwd_str = str(lake_root.resolve()) if lake_root is not None and lake_root.exists() else ""
    tc_text = _read_lean_toolchain(lake_root)
    lean_ver, _ = _get_lean_version_and_prefix(cwd_str)
    key = hashlib.sha256(
        tc_text.encode("utf-8") + b"\0" + lean_ver.encode("utf-8") + b"\0" + src_bytes
    ).hexdigest()[:12]
    cache_root = _probe_cache_root()
    cache_key = (str(cache_root), key)

    with _EXTRACT_BIN_LOCK:
        if cache_key in _EXTRACT_BIN_CACHE:
            cached = _EXTRACT_BIN_CACHE[cache_key]
            if cached is None or cached.exists():
                return cached

        probe_dir = cache_root / f"probe2-{key}"
        exe_name = "extract.exe" if os.name == "nt" else "extract"
        exe_path = probe_dir / ".lake" / "build" / "bin" / exe_name
        if exe_path.exists():
            _EXTRACT_BIN_CACHE[cache_key] = exe_path
            return exe_path

        try:
            probe_dir.mkdir(parents=True, exist_ok=True)
            (probe_dir / "Extract.lean").write_bytes(src_bytes)
            (probe_dir / "lakefile.toml").write_text(_LAKEFILE_TEMPLATE, encoding="utf-8")
            tc_file = probe_dir / "lean-toolchain"
            if tc_text:
                tc_file.write_text(tc_text + "\n", encoding="utf-8")
            elif tc_file.exists():
                with contextlib.suppress(OSError):
                    tc_file.unlink()
            proc = subprocess.run(
                ["lake", "build"],
                cwd=str(probe_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout_s,
                env=_build_tool_env(str(probe_dir)),
            )
            if proc.returncode == 0 and exe_path.exists():
                _EXTRACT_BIN_CACHE[cache_key] = exe_path
                return exe_path
            err_tail = (proc.stderr or proc.stdout or "").strip()[-400:]
            print(
                f"[lean-faith] Warning: native Extract.lean build failed (exit {proc.returncode}); "
                f"falling back to `lean --run` ({err_tail})",
                file=sys.stderr,
            )
        except Exception as exc:
            print(
                f"[lean-faith] Warning: native Extract.lean build failed ({exc}); "
                "falling back to `lean --run`",
                file=sys.stderr,
            )
        _EXTRACT_BIN_CACHE[cache_key] = None
        return None


def _build_lean_cmd(lake_root: Path | None, lean_args: list[str]) -> list[str]:
    if lake_root is not None and shutil.which("lake"):
        return ["lake", "env", "lean", *lean_args]
    lean_exe = shutil.which("lean")
    if lean_exe is None:
        raise FileNotFoundError(
            "Lean 4 (`lean`) was not found on PATH. Install elan/Lean 4 first."
        )
    return [lean_exe, *lean_args]


def _run_subprocess(
    cmd: list[str],
    cwd: Path,
    timeout_s: float,
    extra_env: dict[str, str] | None = None,
) -> LeanExecResult:
    t0 = time.perf_counter()
    env = _base_env(cwd=cwd)
    if extra_env:
        env.update(extra_env)
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
            env=env,
        )
        elapsed = int((time.perf_counter() - t0) * 1000)
        return LeanExecResult(
            returncode=proc.returncode,
            stdout=proc.stdout,
            stderr=proc.stderr,
            elapsed_ms=elapsed,
            timed_out=False,
        )
    except subprocess.TimeoutExpired as exc:
        elapsed = int((time.perf_counter() - t0) * 1000)
        stdout = (
            exc.stdout.decode("utf-8", errors="replace")
            if isinstance(exc.stdout, bytes)
            else (exc.stdout or "")
        )
        stderr = (
            exc.stderr.decode("utf-8", errors="replace")
            if isinstance(exc.stderr, bytes)
            else (exc.stderr or "")
        )
        return LeanExecResult(
            returncode=124,
            stdout=stdout,
            stderr=stderr + f"\n[lean-faith] Timed out after {timeout_s}s",
            elapsed_ms=elapsed,
            timed_out=True,
        )


def run_lean_command(
    lean_args: list[str],
    cwd: Path,
    lake_root: Path | None = None,
    timeout_s: float = 60.0,
    extra_lean_path: Path | None = None,
) -> LeanExecResult:
    """Run Lean or `lake env lean` with strict UTF-8 decoding and timeout enforcement."""
    cmd = _build_lean_cmd(lake_root, lean_args)
    run_cwd = lake_root if lake_root is not None else cwd
    extra_env: dict[str, str] | None = None
    if extra_lean_path is not None:
        existing_lp = _base_env(cwd=run_cwd).get("LEAN_PATH", "")
        new_lp = (
            f"{extra_lean_path}{os.pathsep}{existing_lp}"
            if existing_lp
            else str(extra_lean_path)
        )
        extra_env = {"LEAN_PATH": new_lp}
    return _run_subprocess(cmd, cwd=run_cwd, timeout_s=timeout_s, extra_env=extra_env)


def _run_extract_probe(
    probe_args: list[str],
    cwd: Path,
    lake_root: Path | None,
    timeout_s: float,
) -> LeanExecResult:
    exe = ensure_extract_binary(lake_root=lake_root)
    run_cwd = lake_root if lake_root is not None else cwd
    if exe is not None:
        if lake_root is not None and shutil.which("lake"):
            cmd = ["lake", "env", str(exe), *probe_args]
        else:
            cmd = [str(exe), *probe_args]
        res = _run_subprocess(cmd, cwd=run_cwd, timeout_s=timeout_s)
        if not res.timed_out and _extract_json_payload(res.stdout) is None and (
            res.returncode in _NATIVE_CRASH_EXIT_CODES
            or (res.returncode != 0 and not res.stdout.strip())
        ):
            extract_script = get_extract_script_path()
            return run_lean_command(
                ["--run", str(extract_script), *probe_args],
                cwd=cwd,
                lake_root=lake_root,
                timeout_s=timeout_s,
            )
        return res

    extract_script = get_extract_script_path()
    return run_lean_command(
        ["--run", str(extract_script), *probe_args],
        cwd=cwd,
        lake_root=lake_root,
        timeout_s=timeout_s,
    )


def _extract_json_payload(stdout: str) -> dict | None:
    """Find the last JSON object emitted by Extract.lean (tolerant of compiler warnings)."""
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    for ln in reversed(lines):
        if ln.startswith("{") and ln.endswith("}"):
            try:
                data = json.loads(ln)
                if isinstance(data, dict) and "schemaVersion" in data:
                    return data
            except json.JSONDecodeError:
                continue
    return None


def resolve_compiled_module_name(file_path: Path, lake_root: Path | None) -> str | None:
    """If `file_path` belongs to a Lake project with a compiled `.olean`, return its module name."""
    if lake_root is None:
        return None
    try:
        rel = file_path.resolve().relative_to(lake_root.resolve())
    except ValueError:
        return None
    if rel.suffix != ".lean":
        return None
    mod_parts = list(rel.with_suffix("").parts)
    if not mod_parts:
        return None
    # Check standard Lake 4/5 olean locations: .lake/build/lib/lean/<Mod>.olean or .lake/build/lib/<Mod>.olean
    # Guard against stale `.olean` files when the user edited the `.lean` file without running `lake build`!
    try:
        src_mtime = file_path.resolve().stat().st_mtime
    except OSError:
        src_mtime = 0.0
    for sub in ("lib/lean", "lib"):
        olean = lake_root / ".lake" / "build" / sub / Path(*mod_parts).with_suffix(".olean")
        if olean.exists():
            try:
                if olean.stat().st_mtime >= src_mtime:
                    return ".".join(mod_parts)
            except OSError:
                continue
    return None


@lru_cache(maxsize=16)
def is_plausible_available(lake_root_str: str | None) -> bool:
    """Detect whether `Plausible` (`leanprover-community/plausible`) is available in the environment."""
    if not lake_root_str:
        return False
    lake_root = Path(lake_root_str)
    # Fast manifest check first (avoids spawning Lean on projects without Plausible/Mathlib)
    manifest = lake_root / "lake-manifest.json"
    if manifest.is_file():
        try:
            text = manifest.read_text(encoding="utf-8", errors="replace").lower()
            if '"plausible"' in text:
                return True
        except OSError:
            pass
    # Also check compiled Plausible.olean directly
    for candidate in (
        lake_root / ".lake" / "packages" / "plausible" / ".lake" / "build" / "lib" / "lean" / "Plausible.olean",
        lake_root / ".lake" / "packages" / "plausible" / ".lake" / "build" / "lib" / "Plausible.olean",
    ):
        if candidate.exists():
            return True
    return False


def file_cache_key(file_path: Path) -> str:
    """Return a content-addressed key `(path|mtime_ns|size|sha256)` for in-RAM worker `fileEnvCache`."""
    resolved = file_path.resolve()
    try:
        raw = resolved.read_bytes()
        st = resolved.stat()
        digest = hashlib.sha256(raw).hexdigest()
        return f"{resolved}|{st.st_mtime_ns}|{st.st_size}|{digest}"
    except OSError:
        return ""


_FRAME_PREFIX = "__LF_FRAME__:"
_MAX_STRAY_STDOUT_LINES = 512


def _parse_authenticated_frame(
    line: str,
    expected_token: str,
    expected_req_id: str,
) -> tuple[str, dict | None]:
    """Parse and authenticate a worker protocol frame.

    Returns:
      - `("ok", dict)` on exact token + req_id + UTF-8 byte-length match
      - `("stray", None)` for non-frame lines (e.g. raw stdout noise)
      - `("corrupt", None)` for forged/mismatched/truncated `__LF_FRAME__:` lines (fail closed!)
    """
    s = line.strip()
    if not s:
        return "stray", None
    if not s.startswith(_FRAME_PREFIX):
        return "stray", None
    rest = s[len(_FRAME_PREFIX) :]
    parts = rest.split(":", 3)
    if len(parts) != 4:
        return "corrupt", None
    tok, rid, len_str, body = parts
    if not expected_token or not hmac.compare_digest(tok, expected_token):
        return "corrupt", None
    if rid != expected_req_id:
        return "corrupt", None
    try:
        expected_len = int(len_str)
    except ValueError:
        return "corrupt", None
    if len(body.encode("utf-8")) != expected_len:
        return "corrupt", None
    try:
        data = json.loads(body)
    except json.JSONDecodeError:
        return "corrupt", None
    if not isinstance(data, dict):
        return "corrupt", None
    return "ok", data


def _wrap_worker_sandbox_cmd(cmd: list[str], cwd: Path) -> list[str]:
    """Optionally wrap worker command in OS-level bubblewrap (`bwrap`) isolation on Linux.

    Enabled when `LEAN_FAITH_SANDBOX=bwrap` and `bwrap` is available on PATH: mounts root
    read-only, isolates `/tmp` as private tmpfs, unshares network (`--unshare-net`), and
    binds `--die-with-parent`.
    """
    mode = os.environ.get("LEAN_FAITH_SANDBOX", "").strip().lower()
    if mode != "bwrap" or sys.platform != "linux":
        return cmd
    bwrap = shutil.which("bwrap")
    if not bwrap:
        return cmd
    return [
        bwrap,
        "--ro-bind",
        "/",
        "/",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--tmpfs",
        "/tmp",
        "--unshare-net",
        "--die-with-parent",
        "--chdir",
        str(cwd),
        "--",
        *cmd,
    ]


def _attach_win32_kill_on_close_job(pid: int) -> int | None:
    """Attach a Win32 Job Object (`KILL_ON_JOB_CLOSE`) to a child process on Windows."""
    if sys.platform != "win32":
        return None
    try:
        import ctypes
        from ctypes import wintypes

        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        job = kernel32.CreateJobObjectW(None, None)
        if not job:
            return None

        class _BasicLimit(ctypes.Structure):
            _fields_ = [
                ("PerProcessUserTimeLimit", ctypes.c_int64),
                ("PerJobUserTimeLimit", ctypes.c_int64),
                ("LimitFlags", wintypes.DWORD),
                ("MinimumWorkingSetSize", ctypes.c_size_t),
                ("MaximumWorkingSetSize", ctypes.c_size_t),
                ("ActiveProcessLimit", wintypes.DWORD),
                ("Affinity", ctypes.c_size_t),
                ("PriorityClass", wintypes.DWORD),
                ("SchedulingClass", wintypes.DWORD),
            ]

        class _IOCounters(ctypes.Structure):
            _fields_ = [(f"f{i}", ctypes.c_uint64) for i in range(6)]

        class _ExtLimit(ctypes.Structure):
            _fields_ = [
                ("BasicLimitInformation", _BasicLimit),
                ("IoInfo", _IOCounters),
                ("ProcessMemoryLimit", ctypes.c_size_t),
                ("JobMemoryLimit", ctypes.c_size_t),
                ("PeakProcessMemoryUsed", ctypes.c_size_t),
                ("PeakJobMemoryUsed", ctypes.c_size_t),
            ]

        info = _ExtLimit()
        info.BasicLimitInformation.LimitFlags = 0x2000  # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        ok = kernel32.SetInformationJobObject(job, 9, ctypes.byref(info), ctypes.sizeof(info))
        if not ok:
            kernel32.CloseHandle(job)
            return None

        proc_handle = kernel32.OpenProcess(0x1F0FFF, False, pid)
        if not proc_handle:
            kernel32.CloseHandle(job)
            return None
        try:
            assigned = kernel32.AssignProcessToJobObject(job, proc_handle)
        finally:
            kernel32.CloseHandle(proc_handle)
        if not assigned:
            kernel32.CloseHandle(job)
            return None
        return int(job)
    except Exception:
        return None


def _close_win32_handle(handle: int | None) -> None:
    if handle is None or sys.platform != "win32":
        return
    with contextlib.suppress(Exception):
        import ctypes

        ctypes.WinDLL("kernel32", use_last_error=True).CloseHandle(handle)


class _PersistentLeanWorker:
    """Thread-safe, timeout-enforced persistent `Extract.lean --mode worker` subprocess.

    Keeps Lean's `Init` environment and up to 32 elaborated `fileEnv`s in RAM across calls,
    eliminating repeated OS process spawn + `.olean` loading + file re-elaboration.
    Security isolation:
      - Runs with `_base_env()` (all API keys / tokens / secrets scrubbed).
      - Uses an unguessable 256-bit per-session token (passed via stdin `hello`, never argv/env)
        + 128-bit per-request `id` + UTF-8 byte-length verified `__LF_FRAME__:` envelope.
      - Untrusted Lean elaboration executes under `IO.withStdout stderr` and null `stdin`.
      - On timeout, protocol spoofing/corruption, or crash, kills the worker immediately.
    """

    def __init__(self, lake_root: Path | None) -> None:
        self.lake_root = lake_root.resolve() if lake_root is not None else None
        self._lock = threading.Lock()
        self._busy = False
        self._proc: subprocess.Popen[str] | None = None
        self._q: queue.Queue[str | None] = queue.Queue()
        self._reader: threading.Thread | None = None
        self._session_token: str = ""
        self._win_job: int | None = None
        self._use_native: bool = True

    def _build_cmd(self, allow_native: bool = True) -> tuple[list[str], bool]:
        if allow_native and self._use_native:
            exe = ensure_extract_binary(lake_root=self.lake_root)
            if exe is not None:
                if self.lake_root is not None and shutil.which("lake"):
                    return ["lake", "env", str(exe), "--mode", "worker"], True
                return [str(exe), "--mode", "worker"], True
        extract_script = get_extract_script_path()
        return _build_lean_cmd(self.lake_root, ["--run", str(extract_script), "--mode", "worker"]), False

    def _send_and_recv_locked(
        self,
        payload: dict,
        timeout_s: float,
    ) -> tuple[dict | None, bool, bool]:
        """Send one request with a fresh `id` and wait for an authenticated matching frame.

        Returns `(response_dict | None, timed_out, saw_stray_stdout)`.
        """
        assert self._proc is not None and self._proc.stdin is not None
        req_id = secrets.token_hex(16)
        wire = {**payload, "id": req_id}
        try:
            self._proc.stdin.write(json.dumps(wire, separators=(",", ":")) + "\n")
            self._proc.stdin.flush()
        except Exception:
            self._kill_locked()
            return None, False, False

        deadline = time.monotonic() + max(0.2, timeout_s)
        stray_count = 0
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0:
                self._kill_locked()
                return None, True, stray_count > 0
            try:
                line = self._q.get(timeout=rem)
            except queue.Empty:
                self._kill_locked()
                return None, True, stray_count > 0
            if line is None:
                self._kill_locked()
                return None, False, stray_count > 0
            if not line.strip():
                continue
            status, data = _parse_authenticated_frame(line, self._session_token, req_id)
            if status == "ok" and data is not None:
                return data, False, stray_count > 0
            if status == "corrupt":
                # Forged frame, mismatched req_id, or corrupted length -> fail closed & kill worker!
                self._kill_locked()
                return None, False, True
            stray_count += 1
            if stray_count > _MAX_STRAY_STDOUT_LINES:
                self._kill_locked()
                return None, False, True

    def _start_locked(self) -> bool:
        if self._proc is not None and self._proc.poll() is None and self._session_token:
            return True
        for attempt_native in (True, False):
            if attempt_native and not self._use_native:
                continue
            self._kill_locked()
            cmd, used_native = self._build_cmd(allow_native=attempt_native)
            cwd = self.lake_root if self.lake_root is not None else Path(".").resolve()
            cmd = _wrap_worker_sandbox_cmd(cmd, cwd)
            popen_kwargs: dict[str, object] = {
                "cwd": str(cwd),
                "stdin": subprocess.PIPE,
                "stdout": subprocess.PIPE,
                "stderr": subprocess.DEVNULL,
                "text": True,
                "encoding": "utf-8",
                "errors": "replace",
                "bufsize": 1,
                "env": _base_env(cwd=cwd),
            }
            if os.name != "nt":
                popen_kwargs["start_new_session"] = True
            try:
                proc = subprocess.Popen(cmd, **popen_kwargs)  # type: ignore[arg-type]
            except Exception:
                if used_native:
                    self._use_native = False
                    continue
                return False
            if sys.platform == "win32":
                self._win_job = _attach_win32_kill_on_close_job(proc.pid)

            q: queue.Queue[str | None] = queue.Queue()

            def _read_loop(pipe, out_q: queue.Queue[str | None]) -> None:
                try:
                    for line in pipe:
                        out_q.put(line)
                except Exception:
                    pass
                finally:
                    out_q.put(None)

            t = threading.Thread(target=_read_loop, args=(proc.stdout, q), daemon=True)
            t.start()
            self._proc = proc
            self._q = q
            self._reader = t
            self._session_token = secrets.token_hex(32)

            # Authenticated session handshake (token never appears in argv, env, or Lean Environment)
            resp, timed_out, _ = self._send_and_recv_locked(
                {"op": "hello", "token": self._session_token},
                timeout_s=30.0,
            )
            if not timed_out and resp is not None and resp.get("ok"):
                return True
            self._kill_locked()
            if used_native:
                # Native binary failed startup (e.g. DLL mismatch 0xC0000139) -> fallback to `lean --run`
                self._use_native = False
                continue
            return False
        return False

    def _kill_locked(self) -> None:
        proc = self._proc
        self._proc = None
        self._session_token = ""
        win_job = self._win_job
        self._win_job = None
        if proc is not None:
            with contextlib.suppress(Exception):
                if proc.stdin is not None:
                    proc.stdin.close()
            if os.name != "nt":
                with contextlib.suppress(Exception):
                    os.killpg(proc.pid, signal.SIGKILL)
            with contextlib.suppress(Exception):
                proc.kill()
            with contextlib.suppress(Exception):
                proc.wait(timeout=3.0)
        _close_win32_handle(win_job)

    def shutdown(self) -> None:
        with self._lock:
            proc = self._proc
            if proc is not None and proc.poll() is None and proc.stdin is not None:
                with contextlib.suppress(Exception):
                    proc.stdin.write('{"op":"quit","id":"quit"}\n')
                    proc.stdin.flush()
                    proc.wait(timeout=1.0)
            self._kill_locked()

    def request(self, payload: dict, timeout_s: float) -> tuple[dict | None, int, bool]:
        """Send one authenticated JSONL request and return `(response_dict | None, elapsed_ms, timed_out)`."""
        with self._lock:
            t0 = time.perf_counter()
            if not self._start_locked():
                return None, int((time.perf_counter() - t0) * 1000), False
            data, timed_out, saw_stray = self._send_and_recv_locked(payload, timeout_s=timeout_s)
            if saw_stray:
                # Recycle worker if untrusted code wrote raw bytes directly to OS fd 1
                self._kill_locked()
            return data, int((time.perf_counter() - t0) * 1000), timed_out


_WORKERS_LOCK = threading.Lock()
_WORKER_POOLS: dict[str, list[_PersistentLeanWorker]] = {}
_FILE_AFFINITY: dict[str, _PersistentLeanWorker] = {}
_MAX_WORKERS_PER_ROOT = max(1, min(3, os.cpu_count() or 1))


def worker_enabled() -> bool:
    return _PROJECT_PATH.get() is None and os.environ.get("LEAN_FAITH_NO_WORKER") != "1"


def _record_file_affinity(file_keys: list[str], worker: _PersistentLeanWorker) -> None:
    if not file_keys:
        return
    with _WORKERS_LOCK:
        if len(_FILE_AFFINITY) > 256:
            _FILE_AFFINITY.clear()
        for fk in file_keys:
            if fk:
                _FILE_AFFINITY[fk] = worker


@contextlib.contextmanager
def _checkout_worker(lake_root: Path | None, affinity_key: str | None = None):
    """Check out a persistent worker for `lake_root` (with fileEnvCache affinity routing).

    When `affinity_key` matches a worker whose in-RAM `fileEnvCache` already holds that file's
    elaborated `Environment`, routes directly to that worker (~10ms warm hit!) instead of
    spawning cold sibling workers that would have to reload `Init.olean` and re-elaborate.
    """
    key = str(lake_root.resolve()) if lake_root is not None else "__standalone__"
    worker: _PersistentLeanWorker | None = None
    owned_busy = False
    with _WORKERS_LOCK:
        pool = _WORKER_POOLS.setdefault(key, [])
        if affinity_key:
            aff = _FILE_AFFINITY.get(affinity_key)
            if aff is not None and aff in pool:
                worker = aff
                if not aff._busy:
                    aff._busy = True
                    owned_busy = True
        if worker is None:
            for cand in pool:
                if not cand._busy:
                    cand._busy = True
                    worker = cand
                    owned_busy = True
                    break
        if worker is None and len(pool) < _MAX_WORKERS_PER_ROOT:
            worker = _PersistentLeanWorker(lake_root)
            worker._busy = True
            pool.append(worker)
            owned_busy = True
        if worker is None:
            worker = pool[0]
            pool.append(pool.pop(0))
            owned_busy = False
    try:
        yield worker
    finally:
        if owned_busy:
            with _WORKERS_LOCK:
                worker._busy = False


def _shutdown_all_workers() -> None:
    with _WORKERS_LOCK:
        workers = [w for pool in _WORKER_POOLS.values() for w in pool]
        _WORKER_POOLS.clear()
        _FILE_AFFINITY.clear()
    for w in workers:
        w.shutdown()


atexit.register(_shutdown_all_workers)


def run_probe_on_file_env(
    file_path: Path,
    probe_code: str,
    lake_root: Path | None = None,
    timeout_s: float = 15.0,
    allow_meta_exec: bool = False,
) -> LeanExecResult | None:
    """Execute a Layer 2 probe chunk directly on the worker's cached in-RAM `fileEnv`.

    Returns `LeanExecResult` on worker execution (including timeout), or `None` if worker mode
    is disabled or unavailable (caller falls back to `run_lean_snippet`).
    """
    if not worker_enabled():
        return None
    target = file_path.resolve()
    fkey = file_cache_key(target)
    if not fkey:
        return None
    aff_key = f"{fkey}|meta={1 if allow_meta_exec else 0}"
    with _checkout_worker(lake_root, affinity_key=aff_key) as w:
        resp, elapsed_ms, timed_out = w.request(
            {
                "op": "probe",
                "file": str(target),
                "fileKey": fkey,
                "code": probe_code,
                "allowMetaExec": bool(allow_meta_exec),
            },
            timeout_s=timeout_s,
        )
        if not timed_out and resp is not None and "returncode" in resp:
            _record_file_affinity([aff_key], w)
    if timed_out:
        return LeanExecResult(
            returncode=124,
            stdout="",
            stderr=f"[lean-faith] Timed out after {timeout_s}s",
            elapsed_ms=elapsed_ms,
            timed_out=True,
        )
    if resp is None or "returncode" not in resp:
        return None
    return LeanExecResult(
        returncode=int(resp.get("returncode", 1)),
        stdout=str(resp.get("stdout", "")),
        stderr=str(resp.get("stderr", "")),
        elapsed_ms=elapsed_ms,
        timed_out=False,
    )


def extract_file_ir(
    file_path: Path,
    decl_name: str | None = None,
    extra_stdlib: list[str] | None = None,
    timeout_s: float = 90.0,
    allow_meta_exec: bool = False,
    lake_root: Path | None = None,
) -> ProbeOutput:
    """Run Layer 0 Extract.lean in live `file` mode (via persistent worker when enabled)."""
    target = file_path.resolve()
    eff_lake_root = lake_root.resolve() if lake_root is not None else find_lake_root(target)

    if worker_enabled():
        fkey = file_cache_key(target)
        aff_key = f"{fkey}|meta={1 if allow_meta_exec else 0}"
        payload_req: dict[str, object] = {
            "op": "extract",
            "file": str(target),
            "fileKey": fkey,
            "allowMetaExec": bool(allow_meta_exec),
        }
        if decl_name:
            payload_req["decl"] = decl_name
        if extra_stdlib:
            payload_req["extraStdlib"] = list(extra_stdlib)
        with _checkout_worker(eff_lake_root, affinity_key=aff_key) as w:
            resp, _ms, timed_out = w.request(payload_req, timeout_s=timeout_s)
            if not timed_out and resp is not None and "schemaVersion" in resp:
                if resp.get("kernelTCBypass") or resp.get("metaExecBlocked"):
                    # Immediately recycle worker after any security violation (zero cross-file taint)
                    w.shutdown()
                else:
                    _record_file_affinity([aff_key], w)
        if timed_out:
            return ProbeOutput(
                mode="file",
                target=str(target),
                ok=False,
                error=f"Extract.lean timed out after {timeout_s}s",
            )
        if resp is not None and "schemaVersion" in resp:
            return ProbeOutput.model_validate(resp)

    args = ["--mode", "file", "--file", str(target)]
    if decl_name:
        args.extend(["--decl", decl_name])
    if extra_stdlib:
        args.extend(["--extra-stdlib", ",".join(extra_stdlib)])
    if allow_meta_exec:
        args.append("--allow-meta-exec")

    res = _run_extract_probe(args, cwd=target.parent, lake_root=eff_lake_root, timeout_s=timeout_s)
    payload = _extract_json_payload(res.stdout)
    if payload is None:
        return ProbeOutput(
            mode="file",
            target=str(target),
            ok=False,
            error=(
                f"Extract.lean failed (exit {res.returncode}): "
                f"{(res.stderr or res.stdout).strip()[:1200]}"
            ),
        )
    return ProbeOutput.model_validate(payload)


def _extract_batch_chunk(
    chunk: list[Path],
    lake_root: Path | None,
    decl_name: str | None,
    extra_stdlib: list[str] | None,
    timeout_s: float,
    allow_meta_exec: bool = False,
) -> dict[Path, ProbeOutput]:
    """Run Extract.lean batch extraction (via persistent worker, reusing Init & populating fileEnvCache)."""
    if worker_enabled():
        fkeys = [file_cache_key(p) for p in chunk]
        aff_keys = [f"{fk}|meta={1 if allow_meta_exec else 0}" for fk in fkeys]
        req: dict[str, object] = {
            "op": "batch",
            "files": [{"file": str(p), "fileKey": fk} for p, fk in zip(chunk, fkeys, strict=True)],
            "allowMetaExec": bool(allow_meta_exec),
        }
        if decl_name:
            req["decl"] = decl_name
        if extra_stdlib:
            req["extraStdlib"] = list(extra_stdlib)
        with _checkout_worker(lake_root) as w:
            resp, _ms, timed_out = w.request(req, timeout_s=timeout_s)
            if not timed_out and resp is not None and isinstance(resp.get("files"), list):
                any_taint = any(
                    isinstance(it, dict) and (it.get("kernelTCBypass") or it.get("metaExecBlocked"))
                    for it in resp["files"]
                )
                if any_taint:
                    w.shutdown()
                else:
                    _record_file_affinity(aff_keys, w)
        if not timed_out and resp is not None and isinstance(resp.get("files"), list):
            by_target: dict[Path, ProbeOutput] = {}
            for item in resp["files"]:
                po = ProbeOutput.model_validate(item)
                by_target[Path(po.target).resolve()] = po
            if all(p in by_target for p in chunk):
                return {p: by_target[p] for p in chunk}

    args = ["--mode", "batch"]
    for p in chunk:
        args.extend(["--file", str(p)])
    if decl_name:
        args.extend(["--decl", decl_name])
    if extra_stdlib:
        args.extend(["--extra-stdlib", ",".join(extra_stdlib)])
    if allow_meta_exec:
        args.append("--allow-meta-exec")

    res = _run_extract_probe(args, cwd=chunk[0].parent, lake_root=lake_root, timeout_s=timeout_s)
    payload = _extract_json_payload(res.stdout)
    if payload is not None and isinstance(payload.get("files"), list):
        by_target = {}
        for item in payload["files"]:
            po = ProbeOutput.model_validate(item)
            by_target[Path(po.target).resolve()] = po
        if all(p in by_target for p in chunk):
            return {p: by_target[p] for p in chunk}

    # Transparent fallback to individual extraction if a batch chunk failed or timed out
    return {
        p: extract_file_ir(
            p,
            decl_name=decl_name,
            extra_stdlib=extra_stdlib,
            timeout_s=timeout_s,
            allow_meta_exec=allow_meta_exec,
            lake_root=lake_root,
        )
        for p in chunk
    }


def extract_files_batch(
    file_paths: list[Path],
    decl_name: str | None = None,
    extra_stdlib: list[str] | None = None,
    timeout_s: float = 180.0,
    max_workers: int | None = None,
    allow_meta_exec: bool = False,
    lake_root: Path | None = None,
) -> dict[Path, ProbeOutput]:
    """Extract IR across many files using header-env-cached `--mode batch` chunks.

    Groups files by Lake root (or uses explicit `lake_root` override, e.g. for temporary
    git-diff BASE snapshots) and runs 1 `--mode batch` process per chunk so `Init`/import
    environments (and `lean --run` compilation if native build is unavailable) are loaded ONCE
    per chunk instead of once per file. On 1-core CPUs, runs in a single batch process with
    zero process thrashing.
    """
    from concurrent.futures import ThreadPoolExecutor

    if not file_paths:
        return {}
    resolved = [p.resolve() for p in file_paths]
    explicit_lr = lake_root.resolve() if lake_root is not None else None
    if len(resolved) == 1:
        p = resolved[0]
        return {
            p: extract_file_ir(
                p,
                decl_name=decl_name,
                extra_stdlib=extra_stdlib,
                timeout_s=timeout_s,
                allow_meta_exec=allow_meta_exec,
                lake_root=explicit_lr,
            )
        }

    cpu_n = max(1, os.cpu_count() or 1)
    effective_workers = max_workers if max_workers is not None else min(4, cpu_n)
    effective_workers = max(1, effective_workers)

    # Group by Lake root so each batch chunk shares the same LEAN_PATH / `lake env`
    groups: dict[Path | None, list[Path]] = {}
    for p in resolved:
        lr = explicit_lr if explicit_lr is not None else find_lake_root(p)
        groups.setdefault(lr, []).append(p)

    chunk_jobs: list[tuple[list[Path], Path | None]] = []
    for lr, grp in groups.items():
        # Pre-warm native executable for each distinct Lake root toolchain (memoized even on failure)
        exe = ensure_extract_binary(lake_root=lr)
        # For Lake projects (e.g. Mathlib where each file takes 25-60s), shard across workers
        # starting at 2+ files so multi-file PRs don't blow a single chunk timeout serially.
        # For standalone stdlib files (0.3s each), keep <= 48 files in 1 worker chunk for max Init reuse.
        if lr is not None and exe is not None and effective_workers > 1 and len(grp) >= 2:
            max_shards = min(effective_workers, _MAX_WORKERS_PER_ROOT, len(grp))
            chunk_sz = (len(grp) + max_shards - 1) // max_shards
            for i in range(0, len(grp), chunk_sz):
                chunk_jobs.append((grp[i : i + chunk_sz], lr))
        elif (worker_enabled() and len(grp) <= 48) or exe is None or effective_workers <= 1 or len(grp) <= 10:
            chunk_jobs.append((grp, lr))
        else:
            max_shards = min(effective_workers, _MAX_WORKERS_PER_ROOT) if worker_enabled() else effective_workers
            n_chunks = min(max_shards, max(1, (len(grp) + 47) // 48 if worker_enabled() else len(grp) // 8))
            chunk_sz = (len(grp) + n_chunks - 1) // n_chunks
            for i in range(0, len(grp), chunk_sz):
                chunk_jobs.append((grp[i : i + chunk_sz], lr))

    out: dict[Path, ProbeOutput] = {}
    if len(chunk_jobs) <= 1:
        for ch, lr in chunk_jobs:
            ch_timeout = max(timeout_s, 90.0 * len(ch)) if lr is not None else timeout_s
            out.update(
                _extract_batch_chunk(
                    ch, lr, decl_name, extra_stdlib, ch_timeout, allow_meta_exec=allow_meta_exec
                )
            )
        return out

    with ThreadPoolExecutor(max_workers=min(len(chunk_jobs), effective_workers)) as pool:
        futures = [
            pool.submit(
                _extract_batch_chunk,
                ch,
                lr,
                decl_name,
                extra_stdlib,
                max(timeout_s, 90.0 * len(ch)) if lr is not None else timeout_s,
                allow_meta_exec,
            )
            for ch, lr in chunk_jobs
        ]
        for fut in futures:
            out.update(fut.result())
    return out


def extract_olean_ir(
    module_name: str,
    project_dir: Path,
    decl_name: str | None = None,
    timeout_s: float = 90.0,
) -> ProbeOutput:
    """Run Layer 0 Extract.lean in fast `.olean` mode (via `Lean.importModules`)."""
    lake_root = find_lake_root(project_dir) or project_dir.resolve()
    args = ["--mode", "olean", "--module", module_name]
    if decl_name:
        args.extend(["--decl", decl_name])

    res = _run_extract_probe(args, cwd=lake_root, lake_root=lake_root, timeout_s=timeout_s)
    payload = _extract_json_payload(res.stdout)
    if payload is None:
        return ProbeOutput(
            mode="olean",
            target=module_name,
            ok=False,
            error=(
                f"Extract.lean olean mode failed (exit {res.returncode}): "
                f"{(res.stderr or res.stdout).strip()[:1200]}"
            ),
        )
    return ProbeOutput.model_validate(payload)


def compile_temp_olean(
    file_path: Path,
    lake_root: Path | None = None,
    timeout_s: float = 60.0,
) -> tuple[Path, str] | None:
    """Pre-compile a standalone `.lean` file once into a temporary `.olean` for multi-chunk reuse.

    Returns `(temp_dir, module_name)` on success (caller MUST remove `temp_dir`), or `None`
    to fall back to inline context concatenation. Only used when no Lake `.olean` exists.
    """
    if lake_root is not None:
        return None
    mod_name = "_LeanFaithCtx"
    tmp_dir = Path(tempfile.mkdtemp(prefix="lean_faith_olean_"))
    try:
        src_path = tmp_dir / f"{mod_name}.lean"
        olean_path = tmp_dir / f"{mod_name}.olean"
        raw_src = file_path.read_text(encoding="utf-8", errors="replace")
        src_path.write_text(
            sanitize_lean_source_for_probe(raw_src),
            encoding="utf-8",
        )
        res = run_lean_command(
            ["-R", str(tmp_dir), "-o", str(olean_path), str(src_path)],
            cwd=tmp_dir,
            lake_root=None,
            timeout_s=timeout_s,
        )
        if res.returncode == 0 and not res.timed_out and olean_path.exists():
            return tmp_dir, mod_name
    except Exception:
        pass
    shutil.rmtree(tmp_dir, ignore_errors=True)
    return None


def run_lean_snippet(
    code: str,
    cwd: Path,
    lake_root: Path | None = None,
    timeout_s: float = 15.0,
    extra_lean_path: Path | None = None,
    probe_file: Path | None = None,
    allow_meta_exec: bool = False,
) -> LeanExecResult:
    """Compile a temporary Lean 4 snippet (via persistent worker with cached Init/fileEnv when possible)."""
    if extra_lean_path is None and worker_enabled():
        if probe_file is not None:
            res = run_probe_on_file_env(
                probe_file,
                code,
                lake_root=lake_root,
                timeout_s=timeout_s,
                allow_meta_exec=allow_meta_exec,
            )
            if res is not None:
                return res
        else:
            with _checkout_worker(lake_root) as w:
                resp, elapsed_ms, timed_out = w.request(
                    {"op": "snippet", "code": code, "allowMetaExec": bool(allow_meta_exec)},
                    timeout_s=timeout_s,
                )
            if timed_out:
                return LeanExecResult(
                    returncode=124,
                    stdout="",
                    stderr=f"[lean-faith] Timed out after {timeout_s}s",
                    elapsed_ms=elapsed_ms,
                    timed_out=True,
                )
            if resp is not None and "returncode" in resp:
                return LeanExecResult(
                    returncode=int(resp.get("returncode", 1)),
                    stdout=str(resp.get("stdout", "")),
                    stderr=str(resp.get("stderr", "")),
                    elapsed_ms=elapsed_ms,
                    timed_out=False,
                )

    tmp_path: Path | None = None
    try:
        full_code = code
        if probe_file is not None and probe_file.is_file():
            raw_ctx = probe_file.read_text(encoding="utf-8", errors="replace")
            full_code = (
                sanitize_lean_source_for_probe(raw_ctx, allow_meta_exec=allow_meta_exec).rstrip()
                + "\n\n"
                + code
            )
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".lean",
            prefix="lean_faith_probe_",
            encoding="utf-8",
            delete=False,
        ) as fh:
            fh.write(full_code)
            tmp_path = Path(fh.name)
        return run_lean_command(
            [str(tmp_path)],
            cwd=cwd,
            lake_root=lake_root,
            timeout_s=timeout_s,
            extra_lean_path=extra_lean_path,
        )
    finally:
        if tmp_path is not None and tmp_path.exists():
            with contextlib.suppress(OSError):
                tmp_path.unlink()


@dataclass
class VerifyNegationResult:
    ok: bool
    status: str  # "verified" | "rejected" | "incomplete" | "error"
    reason_code: str = ""
    detail: str = ""
    lean_version: str = ""
    target_full_name: str = ""
    target_universes: list[str] = field(default_factory=list)
    candidate_name: str = ""
    candidate_universes: list[str] = field(default_factory=list)
    target_type_pretty: str = ""
    goal_pretty: str = ""
    candidate_type_pretty: str = ""
    target_type_raw: str = ""
    goal_type_raw: str = ""
    candidate_type_raw: str = ""
    imports: list[str] = field(default_factory=list)
    axioms: list[str] | None = None
    axioms_complete: bool = False
    defeq: bool = False
    closed: bool = False
    acyclic: bool = False
    replay_ok: bool = False
    uses_forbidden_decl: bool = False
    has_skip_kernel_tc: bool = False
    meta_exec_blocked: list[str] = field(default_factory=list)
    tcb_signals: list[str] = field(default_factory=list)
    target_deps: list[str] = field(default_factory=list)
    candidate_deps: list[str] = field(default_factory=list)
    witness_check_status: str = ""
    witness_check_detail: str = ""
    loaded_source_digest: str = ""
    loaded_source_len: int = 0
    execution_source: str = "live"
    elapsed_ms: int = 0
    timed_out: bool = False
    cache_hit: bool = False
    stdout: str = ""
    stderr: str = ""


_REQUIRED_VERIFY_BOOL_FIELDS = (
    "ok",
    "defeq",
    "closed",
    "acyclic",
    "axiomsComplete",
    "replayOk",
    "usesForbiddenDecl",
    "hasSkipKernelTC",
)


def _extract_verify_json_payload(stdout: str) -> dict | None:
    """Find the last JSON object emitted by Extract.lean verify-negation mode."""
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    for ln in reversed(lines):
        if ln.startswith("{") and ln.endswith("}"):
            try:
                data = json.loads(ln)
                if isinstance(data, dict) and "status" in data and "ok" in data:
                    return data
            except json.JSONDecodeError:
                continue
    return None


def _is_str_list(value: object) -> bool:
    return isinstance(value, list) and all(isinstance(x, str) for x in value)


def _parse_verify_negation_payload(
    payload: dict,
    *,
    execution_source: str,
    elapsed_ms: int,
) -> VerifyNegationResult:
    """Strictly parse and validate a verify_negation response (fail closed on corrupt readback)."""
    status = payload.get("status")
    if status not in ("verified", "rejected", "incomplete", "error"):
        return VerifyNegationResult(
            ok=False,
            status="incomplete",
            reason_code="readback_corrupt",
            detail=f"Invalid verify_negation status: {status!r}",
            execution_source=execution_source,
            elapsed_ms=elapsed_ms,
        )

    for key in _REQUIRED_VERIFY_BOOL_FIELDS:
        if key not in payload or not isinstance(payload.get(key), bool):
            return VerifyNegationResult(
                ok=False,
                status="incomplete",
                reason_code="readback_corrupt",
                detail=f"Missing or non-boolean verify_negation field: {key!r}",
                lean_version=str(payload.get("leanVersion") or ""),
                target_full_name=str(payload.get("targetFullName") or ""),
                execution_source=execution_source,
                elapsed_ms=elapsed_ms,
            )

    raw_axioms = payload.get("axioms")
    if not _is_str_list(raw_axioms):
        return VerifyNegationResult(
            ok=False,
            status="incomplete",
            reason_code="axiom_readback_missing",
            detail="Missing or invalid axioms list in verify_negation response.",
            lean_version=str(payload.get("leanVersion") or ""),
            target_full_name=str(payload.get("targetFullName") or ""),
            execution_source=execution_source,
            elapsed_ms=elapsed_ms,
        )

    for list_key in ("targetUniverses", "candidateUniverses", "imports", "metaExecBlocked", "tcbSignals", "targetDeps", "candidateDeps"):
        val = payload.get(list_key)
        if val is not None and not _is_str_list(val):
            return VerifyNegationResult(
                ok=False,
                status="incomplete",
                reason_code="readback_corrupt",
                detail=f"Invalid list field in verify_negation response: {list_key!r}",
                lean_version=str(payload.get("leanVersion") or ""),
                target_full_name=str(payload.get("targetFullName") or ""),
                execution_source=execution_source,
                elapsed_ms=elapsed_ms,
            )

    return VerifyNegationResult(
        ok=payload["ok"],
        status=status,
        reason_code=str(payload.get("reasonCode") or ""),
        detail=str(payload.get("detail") or ""),
        lean_version=str(payload.get("leanVersion") or ""),
        target_full_name=str(payload.get("targetFullName") or ""),
        target_universes=list(payload.get("targetUniverses") or []),
        candidate_name=str(payload.get("candidateName") or ""),
        candidate_universes=list(payload.get("candidateUniverses") or []),
        target_type_pretty=str(payload.get("targetTypePretty") or ""),
        goal_pretty=str(payload.get("goalPretty") or ""),
        candidate_type_pretty=str(payload.get("candidateTypePretty") or ""),
        target_type_raw=str(payload.get("targetTypeRaw") or ""),
        goal_type_raw=str(payload.get("goalTypeRaw") or ""),
        candidate_type_raw=str(payload.get("candidateTypeRaw") or ""),
        imports=list(payload.get("imports") or []),
        axioms=list(raw_axioms),
        axioms_complete=payload["axiomsComplete"],
        defeq=payload["defeq"],
        closed=payload["closed"],
        acyclic=payload["acyclic"],
        replay_ok=payload["replayOk"],
        uses_forbidden_decl=payload["usesForbiddenDecl"],
        has_skip_kernel_tc=payload["hasSkipKernelTC"],
        meta_exec_blocked=list(payload.get("metaExecBlocked") or []),
        tcb_signals=list(payload.get("tcbSignals") or []),
        target_deps=list(payload.get("targetDeps") or []),
        candidate_deps=list(payload.get("candidateDeps") or []),
        witness_check_status=str(payload.get("witnessCheckStatus") or ""),
        witness_check_detail=str(payload.get("witnessCheckDetail") or ""),
        loaded_source_digest=str(payload.get("loadedSourceDigest") or ""),
        loaded_source_len=(
            payload["loadedSourceLen"]
            if isinstance(payload.get("loadedSourceLen"), int)
            and not isinstance(payload.get("loadedSourceLen"), bool)
            else 0
        ),
        execution_source=execution_source,
        elapsed_ms=elapsed_ms,
        timed_out=False,
        cache_hit=bool(payload.get("cacheHit", False)),
        stdout=str(payload.get("stdout") or ""),
        stderr=str(payload.get("stderr") or ""),
    )


def _verify_loaded_source_receipt(
    parsed: VerifyNegationResult,
    expected_digest: str,
    expected_len: int,
) -> VerifyNegationResult:
    if parsed.loaded_source_digest != expected_digest or parsed.loaded_source_len != expected_len:
        return VerifyNegationResult(
            ok=False,
            status="incomplete",
            reason_code="loaded_source_mismatch",
            detail=(
                f"Lean loaded source receipt mismatch: got digest={parsed.loaded_source_digest!r} "
                f"len={parsed.loaded_source_len}, expected digest={expected_digest!r} len={expected_len}."
            ),
            lean_version=parsed.lean_version,
            target_full_name=parsed.target_full_name,
            execution_source=parsed.execution_source,
            elapsed_ms=parsed.elapsed_ms,
            cache_hit=parsed.cache_hit,
        )
    return parsed


def verify_negation_in_lean(
    file_path: Path,
    target_name: str,
    code: str,
    *,
    candidate_name: str | None = None,
    witness_check_name: str | None = None,
    lake_root: Path | None = None,
    timeout_s: float = 15.0,
    allow_meta_exec: bool = False,
    use_worker: bool | None = None,
    source_bytes: bytes | None = None,
    expected_source_digest: str | None = None,
) -> VerifyNegationResult:
    """Verify a candidate negation proof directly against the target declaration in Extract.lean.

    Both persistent worker mode (`op="verify_negation"`) and non-worker subprocess fallback
    (`--mode verify-negation --request <json>`) elaborate the exact immutable `sourceContent`
    bytes, key worker caches by full SHA-256 digest, and verify the echoed loaded-source receipt.
    """
    target = file_path.resolve()
    eff_lake_root = lake_root.resolve() if lake_root is not None else find_lake_root(target)
    eff_use_worker = worker_enabled() if use_worker is None else use_worker

    try:
        raw_bytes = source_bytes if source_bytes is not None else target.read_bytes()
    except OSError as exc:
        return VerifyNegationResult(
            ok=False,
            status="incomplete",
            reason_code="source_read_error",
            detail=f"Could not read source file bytes: {exc}",
            execution_source="live" if eff_use_worker else "fallback",
        )
    loaded_digest = "sha256:" + hashlib.sha256(raw_bytes).hexdigest()
    loaded_len = len(raw_bytes)
    if expected_source_digest is not None and loaded_digest != expected_source_digest:
        return VerifyNegationResult(
            ok=False,
            status="incomplete",
            reason_code="source_snapshot_mismatch",
            detail=(
                f"Source bytes digest {loaded_digest!r} does not match expected "
                f"snapshot digest {expected_source_digest!r}."
            ),
            execution_source="live" if eff_use_worker else "fallback",
        )
    try:
        source_content = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        return VerifyNegationResult(
            ok=False,
            status="incomplete",
            reason_code="source_decode_error",
            detail=f"Source file is not valid UTF-8: {exc}",
            execution_source="live" if eff_use_worker else "fallback",
        )

    req_body: dict[str, object] = {
        "file": str(target),
        "target": target_name,
        "code": code,
        "allowMetaExec": bool(allow_meta_exec),
        "sourceContent": source_content,
        "expectedSourceDigest": loaded_digest,
    }
    if candidate_name:
        req_body["candidateName"] = candidate_name
    if witness_check_name:
        req_body["witnessCheckName"] = witness_check_name

    if eff_use_worker:
        fkey = f"{target}|{loaded_digest}"
        aff_key = f"{fkey}|meta={1 if allow_meta_exec else 0}"
        wire_req = {"op": "verify_negation", "fileKey": fkey, **req_body}
        with _checkout_worker(eff_lake_root, affinity_key=aff_key) as w:
            resp, elapsed_ms, timed_out = w.request(wire_req, timeout_s=timeout_s)
            if not timed_out and resp is not None and "status" in resp:
                if resp.get("hasSkipKernelTC") or resp.get("metaExecBlocked"):
                    w.shutdown()
                elif (
                    resp.get("loadedSourceDigest") == loaded_digest
                    and resp.get("loadedSourceLen") == loaded_len
                ):
                    _record_file_affinity([aff_key], w)
        if timed_out:
            return VerifyNegationResult(
                ok=False,
                status="incomplete",
                reason_code="timeout",
                detail=f"verify_negation timed out after {timeout_s}s",
                execution_source="live",
                elapsed_ms=elapsed_ms,
                timed_out=True,
            )
        if resp is not None and "status" in resp:
            parsed = _parse_verify_negation_payload(
                resp,
                execution_source="live",
                elapsed_ms=elapsed_ms,
            )
            return _verify_loaded_source_receipt(parsed, loaded_digest, loaded_len)
        # Worker unavailable / crashed / corrupt frame -> fall through to subprocess fallback.

    req_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".json",
            prefix="lean_faith_verify_",
            encoding="utf-8",
            delete=False,
        ) as fh:
            json.dump(req_body, fh, ensure_ascii=False)
            req_path = Path(fh.name)
        res = _run_extract_probe(
            ["--mode", "verify-negation", "--request", str(req_path)],
            cwd=target.parent,
            lake_root=eff_lake_root,
            timeout_s=timeout_s,
        )
    finally:
        if req_path is not None and req_path.exists():
            with contextlib.suppress(OSError):
                req_path.unlink()

    if res.timed_out:
        return VerifyNegationResult(
            ok=False,
            status="incomplete",
            reason_code="timeout",
            detail=f"verify_negation timed out after {timeout_s}s",
            execution_source="fallback",
            elapsed_ms=res.elapsed_ms,
            timed_out=True,
            stdout=res.stdout,
            stderr=res.stderr,
        )
    payload = _extract_verify_json_payload(res.stdout)
    if payload is None:
        excerpt = (res.stderr or res.stdout).strip()[:600]
        return VerifyNegationResult(
            ok=False,
            status="incomplete",
            reason_code="readback_corrupt",
            detail=f"verify_negation produced no valid JSON payload (exit {res.returncode}): {excerpt}",
            execution_source="fallback",
            elapsed_ms=res.elapsed_ms,
            stdout=res.stdout,
            stderr=res.stderr,
        )
    parsed = _parse_verify_negation_payload(
        payload,
        execution_source="fallback",
        elapsed_ms=res.elapsed_ms,
    )
    return _verify_loaded_source_receipt(parsed, loaded_digest, loaded_len)
