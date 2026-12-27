"""Cross-platform Lean 4 / Lake subprocess runner (Windows & Linux safe).

Automatically compiles `Extract.lean` once per `(lean_version, source_hash)` into a
cached native executable via `lake build` (`supportInterpreter = true`), delivering
~4-5x faster extraction compared to `lean --run`, with transparent fallback.
"""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass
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


@lru_cache(maxsize=4)
def _get_lean_version_and_prefix() -> tuple[str, str]:
    lean_exe = shutil.which("lean")
    if not lean_exe:
        return ("unknown", "")
    v_proc = subprocess.run(
        [lean_exe, "--version"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=30,
    )
    p_proc = subprocess.run(
        [lean_exe, "--print-prefix"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=30,
    )
    return (v_proc.stdout.strip(), p_proc.stdout.strip())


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


def _base_env() -> dict[str, str]:
    """Build a secret-scrubbed environment for untrusted Lean / Lake / Extract subprocesses.

    Lean elaboration is Turing-complete (`#eval`, macros, `initialize`); stripping API keys,
    tokens, and credentials from child Lean environments prevents untrusted PR code from
    exfiltrating CI or LLM secrets even when `--llm` is enabled in the parent process.
    """
    env = {k: v for k, v in os.environ.items() if not _is_sensitive_env_var(k)}
    env["PYTHONUTF8"] = "1"
    _, prefix = _get_lean_version_and_prefix()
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
_EVAL_CMD_RE = re.compile(r"^(\s*)#eval\b")


def sanitize_lean_source_for_probe(source: str) -> str:
    """Neutralize `#eval` blocks and `set_option debug.skipKernelTC true` in inlined probe context.

    Preserves line count so Lean error line-span mapping stays accurate, and ignores
    occurrences inside Lean string literals or comments.
    """
    mask = strip_lean_comments_and_strings_mask(source)
    lines = source.splitlines(keepends=True)
    out_lines: list[str] = []
    offset = 0
    stripping_eval_indent: int | None = None

    for line in lines:
        line_len = len(line)
        line_mask = mask[offset : offset + line_len]
        offset += line_len
        eol = "\r\n" if line.endswith("\r\n") else ("\n" if line.endswith("\n") else "")
        body = line[: -len(eol)] if eol else line

        if stripping_eval_indent is not None:
            stripped = body.strip()
            indent = len(body) - len(body.lstrip(" \t"))
            if not stripped:
                out_lines.append("-- [lean-faith: #eval stripped]" + eol)
                continue
            if indent > stripping_eval_indent:
                out_lines.append("-- [lean-faith: #eval stripped]" + eol)
                continue
            stripping_eval_indent = None

        m_eval = _EVAL_CMD_RE.match(body)
        if m_eval:
            col = len(m_eval.group(1))
            if col < len(line_mask) and line_mask[col]:
                stripping_eval_indent = col
                out_lines.append("-- [lean-faith: #eval stripped]" + eol)
                continue

        # Neutralize `set_option debug.skipKernelTC true` outside strings/comments
        def _repl_skip(m: re.Match[str], lmask: list[bool] = line_mask) -> str:
            pos = m.start()
            if pos < len(lmask) and lmask[pos]:
                return m.group(1) + "false"
            return m.group(0)

        sanitized_body = _SKIP_KERNEL_TC_RE.sub(_repl_skip, body)
        out_lines.append(sanitized_body + eol)

    return "".join(out_lines)


def _probe_cache_root() -> Path:
    override = os.environ.get("LEAN_FAITH_CACHE_DIR")
    if override:
        return Path(override).resolve()
    return Path(".lean-faith-cache").resolve()


def ensure_extract_binary(timeout_s: float = 120.0) -> Path | None:
    """Build and cache native `extract` executable once per (lean_version, Extract.lean hash).

    Returns the executable path on success, or None to fall back to `lean --run`.
    """
    if os.environ.get("LEAN_FAITH_NO_NATIVE_PROBE") == "1":
        return None
    if shutil.which("lake") is None:
        return None

    extract_src = get_extract_script_path()
    src_bytes = extract_src.read_bytes()
    lean_ver, _ = _get_lean_version_and_prefix()
    key = hashlib.sha256(lean_ver.encode("utf-8") + b"\0" + src_bytes).hexdigest()[:12]

    probe_dir = _probe_cache_root() / f"probe-{key}"
    exe_name = "extract.exe" if os.name == "nt" else "extract"
    exe_path = probe_dir / ".lake" / "build" / "bin" / exe_name
    if exe_path.exists():
        return exe_path

    try:
        probe_dir.mkdir(parents=True, exist_ok=True)
        (probe_dir / "Extract.lean").write_bytes(src_bytes)
        (probe_dir / "lakefile.toml").write_text(_LAKEFILE_TEMPLATE, encoding="utf-8")
        proc = subprocess.run(
            ["lake", "build"],
            cwd=str(probe_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
            env=_base_env(),
        )
        if proc.returncode == 0 and exe_path.exists():
            return exe_path
    except Exception:
        return None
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
    env = _base_env()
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
        existing_lp = os.environ.get("LEAN_PATH", "")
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
    exe = ensure_extract_binary()
    run_cwd = lake_root if lake_root is not None else cwd
    if exe is not None:
        if lake_root is not None and shutil.which("lake"):
            cmd = ["lake", "env", str(exe), *probe_args]
        else:
            cmd = [str(exe), *probe_args]
        return _run_subprocess(cmd, cwd=run_cwd, timeout_s=timeout_s)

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


def extract_file_ir(
    file_path: Path,
    decl_name: str | None = None,
    extra_stdlib: list[str] | None = None,
    timeout_s: float = 90.0,
) -> ProbeOutput:
    """Run Layer 0 Extract.lean in live `file` mode (via `Lean.Elab.runFrontend`)."""
    target = file_path.resolve()
    lake_root = find_lake_root(target)
    args = ["--mode", "file", "--file", str(target)]
    if decl_name:
        args.extend(["--decl", decl_name])
    if extra_stdlib:
        args.extend(["--extra-stdlib", ",".join(extra_stdlib)])

    res = _run_extract_probe(args, cwd=target.parent, lake_root=lake_root, timeout_s=timeout_s)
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


def extract_files_batch(
    file_paths: list[Path],
    decl_name: str | None = None,
    extra_stdlib: list[str] | None = None,
    timeout_s: float = 180.0,
    max_workers: int | None = None,
) -> dict[Path, ProbeOutput]:
    """Extract IR across many files in parallel using the pre-warmed cached native `extract` binary.

    Pre-warms the native binary once before fanning out across CPU cores so each file runs
    in an isolated Lean 4 environment (safe for heterogeneous imports & Lean 4.34+ `runFrontend`).
    """
    from concurrent.futures import ThreadPoolExecutor

    if not file_paths:
        return {}
    resolved = [p.resolve() for p in file_paths]
    if len(resolved) == 1:
        p = resolved[0]
        return {p: extract_file_ir(p, decl_name=decl_name, extra_stdlib=extra_stdlib, timeout_s=timeout_s)}

    # Pre-warm native executable once to avoid concurrent lake build races
    ensure_extract_binary()
    workers = max_workers or min(len(resolved), max(2, min(6, os.cpu_count() or 4)))

    def _one(p: Path) -> tuple[Path, ProbeOutput]:
        return p, extract_file_ir(p, decl_name=decl_name, extra_stdlib=extra_stdlib, timeout_s=timeout_s)

    out: dict[Path, ProbeOutput] = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for p, po in pool.map(_one, resolved):
            out[p] = po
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
) -> LeanExecResult:
    """Compile a temporary Lean 4 snippet in isolation with guaranteed Windows-safe cleanup."""
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".lean",
            prefix="lean_faith_probe_",
            encoding="utf-8",
            delete=False,
        ) as fh:
            fh.write(code)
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
