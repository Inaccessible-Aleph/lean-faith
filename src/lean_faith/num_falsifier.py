"""Layer 3b: Hardened Sandboxed Python Numerical Falsifier for noncomputable analytic Lean 4 claims.

Lean's kernel tactics (`omega`, `decide`, `grind`) and `Plausible` QuickCheck excel on discrete
and decidable statements, but cannot evaluate noncomputable Mathlib `ℝ`/`ℂ` definitions involving
Bochner/interval integrals (`∫`), infinite series (`∑'`), modular-form slash actions (`∣[k]`), or
transcendental special functions (`cexp`, `Real.exp`, `Real.log`).

Defense-in-depth sandbox boundaries (for CI & untrusted PR environments):
  1. Static AST allowlist: allows only pure-math stdlib imports (`math`, `cmath`, `fractions`,
     `decimal`, `itertools`, `functools`, `statistics`, `json`, `random`), forbids unsafe builtins,
     dunder access (`__*__`), `global`/`nonlocal`/`del`, and power-tower / giant-exponent DoS.
  2. Scrubbed subprocess environment: launches `python -I -S` with `stdin=DEVNULL` and stripped
     `env` (zero `OPENAI_API_KEY`, `GITHUB_TOKEN`, or host credentials visible to child process).
  3. Runtime harness lockdown:
     - POSIX (`linux`/`darwin`): applies `RLIMIT_AS` (256 MB), `RLIMIT_CPU` (15s),
       `RLIMIT_FSIZE` (0 bytes), `RLIMIT_NOFILE` (16).
     - Windows (`win32`): assigns child process to a Win32 Job Object (`CreateJobObjectW` +
       `JobObjectExtendedLimitInformation`) enforcing `ProcessMemoryLimit` / `JobMemoryLimit`
       (256 MB), `PerProcessUserTimeLimit` (15s), `ActiveProcessLimit` (2), and
       `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE`.
     - All OSes: restricts `__builtins__` and `__import__` at runtime to pure math, caps integer
       string conversion (`4300` digits), and enforces a hard wall-clock timeout and 64 KB stdout cap.
  4. Zero-FP 2-gate verification: requires 2-resolution grid convergence (`N` vs `2N`) plus an
     independent frontier judge audit of translation fidelity before upgrading any `ALIGNED` verdict.
"""

from __future__ import annotations

import ast
import base64
import contextlib
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from typing import Any

_ANALYTIC_RE = re.compile(
    r"(?:∫\s|∑'|cexp|Real\.exp|Complex\.exp|∣\[|tsum|intervalIntegral|UpperHalfPlane|JacobiTheta|riemannZeta)"
)
_ABSTRACT_SPACE_RE = re.compile(
    r"\[(?:DoublingMeasure|MeasureSpace|PseudoMetricSpace|MetricSpace)\s+[A-Z]"
)
_DEF_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|local|scoped)\s+)*(?:def|abbrev)\s+",
    re.MULTILINE,
)

_ALLOWED_IMPORTS = frozenset(
    {"math", "cmath", "fractions", "decimal", "itertools", "functools", "statistics", "json", "random"}
)
_FORBIDDEN_CALLS = frozenset(
    {
        "open",
        "exec",
        "eval",
        "compile",
        "__import__",
        "getattr",
        "setattr",
        "delattr",
        "globals",
        "locals",
        "vars",
        "input",
        "breakpoint",
        "memoryview",
        "type",
        "object",
        "super",
        "dir",
        "help",
        "exit",
        "quit",
    }
)
_MAX_STDOUT_BYTES = 65536
_MAX_LITERAL_EXPONENT = 10000
_MAX_LITERAL_SHIFT = 10000
_MAX_LITERAL_SEQ_REPEAT = 1_000_000
_SANDBOX_MEMORY_BYTES = 256 * 1024 * 1024
_SANDBOX_CPU_SECONDS = 15

# Runtime lockdown harness executed inside `python -I -S` before running AST-validated probe code
_SANDBOX_HARNESS = r"""
import base64, builtins, sys

ALLOWED = frozenset({"math", "cmath", "fractions", "decimal", "itertools", "functools", "statistics", "json", "random"})
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(4300)

try:
    import resource
    for lim, val in (
        (resource.RLIMIT_AS, 256 * 1024 * 1024),
        (resource.RLIMIT_CPU, 15),
        (resource.RLIMIT_FSIZE, 0),
        (resource.RLIMIT_NOFILE, 16),
    ):
        try:
            soft, hard = resource.getrlimit(lim)
            target = val if hard < 0 else min(val, hard)
            resource.setrlimit(lim, (target, target))
        except Exception:
            pass
except ImportError:
    pass

_real_import = builtins.__import__
def _safe_import(name, globals=None, locals=None, fromlist=(), level=0):
    if level != 0:
        raise ImportError("Relative imports are disallowed in sandbox")
    top = name.split(".", 1)[0]
    if top not in ALLOWED:
        raise ImportError(f"Disallowed module: {name}")
    return _real_import(name, globals, locals, fromlist, level)

SAFE_BUILTINS = {
    "__import__": _safe_import,
    "abs": abs, "all": all, "any": any, "bool": bool, "complex": complex,
    "dict": dict, "divmod": divmod, "enumerate": enumerate, "filter": filter,
    "float": float, "frozenset": frozenset, "int": int, "isinstance": isinstance,
    "len": len, "list": list, "map": map, "max": max, "min": min, "pow": pow,
    "print": print, "range": range, "repr": repr, "reversed": reversed,
    "round": round, "set": set, "slice": slice, "sorted": sorted, "str": str,
    "sum": sum, "tuple": tuple, "zip": zip,
    "True": True, "False": False, "None": None,
    "ArithmeticError": ArithmeticError, "AssertionError": AssertionError,
    "Exception": Exception, "FloatingPointError": FloatingPointError,
    "IndexError": IndexError, "KeyError": KeyError, "OverflowError": OverflowError,
    "RuntimeError": RuntimeError, "TypeError": TypeError,
    "ValueError": ValueError, "ZeroDivisionError": ZeroDivisionError,
}

src = base64.b64decode(sys.argv[1]).decode("utf-8")
ns = {"__builtins__": SAFE_BUILTINS, "__name__": "__main__"}
exec(compile(src, "<lean-faith-numeric-probe>", "exec"), ns, ns)
"""

_NUM_CODEGEN_SYSTEM_PROMPT = """You are a numerical-analysis verification engineer for Lean 4 / Mathlib specifications.
Given a Lean 4 target declaration and its transitive local `def`s, write a short, self-contained
Python 3 numerical sanity-check script to test whether the Lean statement is numerically CONSISTENT
or FALSIFIED on concrete inputs.

STRICT TRANSLATION RULES:
1. Translate EVERY Lean definition 100% LITERALLY — preserve EVERY sign, constant, factor (`+2` vs `-2`,
   `I` vs `-1`, interval orientation `a..b` vs `b..a`), and denominator EXACTLY as written in Lean!
   NEVER "fix" a suspicious sign in Lean; your job is to test what the Lean code ACTUALLY computes!
2. Standard Mathlib conventions (follow strictly):
   - Modular `SlashAction`: `(f ∣[k] γ) z = (c * z + d) ^ (-k) * f ((a * z + b) / (c * z + d))`
     for `γ = !![a, b; c, d] ∈ SL(2, ℤ)` (e.g. `k = -2` gives `(c * z + d) ** 2`,
     `S = [[0, -1], [1, 0]]`, `T = [[1, 1], [0, 1]]`, `S * T = [[0, -1], [1, 1]]`).
   - `intervalIntegral`: `∫ t in a..b, f t` is oriented from `a` to `b`.
   - `∫ t in Ici a, f t` is `∫_a^∞ f(t) dt` (truncate at a finite cutoff `R` where the integrand decays
     rapidly, e.g. `R = 6.0` and `R = 8.0` for exponential decay).
   - `Nat.primeCounting n`: count of primes `p ≤ n` (`⌊x⌋₊` = `max(0, math.floor(x))`).
   - `∑' n : ℤ, term n`: symmetric truncated sum `n ∈ [-M, M]` (check `M` vs `2M`).
   - `cexp z`: `cmath.exp(z)`.
3. MANDATORY CONVERGENCE CHECK & SPEED:
   - Compute any integral/series at TWO resolutions (`coarse`: `N=120`, `fine`: `N=240`, or `M=10` vs `M=16`
     for exponentially decaying series like theta functions) so the entire script finishes in `< 2` seconds!
   - Set `"converged": true` ONLY if `abs(fine - coarse) <= 0.02 * max(1.0, abs(fine)) + 1e-3`.
   - Avoid exact integrable endpoint singularities by starting `eps = 1e-3` (and `5e-4` for fine grid).
4. LEAN 4 PROOF IRRELEVANCE & WHEN TO RETURN `INCONCLUSIVE`:
   - In Lean 4, `Prop`-valued proof fields and proof arguments (`smooth' := sorry`, `decay' := sorry`,
     `f.compCLM ... <| sorry`, `⟨z, sorry⟩`, `theorem ... := sorry`) are **proof-irrelevant** and do
     NOT affect the mathematical VALUE of `def`s! For example, `SchwartzMap.compCLM` with
     `hasTemperateGrowth_norm_sq` simply evaluates as `x ↦ f (‖x‖ ^ 2)`, and a `SchwartzMap` wrapper
     evaluates via its `.toFun` field. Whenever the value-level definitions (`toFun`, integrals `∫`,
     series `∑'`, `cexp`, `SlashAction ∣[k]`, theta functions, `pi`, `Li`) are concrete, set
     `"evaluable": true` and compute the underlying mathematical value directly!
   - Set `"evaluable": false` ONLY when the value itself depends on genuinely unspecified abstract
     functions/axioms or intractable non-closed-form sets (e.g., enumerating all nontrivial zeros of
     `riemannZeta` up to large `T`).
   - Also output `"components"` breaking down individual sub-terms/sub-integrals (e.g. `J1..J6` or
     `lhs`, `rhs`) whenever the target is a sum of multiple helper definitions — this helps verify
     sign cancellation!
5. STRICT SANDBOX:
   - Use ONLY Python stdlib: `math`, `cmath`, `json`, `fractions`, `decimal`, `itertools`, `functools`, `statistics`.
   - Keep runtime under 3 seconds.
   - Print ONE valid JSON object as the LAST line of stdout with keys:
     `verdict` (`"FALSIFIED"` | `"CONSISTENT"` | `"INCONCLUSIVE"`), `converged` (bool),
     `lhs` (string), `rhs` (string), `residual` (float >= 0), `coarse_val` (string),
     `fine_val` (string), `components` (dict of key sub-terms if helpful), `note` (string).

Return STRICT JSON:
{
  "evaluable": true | false,
  "reason": "short explanation of what will be numerically tested or why it is not evaluable",
  "python_code": "complete Python 3 script (empty string if evaluable is false)"
}"""

_NUM_AUDIT_SYSTEM_PROMPT = """You are a frontier mathematical verification arbiter auditing a candidate numerical falsification of a Lean 4 statement.
You are given:
  1. The ORIGINAL INFORMAL SPECIFICATION,
  2. The Lean 4 code (target declaration + local `def`s),
  3. The Python numerical probe script that was executed, and
  4. The exact numerical stdout returned by the sandbox.

YOUR CRITICAL TASK — ZERO FALSE POSITIVES (TWO MANDATORY GATES):
1. **Translation Fidelity Gate**: Audit the Python script LINE-BY-LINE against the Lean 4 code and Mathlib conventions:
   - Did the script translate every sign, constant, interval, slash action `(c*z+d)^(-k)`, matrix product `S*T`, and domain restriction 100% faithfully?
   - Is the test input genuinely in the theorem's hypothesis domain?
   - Did the coarse and fine grids converge cleanly, and is the residual indisputably nonzero (not truncation/rounding error)?
   - If ANY bug, convention error, invalid domain point, or poor convergence exists in the Python script, REJECT and return `"verdict": "ALIGNED"`.
2. **Formalization-Divergence vs. Literal-Informal-Spec Gate**:
   - Remember you are auditing **whether the Lean formalization faithfully matches the Informal Specification** — NOT whether a verbatim formula in the informal paper/blueprint itself happens to fail at a small edge point!
   - If the informal spec writes out an EXPLICIT closed-form formula/inequality AND the Lean statement is a 100% exact, mathematically equivalent translation of that exact formula (same constants, signs, bounds, threshold `x₀`, and definitions — e.g., `|π(x) - Li(x)| ≤ A x (log x)^B exp(...)` vs normalized `|π(x) - Li(x)| / (x / log x) ≤ A (log x)^(B+1) exp(...)`), then a numerical counterexample refutes the *informal paper claim itself* rather than a Lean misformalization → return `"verdict": "ALIGNED"`!
   - Return `"verdict": "MISFORMALIZED"` ONLY when the numerical violation exposes a **genuine formalization bug in the Lean code or its local helper `def`s** (for example: the informal spec refers to a named construction/equation or true theorem like `f(0) = 0`, and Lean's local `def` chain has a wrong sign/coefficient/formula so that Lean evaluates to a large nonzero value instead of `0`, or Lean's formula differs from the informal formula)!
3. When BOTH gates pass:
   - Identify the EXACT offending Lean `def`, sign, or constant (e.g., if sub-term components show terms adding with the same sign instead of cancelling, pinpoint which Lean `def` has the wrong sign!),
   - Return `"verdict": "MISFORMALIZED"` with a concrete, verifiable `diverging_witness`.

Return STRICT JSON matching the standard judge schema:
{
  "translation_faithful": true | false,
  "verdict": "ALIGNED" | "MISFORMALIZED",
  "sci_category": "e.g. S-BrokenLocalDef | S-SignError | S-ConstantMismatch | NONE",
  "summary": "1-3 concise sentences explaining the verified numerical refutation (or why the probe was rejected).",
  "suggested_lean_signature": null,
  "diverging_witness": {
    "object_description": "Concrete numerical counterexample AND exact offending Lean sub-expression/sign (empty if ALIGNED)",
    "lean_truth_value": "What the Lean definition numerically evaluates to",
    "informal_truth_value": "What the informal statement claims",
    "optional_lean_example": null
  }
}"""


@dataclass
class NumericProbeOutcome:
    ran: bool = False
    evaluable: bool = False
    falsified: bool = False
    converged: bool = False
    residual: float = 0.0
    python_code: str = ""
    stdout_json: dict[str, Any] | None = None
    error: str = ""
    prompt_tokens: int = 0
    completion_tokens: int = 0
    model_calls: int = 0
    not_run_reason: str | None = None
    input_digest: str | None = None
    parameters: dict[str, Any] = field(default_factory=dict)
    precision_bits: int = 53
    error_bound: float | None = None
    repro_condition: str | None = None


def should_run_numeric_check(lean_code: str) -> bool:
    """Return True when Lean code contains a concrete multi-def noncomputable analytic chain."""
    if not _ANALYTIC_RE.search(lean_code):
        return False
    # Skip theorems over abstract metric/measure spaces (not directly numerically evaluable)
    if _ABSTRACT_SPACE_RE.search(lean_code):
        return False
    return len(_DEF_RE.findall(lean_code)) >= 3


def validate_python_sandbox_ast(code: str) -> tuple[bool, str]:
    """Statically verify generated Python script obeys strict sandbox rules before execution."""
    try:
        tree = ast.parse(code)
    except SyntaxError as exc:
        return False, f"SyntaxError: {exc}"

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top not in _ALLOWED_IMPORTS:
                    return False, f"Disallowed import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            if node.level != 0:
                return False, "Relative imports are disallowed"
            top = (node.module or "").split(".")[0]
            if top not in _ALLOWED_IMPORTS:
                return False, f"Disallowed from-import: {node.module}"
        elif isinstance(node, (ast.Global, ast.Nonlocal, ast.Delete)):
            return False, f"Disallowed statement: {type(node).__name__}"
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in _FORBIDDEN_CALLS:
                return False, f"Disallowed builtin call: {node.func.id}"
            if node.func.id == "pow" and len(node.args) >= 2:
                exp_arg = node.args[1]
                if (
                    isinstance(exp_arg, ast.Constant)
                    and isinstance(exp_arg.value, (int, float))
                    and abs(exp_arg.value) > _MAX_LITERAL_EXPONENT
                ):
                    return False, f"Disallowed huge pow() exponent: {exp_arg.value}"
        elif isinstance(node, ast.Attribute) and node.attr.startswith("__") and node.attr.endswith("__"):
            return False, f"Disallowed dunder attribute access: {node.attr}"
        elif isinstance(node, ast.Name) and node.id.startswith("__") and node.id.endswith("__"):
            return False, f"Disallowed dunder name: {node.id}"
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.BinOp) and isinstance(node.right.op, ast.Pow):
                return False, "Disallowed nested exponentiation (power-tower DoS guard)"
            if (
                isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, (int, float))
                and abs(node.right.value) > _MAX_LITERAL_EXPONENT
            ):
                return False, f"Disallowed huge exponent literal: {node.right.value}"
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.LShift):
            if (
                isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
                and abs(node.right.value) > _MAX_LITERAL_SHIFT
            ):
                return False, f"Disallowed huge bit-shift literal: {node.right.value}"
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
            for seq_side, cnt_side in ((node.left, node.right), (node.right, node.left)):
                is_seq = isinstance(seq_side, (ast.List, ast.Tuple)) or (
                    isinstance(seq_side, ast.Constant) and isinstance(seq_side.value, (str, bytes))
                )
                if (
                    is_seq
                    and isinstance(cnt_side, ast.Constant)
                    and isinstance(cnt_side.value, int)
                    and cnt_side.value > _MAX_LITERAL_SEQ_REPEAT
                ):
                    return False, f"Disallowed huge sequence repetition literal: {cnt_side.value}"

    return True, "ok"


def _scrubbed_sandbox_env() -> dict[str, str]:
    """Build a minimal subprocess env stripping all API keys, tokens, and host paths."""
    env = {"PYTHONIOENCODING": "utf-8", "PYTHONHASHSEED": "0"}
    if os.name == "nt":
        # Windows CRT / Python runtime occasionally reads SYSTEMROOT for DLL/locale setup
        sysroot = os.environ.get("SYSTEMROOT")
        if sysroot:
            env["SYSTEMROOT"] = sysroot
    return env


def _create_win32_sandbox_job(
    memory_limit_bytes: int = _SANDBOX_MEMORY_BYTES,
    cpu_seconds: int = _SANDBOX_CPU_SECONDS,
) -> int | None:
    """Create a Win32 Job Object enforcing hard RAM, CPU time, process count, and kill-on-close."""
    if sys.platform != "win32":
        return None
    import ctypes
    from ctypes import wintypes

    job_object_extended_limit_info = 9
    limit_process_time = 0x00000002
    limit_active_process = 0x00000008
    limit_process_memory = 0x00000100
    limit_job_memory = 0x00000200
    limit_kill_on_job_close = 0x00002000

    class _JobBasicLimitInfo(ctypes.Structure):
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

    class _IoCounters(ctypes.Structure):
        _fields_ = [
            ("ReadOperationCount", ctypes.c_uint64),
            ("WriteOperationCount", ctypes.c_uint64),
            ("OtherOperationCount", ctypes.c_uint64),
            ("ReadTransferCount", ctypes.c_uint64),
            ("WriteTransferCount", ctypes.c_uint64),
            ("OtherTransferCount", ctypes.c_uint64),
        ]

    class _JobExtendedLimitInfo(ctypes.Structure):
        _fields_ = [
            ("BasicLimitInformation", _JobBasicLimitInfo),
            ("IoInfo", _IoCounters),
            ("ProcessMemoryLimit", ctypes.c_size_t),
            ("JobMemoryLimit", ctypes.c_size_t),
            ("PeakProcessMemoryUsed", ctypes.c_size_t),
            ("PeakJobMemoryUsed", ctypes.c_size_t),
        ]

    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.CreateJobObjectW.argtypes = [wintypes.LPVOID, wintypes.LPCWSTR]
    kernel32.CreateJobObjectW.restype = wintypes.HANDLE
    kernel32.SetInformationJobObject.argtypes = [
        wintypes.HANDLE,
        ctypes.c_int,
        wintypes.LPVOID,
        wintypes.DWORD,
    ]
    kernel32.SetInformationJobObject.restype = wintypes.BOOL
    kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
    kernel32.CloseHandle.restype = wintypes.BOOL

    h_job = kernel32.CreateJobObjectW(None, None)
    if not h_job:
        return None

    info = _JobExtendedLimitInfo()
    info.BasicLimitInformation.LimitFlags = (
        limit_process_time
        | limit_active_process
        | limit_process_memory
        | limit_job_memory
        | limit_kill_on_job_close
    )
    info.BasicLimitInformation.PerProcessUserTimeLimit = int(cpu_seconds * 10_000_000)
    # Allow up to 2 active processes to tolerate Python venv trampoline shims while blocking fork bombs
    info.BasicLimitInformation.ActiveProcessLimit = 2
    info.ProcessMemoryLimit = memory_limit_bytes
    info.JobMemoryLimit = memory_limit_bytes

    ok = kernel32.SetInformationJobObject(
        h_job,
        job_object_extended_limit_info,
        ctypes.byref(info),
        ctypes.sizeof(info),
    )
    if not ok:
        kernel32.CloseHandle(h_job)
        return None
    return int(h_job)


def _assign_win32_job(h_job: int, proc_handle: int) -> bool:
    import ctypes
    from ctypes import wintypes

    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
    kernel32.AssignProcessToJobObject.restype = wintypes.BOOL
    return bool(kernel32.AssignProcessToJobObject(wintypes.HANDLE(h_job), wintypes.HANDLE(proc_handle)))


def _close_win32_handle(handle: int | None) -> None:
    if not handle or sys.platform != "win32":
        return
    import ctypes
    from ctypes import wintypes

    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
    kernel32.CloseHandle.restype = wintypes.BOOL
    kernel32.CloseHandle(wintypes.HANDLE(handle))


def execute_sandboxed_python(code: str, timeout_s: float = 15.0) -> tuple[dict[str, Any] | None, str]:
    """Run an AST-validated pure-Python script inside a scrubbed, resource-limited `-I -S` subprocess."""
    ok, msg = validate_python_sandbox_ast(code)
    if not ok:
        return None, f"Sandbox AST guard rejected script: {msg}"

    encoded_src = base64.b64encode(code.encode("utf-8")).decode("ascii")
    with tempfile.TemporaryDirectory(prefix="lean_faith_num_") as tmpdir:
        h_job: int | None = None
        proc: subprocess.Popen[str] | None = None
        try:
            popen_kwargs: dict[str, Any] = {
                "cwd": tmpdir,
                "env": _scrubbed_sandbox_env(),
                "stdin": subprocess.DEVNULL,
                "stdout": subprocess.PIPE,
                "stderr": subprocess.PIPE,
                "text": True,
            }
            if sys.platform == "win32":
                popen_kwargs["creationflags"] = getattr(subprocess, "CREATE_NO_WINDOW", 0)
                h_job = _create_win32_sandbox_job()

            # Prefer direct base interpreter to avoid Windows uv/venv trampoline overhead inside Job Object
            py_exe = getattr(sys, "_base_executable", None) or sys.executable
            if not os.path.isfile(py_exe):
                py_exe = sys.executable

            proc = subprocess.Popen(
                [py_exe, "-I", "-S", "-c", _SANDBOX_HARNESS, encoded_src],
                **popen_kwargs,
            )
            if h_job is not None and hasattr(proc, "_handle"):
                _assign_win32_job(h_job, int(proc._handle))

            stdout, stderr = proc.communicate(timeout=timeout_s)
            returncode = proc.returncode
        except subprocess.TimeoutExpired:
            if proc is not None:
                proc.kill()
                with contextlib.suppress(Exception):
                    proc.communicate(timeout=2.0)
            return None, f"Numeric probe timed out after {timeout_s}s."
        except OSError as exc:
            return None, f"Subprocess execution failed: {exc}"
        finally:
            if proc is not None and proc.poll() is None:
                proc.kill()
            _close_win32_handle(h_job)

    if returncode != 0:
        err = (stderr or stdout).strip().splitlines()[-3:]
        return None, f"Exit {returncode}: {' | '.join(err)}"

    out_text = stdout[:_MAX_STDOUT_BYTES]
    lines = [ln.strip() for ln in out_text.splitlines() if ln.strip()]
    for ln in reversed(lines):
        if ln.startswith("{") and ln.endswith("}"):
            try:
                return json.loads(ln), ""
            except json.JSONDecodeError:
                continue
    return None, "No valid JSON output found on stdout."


def run_analytic_numeric_falsifier(
    client: Any,
    call_json_fn: Any,
    model: str,
    lean_code: str,
    spec_text: str,
    timeout_s: float = 20.0,
) -> tuple[NumericProbeOutcome, dict[str, Any] | None]:
    """Attempt sandboxed numerical falsification (with 1-shot self-repair) + judge audit."""
    outcome = NumericProbeOutcome(
        ran=True,
        input_digest="sha256:" + hashlib.sha256(
            json.dumps({"lean_code": lean_code, "spec_text": spec_text}, sort_keys=True, ensure_ascii=False).encode("utf-8")
        ).hexdigest(),
        parameters={"timeout_s": timeout_s, "precision_bits": 53},
        precision_bits=53,
        repro_condition="2-resolution grid convergence (N vs 2N) with residual > 1e-2 and faithful audit",
    )
    codegen_prompt = (
        "### Informal Specification\n"
        f"{spec_text}\n\n"
        "### Lean 4 Declaration and Transitive Local Definitions\n"
        f"```lean\n{lean_code}\n```\n\n"
        "Respond in strict JSON."
    )
    def _invoke_tracked(sys_p: str, usr_p: str) -> tuple[dict[str, Any], int, int]:
        if hasattr(call_json_fn, "last_stats"):
            call_json_fn.last_stats = {"calls": 0, "in": 0, "out": 0}
        try:
            data_out, tok_in, tok_out = call_json_fn(
                client,
                model=model,
                system_prompt=sys_p,
                user_prompt=usr_p,
            )
        except Exception:
            if hasattr(call_json_fn, "last_stats"):
                st = call_json_fn.last_stats
                outcome.model_calls += max(1, int(st.get("calls", 0) or 0))
                outcome.prompt_tokens += max(0, int(st.get("in", 0) or 0))
                outcome.completion_tokens += max(0, int(st.get("out", 0) or 0))
            else:
                outcome.model_calls += 1
            raise
        if hasattr(call_json_fn, "last_stats"):
            st = call_json_fn.last_stats
            outcome.model_calls += max(1, int(st.get("calls", 0) or 0))
            outcome.prompt_tokens += max(0, int(st.get("in", tok_in) or 0))
            outcome.completion_tokens += max(0, int(st.get("out", tok_out) or 0))
        else:
            outcome.model_calls += 1
            outcome.prompt_tokens += max(0, int(tok_in or 0))
            outcome.completion_tokens += max(0, int(tok_out or 0))
        return data_out, tok_in, tok_out

    try:
        gen_data, _in_g, _out_g = _invoke_tracked(_NUM_CODEGEN_SYSTEM_PROMPT, codegen_prompt)
    except Exception as exc:
        outcome.error = f"Codegen call failed: {exc}"
        return outcome, None

    evaluable = bool(gen_data.get("evaluable"))
    py_code = str(gen_data.get("python_code") or "").strip()
    outcome.evaluable = evaluable
    outcome.python_code = py_code
    if not evaluable or not py_code:
        outcome.not_run_reason = str(gen_data.get("reason") or "not_evaluable").strip() or "not_evaluable"
        return outcome, None

    parsed, err = execute_sandboxed_python(py_code, timeout_s=timeout_s)
    # 1-shot self-repair if the generated numerical script hit a timeout, syntax, or runtime error
    if err or not parsed:
        repair_prompt = (
            f"{codegen_prompt}\n\n"
            "### Previous Python Script Failed\n"
            f"```python\n{py_code}\n```\n"
            f"Error: {err}\n"
            "Fix the bug or reduce grid/series iteration count so it finishes in < 3 seconds, "
            "and return strict JSON with `evaluable`, `reason`, and repaired `python_code`."
        )
        try:
            rep_data, _in_r, _out_r = _invoke_tracked(_NUM_CODEGEN_SYSTEM_PROMPT, repair_prompt)
            rep_code = str(rep_data.get("python_code") or "").strip()
            if bool(rep_data.get("evaluable")) and rep_code:
                py_code = rep_code
                outcome.python_code = py_code
                parsed, err = execute_sandboxed_python(py_code, timeout_s=timeout_s)
        except Exception:
            pass

    if err or not parsed:
        outcome.error = err or "Empty output"
        return outcome, None

    outcome.stdout_json = parsed
    verdict = str(parsed.get("verdict") or "").upper()
    converged = bool(parsed.get("converged"))
    try:
        residual = float(parsed.get("residual", 0.0))
    except (TypeError, ValueError):
        residual = 0.0

    outcome.converged = converged
    outcome.residual = residual
    outcome.error_bound = residual
    if isinstance(parsed.get("parameters"), dict):
        outcome.parameters = {**outcome.parameters, **parsed["parameters"]}
    if verdict != "FALSIFIED" or not converged or not (residual > 1e-2):
        return outcome, None

    # Mandatory independent frontier audit of Python translation fidelity (0-FP guarantee)
    audit_prompt = (
        "### Original Informal Specification\n"
        f"{spec_text}\n\n"
        "### Lean 4 Code\n"
        f"```lean\n{lean_code}\n```\n\n"
        "### Executed Python Numerical Probe\n"
        f"```python\n{py_code}\n```\n\n"
        "### Exact Sandbox Numerical Output\n"
        f"```json\n{json.dumps(parsed, indent=2, ensure_ascii=False)}\n```\n\n"
        "Respond in strict JSON."
    )
    try:
        audit_data, _in_a, _out_a = _invoke_tracked(_NUM_AUDIT_SYSTEM_PROMPT, audit_prompt)
    except Exception as exc:
        outcome.error = f"Translation audit call failed: {exc}"
        return outcome, None

    if (
        bool(audit_data.get("translation_faithful"))
        and str(audit_data.get("verdict", "")).upper() == "MISFORMALIZED"
    ):
        outcome.falsified = True
        return outcome, audit_data

    return outcome, None
