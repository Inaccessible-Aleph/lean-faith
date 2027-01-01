"""Interpret Lake comparator reports without treating process failures as verdicts."""

from __future__ import annotations

from typing import Any, NamedTuple

from lean_faith.audit_result import ContractValidationError, parse_json_no_duplicates


class ComparatorVerdict(NamedTuple):
    # "accepted", "rejected", or the reason the check could not finish.
    outcome: str
    message: str


_PREPARATION = (
    "resolve_dependencies", "build_challenge", "export_challenge", "build_solution", "export_solution",
)
_MISMATCHES = (
    "challenge and solution theorem statement do not match:",
    "challenge and solution constant kind don't match:",
    "const does not match between challenge and target ",
    "solution constant is not a theorem:",
    "solution constant is not a definition:",
)
_INVALID = ComparatorVerdict("invalid_report", "Missing, inconsistent or unsupported comparator report")


def _state(step: Any) -> str | None:
    return step.get("judgement") if isinstance(step, dict) else None


def _message(step: dict) -> str:
    output = step.get("output")
    if isinstance(output, dict) and isinstance(output.get("str"), dict):
        text = output["str"].get("string")
        if isinstance(text, str):
            return text.strip()[:400]
    return ""


def _kernel_rejected(name: str, step: dict) -> bool:
    # Lake records process output instead of the exit message when it ran
    # leanchecker --silent. Startup exceptions instead carry a string error.
    output = step.get("output")
    if name == "Lean default" and isinstance(output, dict) and output.get("proc") == {"stdout": "", "stderr": ""}:
        return True
    return _message(step) == f"{name} exited with 1"


def _json_verdict(data: Any, code: int, paranoid: bool) -> ComparatorVerdict:
    if not isinstance(data, dict) or data.get("version") not in ("0.1.0", "0.2.0"):
        return _INVALID
    if not isinstance(data.get("sandboxed"), bool):
        return _INVALID
    report = data.get("report")
    if not isinstance(report, dict) or data.get("judgement") != ("accepted" if code == 0 else "failure"):
        return _INVALID
    for name in _PREPARATION:
        state = _state(report.get(name))
        if state == "failure" and code == 1:
            return ComparatorVerdict("preparation_failed", f"comparator failed at {name}")
        if state != "success":
            return _INVALID

    # In 0.2.0 comparison-capable kernels also appear in compare_statements.
    comparisons = report.get("compare_statements")
    if data["version"] == "0.1.0":
        comparisons = {"comparator": comparisons}
    kernels = report.get("kernel_reports")
    if not isinstance(comparisons, dict) or not isinstance(kernels, dict):
        return _INVALID
    if "comparator" not in comparisons or "Lean default" not in kernels:
        return _INVALID
    if paranoid and "Lean paranoid" not in kernels:
        return ComparatorVerdict("missing_kernels", "comparator did not report additional kernels")
    compare = comparisons["comparator"]
    axioms = report.get("check_axioms")
    other = {k: v for k, v in comparisons.items() if k != "comparator"}
    if any(k not in kernels or _state(v) != _state(kernels[k]) for k, v in other.items()):
        return _INVALID
    if code == 0:
        if not all(_state(s) == "success" for s in (compare, axioms, *kernels.values())):
            return _INVALID
        return ComparatorVerdict("accepted", "comparator accepted the solution")

    # Lake also records exceptions (e.g. an unreadable export) as a failed
    # comparison. Require a positive rejection signal from the failing step.
    if _state(compare) == "failure" or _state(axioms) == "failure":
        if any(_state(s) != "skipped" for s in kernels.values()):
            return _INVALID
        if _state(compare) == "failure" and _state(axioms) == "skipped":
            msg = _message(compare)
            if msg.lower().startswith(_MISMATCHES):
                return ComparatorVerdict("rejected", msg)
        if _state(compare) == "success" and _state(axioms) == "failure":
            msg = _message(axioms)
            if msg.lower().startswith("illegal axiom detected:"):
                return ComparatorVerdict("rejected", msg)
        return _INVALID
    if _state(compare) != "success" or _state(axioms) != "success":
        return _INVALID
    rejected = []
    for name, step in kernels.items():
        if _state(step) == "success":
            continue
        if _state(step) != "failure" or not _kernel_rejected(name, step):
            return ComparatorVerdict("kernel_error", "comparator could not confirm a kernel verdict")
        rejected.append(name)
    if not rejected:
        return _INVALID
    return ComparatorVerdict("rejected", f"Kernel rejection: {', '.join(rejected)}"[:400])


def classify_comparator(
    stdout: str, stderr: str, code: int, *, expect_json: bool = False, paranoid: bool = False,
) -> ComparatorVerdict:
    """Only explicit rejection of a solution can produce EXT-COMPARATOR."""
    if code == 2:
        msg = (stderr.strip() or stdout.strip() or "configuration, manifest or sandbox unavailable")
        return ComparatorVerdict("startup_failed", f"comparator could not start (exit 2): {msg[:350]}")
    if code not in (0, 1):
        return ComparatorVerdict("unexpected_exit", f"unexpected comparator exit code {code}")
    text = stdout.strip()
    if expect_json or text.startswith(("{", "[")):
        try:
            data = parse_json_no_duplicates(text)
            verdict = _json_verdict(data, code, paranoid)
            if verdict.outcome in ("accepted", "rejected") and not data["sandboxed"]:
                return ComparatorVerdict(verdict.outcome, f"{verdict.message} (unsandboxed)")
            return verdict
        except ContractValidationError:
            return _INVALID

    # Legacy Lake and standalone comparator: only recognize terminal verdicts.
    # Build logs may contain arbitrary source text, including mismatch messages.
    last = (stderr.strip() or text).splitlines()
    line = last[-1].strip() if last else ""
    message = line.removeprefix("error: ").strip()
    low = message.lower()
    if code == 0 and text and text.splitlines()[-1].strip().lower() in (
        "ok", "all checks passed.", "your solution is okay!",
    ) and not stderr.strip().lower().startswith("error:"):
        return ComparatorVerdict("accepted", "comparator accepted the solution")
    if code == 1 and (
        low == "mismatch"
        or low.startswith((*_MISMATCHES, "illegal axiom detected:", "nanoda: declaration mismatch "))
        or low in ("lean default kernel rejected the solution", "lean default exited with 1")
    ):
        return ComparatorVerdict("rejected", message[:400])
    return _INVALID
