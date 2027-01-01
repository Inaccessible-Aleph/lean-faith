"""Zero-reinvention ecosystem composers for `axiom-audit --json`, `SafeVerify --save`, and `lake comparator`."""

from __future__ import annotations

import contextlib
import shutil
import subprocess
import tempfile
import time
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from lean_faith.audit_result import (
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckStatus,
    Claim,
    ClaimKind,
    ContractValidationError,
    Diagnostic,
    DiagnosticImpact,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    ExternalDetail,
    ExternalParseStatus,
    FindingV2,
    TargetRef,
    VerificationStatus,
    canonical_digest,
    parse_json_no_duplicates,
)
from lean_faith.comparator import classify_comparator
from lean_faith.ir import FOUNDATIONAL_AXIOMS, Finding, SCIDimension, Severity

_AXIOM_PASS_STATUSES = frozenset({"pass", "passed", "ok", "clean", "success"})
_AXIOM_FAIL_STATUSES = frozenset({"fail", "failed", "violation"})
_SAFEVERIFY_PASS_OUTCOMES = frozenset({"pass", "passed", "ok", "success", "checkpassed", "check_passed"})
_SAFEVERIFY_FAIL_OUTCOMES = frozenset(
    {"fail", "failed", "error", "rejected", "violation", "checkfailed", "check_failed", "mismatch", "axiom_violation"}
)

_AXIOM_AUDIT_KEYS = ("violations", "failures", "declarations", "results")
_SAFEVERIFY_KEYS = ("results", "outcomes", "declarations", "checks")


@dataclass
class GateScope:
    """Target scope and execution context passed into :func:`parse_gate`."""

    check_id: str
    tool: str
    target_ids: list[str]
    check_kind: str | None = None
    required: bool = True
    targets: Sequence[TargetRef] = field(default_factory=tuple)
    tool_version: str | None = None
    tool_missing: bool = False
    timed_out: bool = False
    run_error: str | None = None
    elapsed_ms: int = 0
    stderr: str = ""
    context_digest: str | None = None
    comparator_json: bool = False
    comparator_paranoid: bool = False


@dataclass
class GateExecResult:
    """External tool output and, when available, its already scoped check batch."""

    tool: str
    exit_code: int | None
    payload: str | None
    stderr: str = ""
    note: str = ""
    tool_missing: bool = False
    timed_out: bool = False
    run_error: str | None = None
    elapsed_ms: int = 0
    tool_version: str | None = None
    batch: CheckBatch | None = None


def _parse_json_pairs(raw_json: str, tool: str) -> list[tuple[str, Finding]]:
    if not raw_json or not raw_json.strip():
        return []
    try:
        data = parse_json_no_duplicates(raw_json)
    except ContractValidationError:
        return []
    expected_keys = _SAFEVERIFY_KEYS if tool == "safeverify" else _AXIOM_AUDIT_KEYS
    records, _ = _extract_json_records(data, expected_keys)
    if records is None:
        return []
    parser_fn = _parse_single_safeverify_record if tool == "safeverify" else _parse_single_axiom_record
    out: list[tuple[str, Finding]] = []
    for rec in records:
        parsed = parser_fn(rec)
        if parsed is None:
            continue
        decl_name, finding = parsed
        if finding is not None:
            out.append((decl_name, finding))
    return out


def _summarize_gate_batch(
    tool: str,
    batch: CheckBatch,
    *,
    paranoid: bool = False,
) -> str:
    label = "SafeVerify" if tool == "safeverify" else tool
    chk = batch.checks[0]
    if chk.status == CheckStatus.COMPLETED:
        if tool == "comparator":
            mode_tag = " (--paranoid)" if paranoid else ""
            status = "REJECTED" if batch.findings else "PASS"
            return f"comparator{mode_tag}: {status} ({batch.evidence[0].claim.statement})"
        if batch.findings:
            return f"{label}: {len(batch.findings)} violation(s) imported into report."
        if tool == "axiom-audit":
            return "axiom-audit: PASS (0 disallowed axioms)."
        return "SafeVerify: PASS."
    detail = (chk.reasons[0] if chk.reasons else "") or (
        batch.errors[0].message if batch.errors else "verification incomplete"
    )
    return f"{label}: {chk.status.value.upper()} ({chk.reason_code or 'error'}): {detail[:200]}"


def match_unique_decl_target(
    decl_name: str,
    decl_names: Sequence[str],
) -> tuple[str | None, str | None]:
    """Match an external declaration name strictly by exact or unique suffix match.

    Returns ``(matched_decl_name, ambiguity_or_unmatched_reason)``.
    Never guesses the first declaration on ambiguous matches.
    """
    if not decl_name or decl_name in ("<unknown>", "<comparator>"):
        return None, (
            f"unresolved target name {decl_name!r}" if decl_name == "<unknown>" else None
        )
    exact = [k for k in decl_names if k == decl_name]
    if len(exact) == 1:
        return exact[0], None
    if len(exact) > 1:
        return None, f"ambiguous exact match for {decl_name!r} ({len(exact)} candidates)"
    suffix = [k for k in decl_names if k.endswith("." + decl_name) or decl_name.endswith("." + k)]
    if len(suffix) == 1:
        return suffix[0], None
    if len(suffix) > 1:
        return None, f"ambiguous target {decl_name!r} matched {', '.join(sorted(suffix))}"
    return None, f"unmatched target {decl_name!r}"


def parse_axiom_audit_json(raw_json: str) -> list[tuple[str, Finding]]:
    """Parse `lake exe axiom-audit --json` output into `(decl_name, Finding)` pairs."""
    return _parse_json_pairs(raw_json, "axiom-audit")


def run_axiom_audit_gate_result(project_dir: Path, timeout_s: float = 90.0) -> GateExecResult:
    """Run `lake exe axiom-audit --json` and return structured execution output."""
    if shutil.which("lake") is None:
        return GateExecResult(
            tool="axiom-audit",
            exit_code=None,
            payload=None,
            note="axiom-audit skipped: `lake` not found on PATH.",
            tool_missing=True,
        )
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            ["lake", "exe", "axiom-audit", "--json"],
            cwd=str(project_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
        elapsed_ms = int((time.monotonic() - t0) * 1000)
    except subprocess.TimeoutExpired as exc:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        out_txt = exc.stdout if isinstance(exc.stdout, str) else (exc.stdout or b"").decode("utf-8", errors="replace")
        err_txt = exc.stderr if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", errors="replace")
        return GateExecResult(
            tool="axiom-audit",
            exit_code=None,
            payload=out_txt or None,
            stderr=err_txt,
            note=f"axiom-audit timed out after {timeout_s}s.",
            timed_out=True,
            elapsed_ms=elapsed_ms,
        )
    except FileNotFoundError as exc:
        return GateExecResult(
            tool="axiom-audit",
            exit_code=None,
            payload=None,
            note=f"axiom-audit skipped: {exc}",
            tool_missing=True,
        )
    except Exception as exc:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        return GateExecResult(
            tool="axiom-audit",
            exit_code=None,
            payload=None,
            note=f"axiom-audit failed to run: {exc}",
            run_error=str(exc),
            elapsed_ms=elapsed_ms,
        )

    batch = parse_gate(
        proc.returncode,
        proc.stdout,
        GateScope(
            check_id="chk_ext_axiom_audit",
            check_kind="external.axiom_audit",
            tool="axiom-audit",
            target_ids=["<scope>"],
            required=True,
            elapsed_ms=elapsed_ms,
            stderr=proc.stderr or "",
        ),
    )
    note = _summarize_gate_batch("axiom-audit", batch)
    return GateExecResult(
        tool="axiom-audit",
        exit_code=proc.returncode,
        payload=proc.stdout,
        stderr=proc.stderr or "",
        note=note,
        elapsed_ms=elapsed_ms,
    )


def run_axiom_audit_gate(project_dir: Path, timeout_s: float = 90.0) -> tuple[list[tuple[str, Finding]], str]:
    """Run `lake exe axiom-audit --json` if installed in `project_dir`."""
    res = run_axiom_audit_gate_result(project_dir, timeout_s=timeout_s)
    if res.tool_missing or res.timed_out or res.run_error or not res.payload:
        return [], res.note
    return parse_axiom_audit_json(res.payload), res.note


def parse_safeverify_json(raw_json: str) -> list[tuple[str, Finding]]:
    """Parse `SafeVerify --save <file>` JSON output into `(decl_name, Finding)` pairs."""
    return _parse_json_pairs(raw_json, "safeverify")


def run_safeverify_gate_result(
    spec_file: Path,
    target_file: Path,
    project_dir: Path,
    timeout_s: float = 120.0,
) -> GateExecResult:
    """Invoke `lake exe safe_verify` and return structured execution output."""
    if shutil.which("lake") is None:
        return GateExecResult(
            tool="safeverify",
            exit_code=None,
            payload=None,
            note="SafeVerify skipped: `lake` not found on PATH.",
            tool_missing=True,
        )
    tmp_path: Path | None = None
    t0 = time.monotonic()
    try:
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".json", prefix="lean_faith_sv_", delete=False
        ) as fh:
            tmp_path = Path(fh.name)
        proc = subprocess.run(
            ["lake", "exe", "safe_verify", str(spec_file), str(target_file), "--save", str(tmp_path)],
            cwd=str(project_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        if tmp_path.exists() and tmp_path.stat().st_size > 0:
            raw = tmp_path.read_text(encoding="utf-8", errors="replace")
            batch = parse_gate(
                proc.returncode,
                raw,
                GateScope(
                    check_id="chk_ext_safeverify",
                    check_kind="external.safeverify",
                    tool="safeverify",
                    target_ids=["<scope>"],
                    required=True,
                    elapsed_ms=elapsed_ms,
                    stderr=proc.stderr or "",
                ),
            )
            note = _summarize_gate_batch("safeverify", batch)
            return GateExecResult(
                tool="safeverify",
                exit_code=proc.returncode,
                payload=raw,
                stderr=proc.stderr or "",
                note=note,
                elapsed_ms=elapsed_ms,
            )
        empty_batch = parse_gate(
            proc.returncode,
            None,
            GateScope(
                check_id="chk_ext_safeverify",
                check_kind="external.safeverify",
                tool="safeverify",
                target_ids=["<scope>"],
                required=True,
                elapsed_ms=elapsed_ms,
                stderr=(proc.stderr or proc.stdout or ""),
            ),
        )
        return GateExecResult(
            tool="safeverify",
            exit_code=proc.returncode,
            payload=None,
            stderr=(proc.stderr or proc.stdout or ""),
            note=_summarize_gate_batch("safeverify", empty_batch),
            elapsed_ms=elapsed_ms,
        )
    except subprocess.TimeoutExpired as exc:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        err_txt = exc.stderr if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", errors="replace")
        return GateExecResult(
            tool="safeverify",
            exit_code=None,
            payload=None,
            stderr=err_txt,
            note=f"SafeVerify timed out after {timeout_s}s.",
            timed_out=True,
            elapsed_ms=elapsed_ms,
        )
    except FileNotFoundError as exc:
        return GateExecResult(
            tool="safeverify",
            exit_code=None,
            payload=None,
            note=f"SafeVerify skipped: {exc}",
            tool_missing=True,
        )
    except Exception as exc:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        return GateExecResult(
            tool="safeverify",
            exit_code=None,
            payload=None,
            note=f"SafeVerify failed to run: {exc}",
            run_error=str(exc),
            elapsed_ms=elapsed_ms,
        )
    finally:
        if tmp_path is not None and tmp_path.exists():
            with contextlib.suppress(OSError):
                tmp_path.unlink()


def run_safeverify_gate(
    spec_file: Path,
    target_file: Path,
    project_dir: Path,
    timeout_s: float = 120.0,
) -> tuple[list[tuple[str, Finding]], str]:
    """Invoke `lake exe safe_verify <spec> <target> --save <tmp.json>` if installed."""
    res = run_safeverify_gate_result(spec_file, target_file, project_dir, timeout_s=timeout_s)
    if res.tool_missing or res.timed_out or res.run_error or not res.payload:
        return [], res.note
    return parse_safeverify_json(res.payload), res.note


def parse_comparator_output(stdout: str, stderr: str, returncode: int) -> list[tuple[str, Finding]]:
    """Return only confirmed violations. Use parse_gate for completeness."""
    verdict = classify_comparator(stdout, stderr, returncode)
    return [("<comparator>", _comparator_finding(verdict.message))] if verdict.outcome == "rejected" else []


def _comparator_finding(evidence: str) -> Finding:
    return Finding(
        rule_id="EXT-COMPARATOR",
        layer="L1-static",
        severity=Severity.CRITICAL,
        sci_dimension=SCIDimension.HYGIENE,
        sci_category="H-IndependentKernelFailure",
        title="External `lake comparator` rejected the solution",
        detail="Comparator reported a statement mismatch, forbidden axiom or kernel rejection.",
        evidence=evidence,
        machine_verified=False,
    )


def comparator_scope_findings(batch: CheckBatch) -> list[Finding]:
    """A comparator rejection describes the configured challenge, not a named Lean target."""
    return [_comparator_finding(batch.evidence[0].claim.statement)] if batch.findings else []


def run_comparator_gate_result(
    config_path: Path,
    project_dir: Path,
    paranoid: bool = False,
    timeout_s: float = 180.0,
    *,
    target_ids: Sequence[str] = ("<scope>",),
) -> GateExecResult:
    """Invoke `lake comparator --config=<config.json>` and return structured execution output."""
    if shutil.which("lake") is None:
        return GateExecResult(
            tool="comparator",
            exit_code=None,
            payload=None,
            note="comparator skipped: `lake` not found on PATH.",
            tool_missing=True,
        )
    cfg_abs = config_path.resolve()
    if not cfg_abs.is_file():
        return GateExecResult(
            tool="comparator",
            exit_code=None,
            payload=None,
            note=f"comparator skipped: config file not found ({cfg_abs}).",
            run_error=f"config file not found: {cfg_abs}",
        )

    t0 = time.monotonic()

    def invoke(cmd: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            cmd,
            cwd=str(project_dir),
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=max(0.0, timeout_s - (time.monotonic() - t0)),
        )

    try:
        # Older Lake accepts the global --json flag but still prints text.
        # Probe capabilities before running any project code, never retry a rejection.
        help_proc = invoke(["lake", "help", "comparator"])
        help_text = help_proc.stdout or ""
        builtin = "lake comparator" in help_text
        use_json = builtin and "--json" in help_text
        if help_proc.returncode != 0 or (not builtin and not help_text.startswith("Lake version ")):
            msg = (help_proc.stderr or "unexpected Lake help output").strip()[:300]
            return GateExecResult(
                "comparator", help_proc.returncode, None, note=f"comparator: INCOMPLETE ({msg})",
                run_error=msg, elapsed_ms=int((time.monotonic() - t0) * 1000),
            )
        if paranoid and (not builtin or "--paranoid" not in help_text):
            msg = "this Lake comparator does not support --paranoid"
            return GateExecResult("comparator", None, None, note=f"comparator: INCOMPLETE ({msg})", run_error=msg)
        cmd = ["lake", "comparator", f"--config={cfg_abs}"] if builtin else ["lake", "exe", "comparator", str(cfg_abs)]
        if use_json:
            cmd.append("--json")
        if paranoid:
            cmd.append("--paranoid")
        proc = invoke(cmd)
        elapsed_ms = int((time.monotonic() - t0) * 1000)
    except subprocess.TimeoutExpired as exc:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        out_txt = exc.stdout if isinstance(exc.stdout, str) else (exc.stdout or b"").decode("utf-8", errors="replace")
        err_txt = exc.stderr if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", errors="replace")
        return GateExecResult(
            tool="comparator",
            exit_code=None,
            payload=out_txt,
            stderr=err_txt,
            note=f"comparator timed out after {timeout_s}s.",
            timed_out=True,
            elapsed_ms=elapsed_ms,
        )
    except FileNotFoundError as exc:
        return GateExecResult(
            tool="comparator",
            exit_code=None,
            payload=None,
            note=f"comparator skipped: {exc}",
            tool_missing=True,
        )
    except Exception as exc:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        return GateExecResult(
            tool="comparator",
            exit_code=None,
            payload=None,
            note=f"comparator failed to run: {exc}",
            run_error=str(exc),
            elapsed_ms=elapsed_ms,
        )

    comp_batch = parse_gate(
        proc.returncode,
        proc.stdout or "",
        GateScope(
            check_id="chk_ext_comparator",
            check_kind="external.comparator",
            tool="comparator",
            target_ids=list(target_ids),
            required=True,
            elapsed_ms=elapsed_ms,
            stderr=proc.stderr or "",
            comparator_json=use_json,
            comparator_paranoid=paranoid,
        ),
    )
    note = _summarize_gate_batch("comparator", comp_batch, paranoid=paranoid)
    return GateExecResult(
        tool="comparator",
        exit_code=proc.returncode,
        payload=proc.stdout or "",
        stderr=proc.stderr or "",
        note=note,
        elapsed_ms=elapsed_ms,
        batch=comp_batch,
    )


def run_comparator_gate(
    config_path: Path,
    project_dir: Path,
    paranoid: bool = False,
    timeout_s: float = 180.0,
) -> tuple[list[tuple[str, Finding]], str]:
    """Invoke `lake comparator --config=<config.json>` (Lean 4.35+, fallback `lake exe comparator`)."""
    res = run_comparator_gate_result(config_path, project_dir, paranoid=paranoid, timeout_s=timeout_s)
    findings = comparator_scope_findings(res.batch) if res.batch else []
    return [("<comparator>", finding) for finding in findings], res.note


# ---------------------------------------------------------------------------
# Protocol 2.0 structured external gate parsing (contract v2 §3–4, R04)
# ---------------------------------------------------------------------------


def _normalize_tool_name(tool: str) -> str:
    low = tool.strip().lower().replace("_", "-")
    if low in ("safe-verify", "safeverify"):
        return "safeverify"
    if low in ("axiom-audit", "axiomaudit"):
        return "axiom-audit"
    if low in ("comparator", "lake-comparator", "nanoda"):
        return "comparator"
    return low


def _default_check_kind(tool: str) -> str:
    norm = _normalize_tool_name(tool).replace("-", "_")
    return f"external.{norm}"


def _attribute_external_name(
    decl_name: str,
    scope_target_ids: list[str],
    targets: Sequence[TargetRef],
) -> tuple[list[str], str | None, str | None]:
    """Resolve an external declaration name against known targets without guessing.

    Returns ``(target_ids, diag_code, diag_message)``.
    Unmatched or ambiguous names remain attached to ``scope_target_ids`` and emit a
    diagnostic pending C1 target resolution rather than attributing to the first declaration.
    """
    scope_set = set(scope_target_ids)
    if not decl_name or decl_name in ("<unknown>", "<comparator>"):
        return list(scope_target_ids), (
            "external_unmatched_target" if decl_name == "<unknown>" else None
        ), (
            f"external violation has unresolved target name {decl_name!r} (pending C1 resolution)"
            if decl_name == "<unknown>"
            else None
        )

    candidates = [t for t in targets if t.target_id in scope_set and t.full_name]
    exact = [t for t in candidates if t.full_name == decl_name]
    if len(exact) == 1:
        return [exact[0].target_id], None, None
    if len(exact) > 1:
        names = ", ".join(sorted(t.target_id for t in exact))
        return (
            list(scope_target_ids),
            "external_ambiguous_target",
            f"ambiguous external target {decl_name!r} matched multiple targets ({names}); pending C1 resolution",
        )

    suffix = [t for t in candidates if t.full_name and t.full_name.endswith("." + decl_name)]
    if len(suffix) == 1:
        return [suffix[0].target_id], None, None
    if len(suffix) > 1:
        names = ", ".join(sorted(f"{t.full_name} ({t.target_id})" for t in suffix))
        return (
            list(scope_target_ids),
            "external_ambiguous_target",
            f"ambiguous external short name {decl_name!r} matched {names}; pending C1 resolution",
        )

    return (
        list(scope_target_ids),
        "external_unmatched_target",
        f"unmatched external target name {decl_name!r} not found in scope; pending C1 resolution",
    )


def _extract_json_records(
    data: Any,
    keys: tuple[str, ...],
) -> tuple[list[Any] | None, str | None]:
    if isinstance(data, list):
        return data, None
    if isinstance(data, dict):
        for key in keys:
            if key in data:
                val = data[key]
                if isinstance(val, list):
                    return val, None
                return None, f"field {key!r} must be a list, got {type(val).__name__}"
        return None, f"JSON object missing expected collection key (one of {', '.join(keys)})"
    return None, f"expected JSON list or object, got {type(data).__name__}"


def _collect_axiom_strings(val: Any) -> tuple[list[str], bool] | None:
    """Return ``(non_empty_trimmed_strings, saw_blank_entry)`` or ``None`` if invalid type."""
    if isinstance(val, str):
        items = [val]
    elif isinstance(val, list) and all(isinstance(x, str) for x in val):
        items = val
    else:
        return None
    out: list[str] = []
    saw_blank = False
    for raw_item in items:
        trimmed = raw_item.strip()
        if not trimmed:
            saw_blank = True
            continue
        out.append(trimmed)
    return out, saw_blank


def _parse_single_axiom_record(rec: Any) -> tuple[str, Finding | None] | None:
    if not isinstance(rec, dict):
        return None
    has_recognized_key = any(
        k in rec for k in ("disallowed_axioms", "unapproved_axioms", "axioms", "status")
    )
    if not has_recognized_key:
        return None

    decl_raw = rec.get("declaration") if rec.get("declaration") is not None else rec.get("name")
    if decl_raw is None:
        decl_raw = rec.get("decl")
    if decl_raw is not None and not isinstance(decl_raw, str):
        return None
    decl = (decl_raw or "<unknown>").strip() or "<unknown>"

    bad: list[str] = []
    saw_blank = False
    for key in ("disallowed_axioms", "unapproved_axioms"):
        if key in rec and rec[key] is not None:
            collected = _collect_axiom_strings(rec[key])
            if collected is None:
                return None
            items, blank = collected
            saw_blank = saw_blank or blank
            for ax in items:
                if ax not in bad:
                    bad.append(ax)

    if "axioms" in rec and rec["axioms"] is not None:
        collected = _collect_axiom_strings(rec["axioms"])
        if collected is None:
            return None
        items, blank = collected
        saw_blank = saw_blank or blank
        for ax in items:
            if ax not in FOUNDATIONAL_AXIOMS and ax not in bad:
                bad.append(ax)

    status_raw = rec.get("status")
    if status_raw is not None and not isinstance(status_raw, str):
        return None
    status = (status_raw or "").strip().lower()
    if status and status not in _AXIOM_PASS_STATUSES and status not in _AXIOM_FAIL_STATUSES:
        return None
    if status_raw is not None and not status:
        saw_blank = True

    if bad or status in _AXIOM_FAIL_STATUSES:
        evidence = ", ".join(bad) if bad else status
        return (
            decl,
            Finding(
                rule_id="EXT-AXIOM",
                layer="L1-static",
                severity=Severity.CRITICAL,
                sci_dimension=SCIDimension.HYGIENE,
                sci_category="H-AxiomAuditViolation",
                title="External `axiom-audit` flagged unapproved axioms",
                detail="Reported by `lake exe axiom-audit --json`.",
                evidence=evidence,
                machine_verified=True,
            ),
        )
    if saw_blank:
        return None
    return ("", None)


def _parse_single_safeverify_record(rec: Any) -> tuple[str, Finding | None] | None:
    if not isinstance(rec, dict):
        return None
    has_recognized_key = any(k in rec for k in ("passed", "outcome", "status"))
    if not has_recognized_key:
        return None

    decl_raw = rec.get("name") if rec.get("name") is not None else rec.get("declaration")
    if decl_raw is not None and not isinstance(decl_raw, str):
        return None
    decl = (decl_raw or "<unknown>").strip() or "<unknown>"

    outcome_raw = rec.get("outcome") if rec.get("outcome") is not None else rec.get("status")
    if outcome_raw is not None and not isinstance(outcome_raw, str):
        return None
    outcome = (outcome_raw or "").strip().lower()

    passed = rec.get("passed")
    if passed is not None and not isinstance(passed, bool):
        return None

    if outcome_raw is not None and not outcome and passed is None:
        return None
    if outcome and outcome not in _SAFEVERIFY_PASS_OUTCOMES and outcome not in _SAFEVERIFY_FAIL_OUTCOMES:
        return None
    if passed is True and outcome in _SAFEVERIFY_FAIL_OUTCOMES:
        return None
    if passed is False and outcome in _SAFEVERIFY_PASS_OUTCOMES:
        return None

    if passed is False or outcome in _SAFEVERIFY_FAIL_OUTCOMES:
        msg_raw = rec.get("message") if rec.get("message") is not None else rec.get("reason")
        evidence = (str(msg_raw).strip() if msg_raw is not None else "") or outcome or "failed"
        return (
            decl,
            Finding(
                rule_id="EXT-SAFEVERIFY",
                layer="L1-static",
                severity=Severity.CRITICAL,
                sci_dimension=SCIDimension.HYGIENE,
                sci_category="H-SafeVerifyFailure",
                title="External `SafeVerify` rejected proof or statement fidelity",
                detail="Reported by `SafeVerify --save` replay verification.",
                evidence=evidence,
                machine_verified=True,
            ),
        )
    return ("", None)


def parse_gate(
    exit_code: int | None,
    payload: str | bytes | None,
    scope: GateScope,
) -> CheckBatch:
    """Parse an external gate invocation into a Protocol 2.0 :class:`CheckBatch`.

    Separates process execution status, payload parsing status, and violation attribution.
    Only a protocol-valid, complete empty output with exit code 0 yields a clean pass.
    External results never mint ``verified`` kernel proof receipts; facts are recorded as
    ``observed`` (valid parse) or ``unknown`` (missing/invalid/incomplete parse).
    """
    tool = _normalize_tool_name(scope.tool)
    check_kind = scope.check_kind or _default_check_kind(tool)
    target_ids = list(scope.target_ids)
    ctx_digest = scope.context_digest or canonical_digest(
        {"tool": tool, "check_id": scope.check_id, "targets": target_ids},
        namespace="external_gate",
    )
    diag_impact = DiagnosticImpact.INCOMPLETE if scope.required else DiagnosticImpact.NOTICE

    def _single_status_batch(
        *,
        status: CheckStatus,
        exec_source: ExecutionSource,
        reason_code: str | None,
        reasons: list[str],
        parse_status: ExternalParseStatus,
        verif: VerificationStatus,
        statement: str,
        attempts: int,
        diag_code: str | None = None,
        diag_msg: str | None = None,
    ) -> CheckBatch:
        ev_id = f"ev_{scope.check_id}_status"
        ev = Evidence(
            id=ev_id,
            check_id=scope.check_id,
            target_ids=target_ids,
            kind=EvidenceKind.EXTERNAL,
            claim=Claim(
                kind=ClaimKind.OBSERVED_FACT,
                statement=statement,
                subject_ids=target_ids,
            ),
            context_digest=ctx_digest,
            verification=verif,
            detail=ExternalDetail(
                tool=tool,
                version=scope.tool_version,
                return_code=exit_code,
                parse_status=parse_status,
            ),
        )
        chk = CheckRun(
            check_id=scope.check_id,
            check_kind=check_kind,
            target_ids=target_ids,
            layer=CheckLayer.EXTERNAL,
            required=scope.required,
            status=status,
            execution_source=exec_source,
            reason_code=reason_code,
            reasons=reasons,
            elapsed_ms=max(0, int(scope.elapsed_ms)),
            attempts=attempts,
            evidence_ids=[ev_id],
        )
        diags: list[Diagnostic] = []
        if diag_code and diag_msg:
            diags.append(
                Diagnostic(
                    code=diag_code,
                    message=diag_msg,
                    impact=diag_impact,
                    check_id=scope.check_id,
                    target_id=target_ids[0] if len(target_ids) == 1 else None,
                )
            )
        return CheckBatch(checks=[chk], evidence=[ev], errors=diags)

    # 1. Execution-level failures (tool missing / timeout / spawn error)
    if scope.tool_missing:
        msg = f"external tool {tool!r} is unavailable"
        return _single_status_batch(
            status=CheckStatus.INCOMPLETE,
            exec_source=ExecutionSource.NONE,
            reason_code="tool_missing",
            reasons=[msg],
            parse_status=ExternalParseStatus.ABSENT,
            verif=VerificationStatus.UNKNOWN,
            statement=msg,
            attempts=0,
            diag_code="external_tool_missing",
            diag_msg=msg,
        )
    if scope.timed_out:
        msg = f"external tool {tool!r} timed out"
        return _single_status_batch(
            status=CheckStatus.INCOMPLETE,
            exec_source=ExecutionSource.LIVE,
            reason_code="timeout",
            reasons=[msg],
            parse_status=ExternalParseStatus.ABSENT,
            verif=VerificationStatus.UNKNOWN,
            statement=msg,
            attempts=1,
            diag_code="external_timeout",
            diag_msg=msg,
        )
    if scope.run_error:
        msg = f"external tool {tool!r} execution error: {scope.run_error}"
        return _single_status_batch(
            status=CheckStatus.ERROR,
            exec_source=ExecutionSource.LIVE,
            reason_code="execution_error",
            reasons=[msg],
            parse_status=ExternalParseStatus.ABSENT,
            verif=VerificationStatus.UNKNOWN,
            statement=msg,
            attempts=1,
            diag_code="external_execution_error",
            diag_msg=msg,
        )

    # 2. Lake comparator (JSON reports or the legacy text protocol)
    if tool == "comparator":
        if exit_code is None:
            msg = "comparator returned no exit code"
            return _single_status_batch(
                status=CheckStatus.INCOMPLETE,
                exec_source=ExecutionSource.LIVE,
                reason_code="missing_exit_code",
                reasons=[msg],
                parse_status=ExternalParseStatus.ABSENT,
                verif=VerificationStatus.UNKNOWN,
                statement=msg,
                attempts=1,
                diag_code="external_missing_exit",
                diag_msg=msg,
            )
        stdout_text = (
            payload.decode("utf-8", errors="replace") if isinstance(payload, bytes) else (payload or "")
        )
        verdict = classify_comparator(
            stdout_text, scope.stderr, exit_code,
            expect_json=scope.comparator_json, paranoid=scope.comparator_paranoid,
        )
        if verdict.outcome == "accepted":
            return _single_status_batch(
                status=CheckStatus.COMPLETED,
                exec_source=ExecutionSource.LIVE,
                reason_code=None,
                reasons=[],
                parse_status=ExternalParseStatus.VALID,
                verif=VerificationStatus.OBSERVED,
                statement=verdict.message,
                attempts=1,
            )
        if verdict.outcome != "rejected":
            parse_status = ExternalParseStatus.INVALID if stdout_text.strip() else ExternalParseStatus.ABSENT
            if verdict.outcome == "preparation_failed":
                parse_status = ExternalParseStatus.VALID
            return _single_status_batch(
                status=CheckStatus.INCOMPLETE,
                exec_source=ExecutionSource.LIVE,
                reason_code=verdict.outcome,
                reasons=[verdict.message],
                parse_status=parse_status,
                verif=VerificationStatus.UNKNOWN,
                statement=verdict.message,
                attempts=1,
                diag_code=f"external_comparator_{verdict.outcome}",
                diag_msg=verdict.message,
            )
        fnd = _comparator_finding(verdict.message)
        ev_id = f"ev_{scope.check_id}_0"
        fid = f"fnd_{scope.check_id}_0"
        ev = Evidence(
            id=ev_id,
            check_id=scope.check_id,
            target_ids=target_ids,
            kind=EvidenceKind.EXTERNAL,
            claim=Claim(
                kind=ClaimKind.OBSERVED_FACT,
                statement=fnd.evidence or f"comparator exited {exit_code}",
                subject_ids=target_ids,
            ),
            context_digest=ctx_digest,
            verification=VerificationStatus.OBSERVED,
            detail=ExternalDetail(
                tool=tool,
                version=scope.tool_version,
                return_code=exit_code,
                parse_status=ExternalParseStatus.VALID,
            ),
        )
        fnd_v2 = FindingV2(
            finding_id=fid,
            check_id=scope.check_id,
            target_ids=target_ids,
            rule_id=fnd.rule_id,
            sci_dimension=fnd.sci_dimension,
            sci_category=fnd.sci_category,
            layer=CheckLayer.EXTERNAL,
            claim_kind=ClaimKind.OBSERVED_FACT,
            evidence_ids=[ev_id],
            severity=fnd.severity,
            title=fnd.title,
            detail=fnd.detail + (f" [evidence: {fnd.evidence}]" if fnd.evidence else ""),
            location=None,
        )
        chk = CheckRun(
            check_id=scope.check_id,
            check_kind=check_kind,
            target_ids=target_ids,
            layer=CheckLayer.EXTERNAL,
            required=scope.required,
            status=CheckStatus.COMPLETED,
            execution_source=ExecutionSource.LIVE,
            elapsed_ms=max(0, int(scope.elapsed_ms)),
            attempts=1,
            evidence_ids=[ev_id],
        )
        return CheckBatch(checks=[chk], evidence=[ev], findings=[fnd_v2])

    # 3. JSON-protocol gates (`axiom-audit`, `safeverify`)
    raw_empty = payload is None or (
        (payload.decode("utf-8", errors="replace") if isinstance(payload, bytes) else payload).strip() == ""
    )
    if raw_empty:
        if exit_code is not None and exit_code != 0:
            msg = f"external tool {tool!r} exited {exit_code} with empty output"
            return _single_status_batch(
                status=CheckStatus.ERROR,
                exec_source=ExecutionSource.LIVE,
                reason_code="nonzero_exit",
                reasons=[msg],
                parse_status=ExternalParseStatus.ABSENT,
                verif=VerificationStatus.UNKNOWN,
                statement=msg,
                attempts=1,
                diag_code="external_nonzero_exit",
                diag_msg=msg,
            )
        msg = f"external tool {tool!r} returned empty payload (exit {exit_code})"
        return _single_status_batch(
            status=CheckStatus.INCOMPLETE,
            exec_source=ExecutionSource.LIVE,
            reason_code="empty_payload",
            reasons=[msg],
            parse_status=ExternalParseStatus.ABSENT,
            verif=VerificationStatus.UNKNOWN,
            statement=msg,
            attempts=1,
            diag_code="external_empty_payload",
            diag_msg=msg,
        )

    assert payload is not None
    try:
        data = parse_json_no_duplicates(payload)
    except ContractValidationError as exc:
        msg = f"external tool {tool!r} emitted malformed JSON: {exc}"
        return _single_status_batch(
            status=CheckStatus.INCOMPLETE,
            exec_source=ExecutionSource.LIVE,
            reason_code="invalid_json",
            reasons=[msg],
            parse_status=ExternalParseStatus.INVALID,
            verif=VerificationStatus.UNKNOWN,
            statement=msg,
            attempts=1,
            diag_code="external_invalid_json",
            diag_msg=msg,
        )

    expected_keys = _SAFEVERIFY_KEYS if tool == "safeverify" else _AXIOM_AUDIT_KEYS
    records, schema_err = _extract_json_records(data, expected_keys)
    if records is None:
        msg = f"external tool {tool!r} emitted invalid JSON schema: {schema_err}"
        return _single_status_batch(
            status=CheckStatus.INCOMPLETE,
            exec_source=ExecutionSource.LIVE,
            reason_code="invalid_schema",
            reasons=[msg],
            parse_status=ExternalParseStatus.INVALID,
            verif=VerificationStatus.UNKNOWN,
            statement=msg,
            attempts=1,
            diag_code="external_invalid_schema",
            diag_msg=msg,
        )

    parser_fn = _parse_single_safeverify_record if tool == "safeverify" else _parse_single_axiom_record
    parsed_violations: list[tuple[str, Finding]] = []
    malformed_count = 0
    for rec in records:
        parsed = parser_fn(rec)
        if parsed is None:
            malformed_count += 1
            continue
        decl_name, finding = parsed
        if finding is not None:
            parsed_violations.append((decl_name, finding))

    parse_status = (
        ExternalParseStatus.PARTIAL if malformed_count > 0 else ExternalParseStatus.VALID
    )

    ev_list: list[Evidence] = []
    fnd_list: list[FindingV2] = []
    diags: list[Diagnostic] = []
    ev_ids: list[str] = []

    if malformed_count > 0:
        diags.append(
            Diagnostic(
                code="external_partial_parse",
                message=f"external tool {tool!r} returned {malformed_count} malformed record(s); valid findings retained",
                impact=diag_impact,
                check_id=scope.check_id,
                target_id=target_ids[0] if len(target_ids) == 1 else None,
            )
        )

    for idx, (decl_name, finding) in enumerate(parsed_violations):
        attr_targets, attr_code, attr_msg = _attribute_external_name(
            decl_name, target_ids, scope.targets
        )
        if attr_code and attr_msg:
            diags.append(
                Diagnostic(
                    code=attr_code,
                    message=attr_msg,
                    impact=diag_impact,
                    check_id=scope.check_id,
                    target_id=attr_targets[0] if len(attr_targets) == 1 else None,
                )
            )
        ev_id = f"ev_{scope.check_id}_{idx}"
        fid = f"fnd_{scope.check_id}_{idx}"
        base_stmt = (finding.evidence or finding.title).strip() or finding.rule_id
        stmt = (
            f"{decl_name}: {base_stmt}"
            if decl_name and decl_name != "<comparator>"
            else base_stmt
        )
        ev_list.append(
            Evidence(
                id=ev_id,
                check_id=scope.check_id,
                target_ids=attr_targets,
                kind=EvidenceKind.EXTERNAL,
                claim=Claim(
                    kind=ClaimKind.OBSERVED_FACT,
                    statement=stmt,
                    subject_ids=attr_targets,
                ),
                context_digest=ctx_digest,
                verification=VerificationStatus.OBSERVED,
                detail=ExternalDetail(
                    tool=tool,
                    version=scope.tool_version,
                    return_code=exit_code,
                    parse_status=parse_status,
                ),
            )
        )
        ev_ids.append(ev_id)
        pending_note = f" [unattributed external name: {decl_name}]" if attr_code else ""
        fnd_list.append(
            FindingV2(
                finding_id=fid,
                check_id=scope.check_id,
                target_ids=attr_targets,
                rule_id=finding.rule_id,
                sci_dimension=finding.sci_dimension,
                sci_category=finding.sci_category,
                layer=CheckLayer.EXTERNAL,
                claim_kind=ClaimKind.OBSERVED_FACT,
                evidence_ids=[ev_id],
                severity=finding.severity,
                title=finding.title,
                detail=finding.detail
                + (f" [evidence: {finding.evidence}]" if finding.evidence else "")
                + pending_note,
                location=None,
            )
        )

    # Record a summary external observation when there were zero violations
    if not ev_list:
        ev_id = f"ev_{scope.check_id}_summary"
        stmt = (
            f"{tool} returned valid empty result (exit {exit_code})"
            if malformed_count == 0 and exit_code == 0
            else f"{tool} returned 0 valid violations (exit {exit_code}, malformed={malformed_count})"
        )
        ev_list.append(
            Evidence(
                id=ev_id,
                check_id=scope.check_id,
                target_ids=target_ids,
                kind=EvidenceKind.EXTERNAL,
                claim=Claim(
                    kind=ClaimKind.OBSERVED_FACT,
                    statement=stmt,
                    subject_ids=target_ids,
                ),
                context_digest=ctx_digest,
                verification=(
                    VerificationStatus.OBSERVED
                    if (parse_status == ExternalParseStatus.VALID and exit_code == 0)
                    else VerificationStatus.UNKNOWN
                ),
                detail=ExternalDetail(
                    tool=tool,
                    version=scope.tool_version,
                    return_code=exit_code,
                    parse_status=parse_status,
                ),
            )
        )
        ev_ids.append(ev_id)

    reasons: list[str] = []
    reason_code: str | None = None
    if malformed_count > 0:
        status = CheckStatus.INCOMPLETE
        reason_code = "partial_parse"
        reasons.append(f"{malformed_count} malformed record(s) rejected")
    elif exit_code is None:
        status = CheckStatus.INCOMPLETE
        reason_code = "missing_exit_code"
        reasons.append(f"external tool {tool!r} returned no exit code")
        diags.append(
            Diagnostic(
                code="external_missing_exit",
                message=reasons[-1],
                impact=diag_impact,
                check_id=scope.check_id,
                target_id=target_ids[0] if len(target_ids) == 1 else None,
            )
        )
    elif exit_code != 0 and not parsed_violations:
        status = CheckStatus.ERROR
        reason_code = "nonzero_exit"
        reasons.append(f"external tool {tool!r} exited {exit_code} without valid violation entries")
        diags.append(
            Diagnostic(
                code="external_nonzero_exit",
                message=reasons[-1],
                impact=diag_impact,
                check_id=scope.check_id,
                target_id=target_ids[0] if len(target_ids) == 1 else None,
            )
        )
    else:
        status = CheckStatus.COMPLETED

    chk = CheckRun(
        check_id=scope.check_id,
        check_kind=check_kind,
        target_ids=target_ids,
        layer=CheckLayer.EXTERNAL,
        required=scope.required,
        status=status,
        execution_source=ExecutionSource.LIVE,
        reason_code=reason_code,
        reasons=reasons,
        elapsed_ms=max(0, int(scope.elapsed_ms)),
        attempts=1,
        evidence_ids=ev_ids,
    )
    return CheckBatch(checks=[chk], evidence=ev_list, findings=fnd_list, errors=diags)
