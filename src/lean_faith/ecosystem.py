"""Zero-reinvention ecosystem composers for `axiom-audit --json` and `SafeVerify --save`."""

from __future__ import annotations

import contextlib
import json
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from lean_faith.ir import Finding, SCIDimension, Severity


def parse_axiom_audit_json(raw_json: str) -> list[tuple[str, Finding]]:
    """Parse `lake exe axiom-audit --json` output into `(decl_name, Finding)` pairs."""
    try:
        data = json.loads(raw_json)
    except json.JSONDecodeError:
        return []

    records: list[dict[str, Any]] = []
    if isinstance(data, list):
        records = [x for x in data if isinstance(x, dict)]
    elif isinstance(data, dict):
        for key in ("violations", "failures", "declarations", "results"):
            if isinstance(data.get(key), list):
                records = [x for x in data[key] if isinstance(x, dict)]
                break

    out: list[tuple[str, Finding]] = []
    for rec in records:
        decl = str(rec.get("declaration") or rec.get("name") or rec.get("decl") or "<unknown>")
        bad = rec.get("disallowed_axioms") or rec.get("unapproved_axioms") or rec.get("axioms") or []
        if isinstance(bad, str):
            bad = [bad]
        status = str(rec.get("status") or "").lower()
        if bad or status in ("fail", "failed", "violation"):
            out.append(
                (
                    decl,
                    Finding(
                        rule_id="EXT-AXIOM",
                        layer="L1-static",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.HYGIENE,
                        sci_category="H-AxiomAuditViolation",
                        title="External `axiom-audit` flagged unapproved axioms",
                        detail="Reported by `lake exe axiom-audit --json`.",
                        evidence=", ".join(str(a) for a in bad) if bad else status,
                        machine_verified=True,
                    ),
                )
            )
    return out


def run_axiom_audit_gate(project_dir: Path, timeout_s: float = 90.0) -> tuple[list[tuple[str, Finding]], str]:
    """Run `lake exe axiom-audit --json` if installed in `project_dir`."""
    if shutil.which("lake") is None:
        return [], "axiom-audit skipped: `lake` not found on PATH."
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
    except Exception as exc:
        return [], f"axiom-audit failed to run: {exc}"

    findings = parse_axiom_audit_json(proc.stdout)
    if proc.returncode == 0 and not findings:
        return [], "axiom-audit: PASS (0 disallowed axioms)."
    if findings:
        return findings, f"axiom-audit: {len(findings)} violation(s) imported into report."
    return [], f"axiom-audit exited {proc.returncode}: {(proc.stderr or proc.stdout).strip()[:200]}"


def parse_safeverify_json(raw_json: str) -> list[tuple[str, Finding]]:
    """Parse `SafeVerify --save <file>` JSON output into `(decl_name, Finding)` pairs."""
    try:
        data = json.loads(raw_json)
    except json.JSONDecodeError:
        return []

    records: list[dict[str, Any]] = []
    if isinstance(data, list):
        records = [x for x in data if isinstance(x, dict)]
    elif isinstance(data, dict):
        for key in ("results", "outcomes", "declarations", "checks"):
            if isinstance(data.get(key), list):
                records = [x for x in data[key] if isinstance(x, dict)]
                break

    out: list[tuple[str, Finding]] = []
    for rec in records:
        decl = str(rec.get("name") or rec.get("declaration") or "<unknown>")
        outcome = str(rec.get("outcome") or rec.get("status") or "").lower()
        passed = rec.get("passed")
        if passed is False or (outcome and outcome not in ("passed", "ok", "success", "checkpassed")):
            out.append(
                (
                    decl,
                    Finding(
                        rule_id="EXT-SAFEVERIFY",
                        layer="L1-static",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.HYGIENE,
                        sci_category="H-SafeVerifyFailure",
                        title="External `SafeVerify` rejected proof or statement fidelity",
                        detail="Reported by `SafeVerify --save` replay verification.",
                        evidence=str(rec.get("message") or rec.get("reason") or outcome),
                        machine_verified=True,
                    ),
                )
            )
    return out


def run_safeverify_gate(
    spec_file: Path,
    target_file: Path,
    project_dir: Path,
    timeout_s: float = 120.0,
) -> tuple[list[tuple[str, Finding]], str]:
    """Invoke `lake exe safe_verify <spec> <target> --save <tmp.json>` if installed."""
    if shutil.which("lake") is None:
        return [], "SafeVerify skipped: `lake` not found on PATH."
    tmp_path: Path | None = None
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
        if tmp_path.exists() and tmp_path.stat().st_size > 0:
            findings = parse_safeverify_json(tmp_path.read_text(encoding="utf-8", errors="replace"))
            note = (
                "SafeVerify: PASS."
                if not findings and proc.returncode == 0
                else f"SafeVerify: {len(findings)} failure(s) imported into report."
            )
            return findings, note
        return [], f"SafeVerify exited {proc.returncode}: {(proc.stderr or proc.stdout).strip()[:200]}"
    except Exception as exc:
        return [], f"SafeVerify failed to run: {exc}"
    finally:
        if tmp_path is not None and tmp_path.exists():
            with contextlib.suppress(OSError):
                tmp_path.unlink()


def parse_comparator_output(stdout: str, stderr: str, returncode: int) -> list[tuple[str, Finding]]:
    """Parse `lake comparator` / `nanoda` replay output into `(decl_name, Finding)` pairs."""
    if returncode == 0:
        return []
    combined = (stderr + "\n" + stdout).strip()
    excerpt_lines = [ln.strip() for ln in combined.splitlines() if ln.strip()][-6:]
    evidence = " | ".join(excerpt_lines)[:400] if excerpt_lines else f"exit code {returncode}"
    return [
        (
            "<comparator>",
            Finding(
                rule_id="EXT-COMPARATOR",
                layer="L1-static",
                severity=Severity.CRITICAL,
                sci_dimension=SCIDimension.HYGIENE,
                sci_category="H-IndependentKernelFailure",
                title="External `lake comparator` / `nanoda` independent kernel check failed",
                detail=(
                    "Independent kernel replay (`lake comparator` / `nanoda`) rejected the "
                    "solution environment, axioms, or declaration equivalence."
                ),
                evidence=evidence,
                machine_verified=True,
            ),
        )
    ]


def run_comparator_gate(
    config_path: Path,
    project_dir: Path,
    paranoid: bool = False,
    timeout_s: float = 180.0,
) -> tuple[list[tuple[str, Finding]], str]:
    """Invoke `lake comparator --config=<config.json>` (Lean 4.35+, fallback `lake exe comparator`)."""
    if shutil.which("lake") is None:
        return [], "comparator skipped: `lake` not found on PATH."
    cfg_abs = config_path.resolve()
    if not cfg_abs.is_file():
        return [], f"comparator skipped: config file not found ({cfg_abs})."

    cmd = ["lake", "comparator", f"--config={cfg_abs}"]
    if paranoid:
        cmd.append("--paranoid")
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(project_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
        # Fallback for Lean < 4.35 where comparator is a standalone Lake executable
        combined_err = (proc.stderr or "") + (proc.stdout or "")
        if proc.returncode != 0 and "unknown command 'comparator'" in combined_err.lower():
            fallback_cmd = ["lake", "exe", "comparator", str(cfg_abs)]
            proc = subprocess.run(
                fallback_cmd,
                cwd=str(project_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout_s,
            )
    except Exception as exc:
        return [], f"comparator failed to run: {exc}"

    findings = parse_comparator_output(proc.stdout, proc.stderr, proc.returncode)
    if proc.returncode == 0:
        mode_tag = " (--paranoid)" if paranoid else ""
        return [], f"comparator{mode_tag}: PASS (independent kernel replay verified)."
    return findings, f"comparator: FAILED (exit {proc.returncode})."
