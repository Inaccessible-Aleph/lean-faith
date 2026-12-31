"""P1.3 / B1: Target-bound kernel-certified refutation verifier (`LSG301`) & fix re-auditor.

1. Contract v2 Candidate Verification (`verify_candidate`):
   Binds candidate proofs or concrete witness assignments directly to the target declaration's
   original type `P` inside the elaborated Lean 4 environment (`Extract.lean` `verify_negation`),
   fixing the goal strictly as `¬ P`. Enforces definitional equality, closedness (zero mvars/fvars),
   acyclicity (no borrowing of the target declaration), strict transitive axiom purity, and
   independent kernel replay (`addDeclCore`). Returns a standalone `CheckBatch` with a
   `ProofReceipt` and emits `LSG301` ONLY when the negation proof is fully qualified.

2. Witness Lifting (`verify_witness_with_receipt` / `lift_witness_to_lean_refutation`):
   Attempts to verify an LLM or numerical witness through `verify_candidate` (1. supplied Lean
   example, 2. concrete assignments with premise checking, 3. general negation tactic search
   which NEVER claims unverified concrete witness values).

3. Minimal Correction Re-Audit (`recheck_suggested_fix`):
   When `--suggest-fix` is active and Layer 3 outputs a repaired Lean 4 proposition, synthesizes
   a minimal unified diff AND compiles the repaired statement through Layers 0-2.
"""

from __future__ import annotations

import contextlib
import difflib
import hashlib
import os
import re
import tempfile
import threading
from collections.abc import Callable
from pathlib import Path

from pydantic import BaseModel, ConfigDict

from lean_faith.audit_result import (
    Binding,
    Candidate,
    CheckBatch,
    CheckLayer,
    CheckRun,
    CheckStatus,
    Claim,
    ClaimKind,
    Diagnostic,
    DiagnosticImpact,
    Evidence,
    EvidenceKind,
    ExecutionSource,
    FindingV2,
    Policy,
    ProofDetail,
    ProofReceipt,
    RetentionPolicy,
    TargetKind,
    TargetRef,
    VerificationStatus,
    canonical_digest,
    make_declaration_ref,
    normalize_rel_path,
)
from lean_faith.config import ProjectConfig
from lean_faith.dynamic_probes import _extract_module_open_prefix, run_dynamic_probes_batch
from lean_faith.ir import (
    FOUNDATIONAL_AXIOMS,
    DeclIR,
    DivergingWitness,
    FixRecheckResult,
    SCIDimension,
    Severity,
)
from lean_faith.lean_runner import (
    VerifyNegationResult,
    extract_file_ir,
    find_lake_root,
    run_lean_snippet,
    sanitize_lean_source_for_probe,
    verify_negation_in_lean,
    worker_enabled,
)
from lean_faith.static_rules import evaluate_static_rules

_FORBIDDEN_SNIPPET_RE = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|csimp)\b")
_ASSIGN_RE = re.compile(
    r"([^\W\d][\w'\u2070-\u209f\u00b2\u00b3\u00b9]*)\s*=\s*"
    r"("
    r"\[[^\]]*\]"
    r"|\(\s*-?\d+(?:/\d+)?\s*(?:,\s*-?\d+(?:/\d+)?\s*)+\)"
    r"|some\s+(?:\([^)]+\)|-?\d+(?:/\d+)?|true|false|\[\]|none)"
    r"|none"
    r"|∅"
    r'|"(?:[^"\\]|\\.)*"'
    r"|-?\d+(?:/\d+)?"
    r"|true|false"
    r")",
    re.IGNORECASE,
)
_STRICT_AXIOMS = FOUNDATIONAL_AXIOMS
_CAND_THM_NAME = "_lf_verify_cand"
_WITNESS_THM_NAME = "_lf_witness_check"
_GENERAL_THM_NAME = "_lf_general_neg"


class VerifyEnv(BaseModel):
    """Execution environment passed to :func:`verify_candidate`."""

    model_config = ConfigDict(arbitrary_types_allowed=True)

    file_path: Path | None = None
    decl: DeclIR | None = None
    check_id: str = "verify"
    required: bool = True
    enabled: bool = True
    timeout_s: float = 15.0
    allow_meta_exec: bool = False
    lake_root: Path | None = None
    artifact_dir: Path | None = None
    artifact_root: Path | None = None
    retention: RetentionPolicy = RetentionPolicy.REPLAY_ALLOWED
    expected_source_digest: str | None = None
    source_bytes: bytes | None = None
    proof_policy_digest: str | None = None
    allowed_axioms: frozenset[str] = FOUNDATIONAL_AXIOMS
    resolved_member_ids: frozenset[str] | None = None
    use_worker: bool | None = None
    lean_verifier: Callable[..., VerifyNegationResult] | None = None
    evidence_id: str | None = None
    finding_id: str | None = None
    sci_category: str = "S-SemanticDivergence"
    sci_dimension: SCIDimension = SCIDimension.SEMANTIC
    summary: str = ""
    general_negation_only: bool = False


def _axioms_are_pure(stdout: str, decl_name: str) -> bool:
    """Confirm `#print axioms <decl_name>` appeared AND reports zero `sorryAx`/untrusted axioms."""
    if not stdout or "sorryAx" in stdout or "Lean.ofReduceBool" in stdout or "Lean.trustCompiler" in stdout:
        return False
    for line in stdout.splitlines():
        if decl_name in line and "does not depend on any axioms" in line:
            return True
        if decl_name in line and "depends on axioms:" in line:
            m = re.search(r"\[([^\]]*)\]", line)
            if not m:
                return False
            axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
            return all(ax in _STRICT_AXIOMS for ax in axs)
    return False


def _format_witness_arg(raw_v: str) -> str:
    val = raw_v.strip()
    low = val.lower()
    if low in ("true", "false", "none"):
        return low
    if val.startswith("[") or val.startswith("(") or val.startswith('"') or val == "∅":
        return val
    if low.startswith("some "):
        inner = val[5:].strip()
        if ("-" in inner or "/" in inner) and not inner.startswith("("):
            inner = f"({inner})"
        return f"(some {inner})"
    if "-" in val or "/" in val or " " in val:
        return f"({val})"
    return val


def _extract_witness_call_args(decl: DeclIR, witness_text: str) -> list[str]:
    """Match concrete Lean values (Int/Nat/Rat/Bool/List/Option/Tuple/String/EmptySet) to explicit binders."""
    found = {m.group(1): m.group(2) for m in _ASSIGN_RE.finditer(witness_text or "")}
    if not found:
        return []
    args: list[str] = []
    matched_any_val = False
    for b in decl.binders:
        if b.binderKind in ("implicit", "strict_implicit", "inst_implicit") or b.isInstance:
            continue
        if b.isProp:
            args.append("?_")
            continue
        if b.name in found:
            args.append(_format_witness_arg(found[b.name]))
            matched_any_val = True
        else:
            return []
    return args if matched_any_val else []


def _extract_witness_bindings(decl: DeclIR, witness_text: str) -> list[Binding]:
    """Extract structured ``Binding`` assignments indexed against ``decl.binders``."""
    found = {m.group(1): m.group(2) for m in _ASSIGN_RE.finditer(witness_text or "")}
    if not found:
        return []
    bindings: list[Binding] = []
    for idx, b in enumerate(decl.binders):
        if b.binderKind in ("implicit", "strict_implicit", "inst_implicit") or b.isInstance or b.isProp:
            continue
        if b.name in found:
            bindings.append(Binding(binder_index=idx, term=_format_witness_arg(found[b.name])))
        else:
            return []
    return bindings


def _compute_policy_digest(env: VerifyEnv, policy: Policy | None) -> str:
    if env.proof_policy_digest:
        return env.proof_policy_digest
    return canonical_digest(
        {
            "allowed_axioms": sorted(env.allowed_axioms),
            "forbid_sorry": True,
            "require_replay": True,
            "policy_version": policy.version if policy is not None else "1.0",
        },
        namespace="proof_policy",
    )


def _normalize_candidate_snippet(raw_snippet: str, open_prefix: str) -> tuple[str, str | None]:
    """Normalize a candidate Lean snippet into a named declaration checkable in Extract.lean."""
    raw_ex = raw_snippet.strip()
    cand_name: str | None = None
    if re.match(r"^example\b", raw_ex):
        cand_name = _CAND_THM_NAME
        checked = re.sub(r"^example\b", f"theorem {cand_name}", raw_ex, count=1)
    elif re.match(r"^private\s+(?:theorem|lemma)\s+", raw_ex):
        cand_name = None
        checked = raw_ex
    else:
        m_thm = re.match(r"^(?:theorem|lemma|def)\s+([^\s:(\[{]+)", raw_ex)
        cand_name = m_thm.group(1) if m_thm else None
        checked = raw_ex
    body = (
        "set_option maxHeartbeats 50000\n"
        "set_option maxRecDepth 512\n"
        f"{open_prefix}{checked}\n"
    )
    return body, cand_name


def _validate_witness_assignments(
    decl: DeclIR,
    assignments: list[Binding],
) -> tuple[list[dict[str, object]] | None, str | None, str | None]:
    """Enforce strict 1-to-1 bijection between assignments and explicit non-Prop data binders."""
    if not decl.binders:
        return None, "witness_binder_out_of_range", "Declaration has no binders to bind concrete witness assignments."

    expected_data_indices = [
        idx
        for idx, b in enumerate(decl.binders)
        if not (
            b.binderKind in ("implicit", "strict_implicit", "inst_implicit")
            or b.isInstance
            or b.isProp
        )
    ]
    if not expected_data_indices:
        return None, "no_explicit_data_binders", "Declaration has no explicit non-Prop data binders."

    seen: dict[int, str] = {}
    for item in assignments:
        idx = item.binder_index
        term = item.term.strip()
        if not term:
            return None, "empty_witness_term", f"Empty witness term for binder_index={idx}."
        if idx < 0 or idx >= len(decl.binders):
            return (
                None,
                "witness_binder_out_of_range",
                f"Witness binder_index={idx} is out of range for {len(decl.binders)} declaration binders.",
            )
        if idx in seen:
            return (
                None,
                "duplicate_witness_binder",
                f"Duplicate witness assignment for binder_index={idx}.",
            )
        b = decl.binders[idx]
        if b.isProp:
            return (
                None,
                "witness_assigns_prop_binder",
                f"Binder {idx} ({b.name}) is a Prop premise and cannot be assigned as a data witness.",
            )
        if b.binderKind in ("implicit", "strict_implicit", "inst_implicit") or b.isInstance:
            return (
                None,
                "witness_assigns_non_explicit_binder",
                f"Binder {idx} ({b.name}) is {b.binderKind} and cannot be assigned as an explicit data witness.",
            )
        seen[idx] = term

    missing = [idx for idx in expected_data_indices if idx not in seen]
    if missing:
        names = ", ".join(f"{idx} ({decl.binders[idx].name})" for idx in missing)
        return None, "missing_witness_binder", f"Missing witness assignment for explicit data binder(s): {names}."

    canonical = [
        {"binder_index": idx, "name": decl.binders[idx].name, "term": seen[idx]}
        for idx in expected_data_indices
    ]
    return canonical, None, None


def _build_assignment_snippet(
    decl: DeclIR,
    assignments: list[Binding],
    open_prefix: str,
    uses_mathlib: bool,
) -> tuple[str | None, str | None, str | None, list[dict[str, object]] | None]:
    """Build a Lean theorem proving ``¬ P`` using strictly validated, parenthesized ``assignments``."""
    prop_expr = (decl.probeType or decl.prettyType).strip()
    if not prop_expr or len(prop_expr) > 2000:
        return None, "statement_unavailable", "Statement unavailable or too large for concrete witness lifting.", None

    canonical, err_code, err_msg = _validate_witness_assignments(decl, assignments)
    if canonical is None:
        return None, err_code or "invalid_witness_assignments", err_msg, None

    by_idx = {int(entry["binder_index"]): str(entry["term"]) for entry in canonical}
    args: list[str] = []
    for idx, b in enumerate(decl.binders):
        if b.binderKind in ("implicit", "strict_implicit", "inst_implicit") or b.isInstance:
            continue
        if b.isProp:
            args.append("?_")
            continue
        args.append(f"({by_idx[idx]})")

    app_args = " ".join(args)
    tactic = (
        "first | norm_num | linarith | decide | omega | (simp_all; done) | grind"
        if uses_mathlib
        else "first | decide | omega | (simp_all; done) | grind"
    )
    snippet = (
        "set_option maxHeartbeats 50000\n"
        "set_option maxRecDepth 512\n"
        f"{open_prefix}"
        f"theorem {_WITNESS_THM_NAME} : ¬ ({prop_expr}) := by\n"
        "  intro _lf_h\n"
        f"  refine absurd (_lf_h {app_args}) ?_ <;> {tactic}\n"
    )
    return snippet, None, None, canonical


def _build_general_negation_snippet(
    decl: DeclIR,
    open_prefix: str,
    uses_mathlib: bool,
) -> tuple[str | None, str | None]:
    prop_expr = (decl.probeType or decl.prettyType).strip()
    if not prop_expr or len(prop_expr) > 2000:
        return None, "Statement unavailable or too large for automatic refutation lifting."
    tactic = (
        "first | (omega) | (decide) | (norm_num) | (linarith) | (simp_all; done) | (grind)"
        if uses_mathlib
        else "first | (omega) | (decide) | (simp_all; done) | (grind)"
    )
    snippet = (
        "set_option maxHeartbeats 50000\n"
        "set_option maxRecDepth 512\n"
        f"{open_prefix}"
        f"theorem {_GENERAL_THM_NAME} : ¬ ({prop_expr}) := by\n"
        "  intro _lf_h\n"
        f"  {tactic}\n"
    )
    return snippet, None


def _make_ids(check_id: str, candidate_id: str, target_id: str, env: VerifyEnv) -> tuple[str, str]:
    suffix = canonical_digest(
        {"check_id": check_id, "candidate_id": candidate_id, "target_id": target_id},
        namespace="verify_ids",
    ).split(":", 1)[1][:12]
    ev_id = env.evidence_id or f"ev_verify_{suffix}"
    f_id = env.finding_id or f"f_lsg301_{suffix}"
    return ev_id, f_id


def _incomplete_batch(
    *,
    env: VerifyEnv,
    target_id: str,
    ev_id: str,
    reason_code: str,
    message: str,
    execution_source: ExecutionSource = ExecutionSource.NONE,
    attempts: int = 0,
    elapsed_ms: int = 0,
    candidate_digest: str | None = None,
    obligation: str = "¬ P",
    status: CheckStatus = CheckStatus.INCOMPLETE,
    verification: VerificationStatus = VerificationStatus.UNKNOWN,
    proof: ProofReceipt | None = None,
    context_digest: str,
    required: bool | None = None,
) -> CheckBatch:
    eff_required = env.required if required is None else required
    if status == CheckStatus.DISABLED:
        eff_required = False
    chk = CheckRun(
        check_id=env.check_id,
        check_kind="verify_negation",
        target_ids=[target_id],
        layer=CheckLayer.L3_WITNESS,
        required=eff_required,
        status=status,
        execution_source=execution_source,
        reason_code=reason_code,
        reasons=[message],
        elapsed_ms=max(0, elapsed_ms),
        attempts=attempts,
        evidence_ids=[ev_id],
    )
    ev = Evidence(
        id=ev_id,
        check_id=env.check_id,
        target_ids=[target_id],
        kind=EvidenceKind.KERNEL,
        claim=Claim(
            kind=ClaimKind.NEGATION,
            statement=message,
            goal_digest=proof.goal_digest if proof is not None else None,
            subject_ids=[target_id],
        ),
        context_digest=context_digest,
        verification=verification,
        proof=proof,
        detail=ProofDetail(
            candidate_digest=candidate_digest,
            obligation=obligation,
            failure_code=reason_code or None,
        ),
    )
    errors: list[Diagnostic] = []
    if status in (CheckStatus.INCOMPLETE, CheckStatus.ERROR):
        errors.append(
            Diagnostic(
                code=reason_code,
                message=message,
                impact=DiagnosticImpact.INCOMPLETE,
                target_id=target_id,
                check_id=env.check_id,
            )
        )
    return CheckBatch(checks=[chk], evidence=[ev], findings=[], errors=errors)


_ARTIFACT_LOCKS_GUARD = threading.Lock()
_ARTIFACT_LOCKS: dict[str, threading.Lock] = {}


def _get_artifact_lock(path_key: str) -> threading.Lock:
    with _ARTIFACT_LOCKS_GUARD:
        lock = _ARTIFACT_LOCKS.get(path_key)
        if lock is None:
            lock = threading.Lock()
            _ARTIFACT_LOCKS[path_key] = lock
        return lock


def _canonical_path(path: Path) -> Path:
    """Resolve ``path`` and strip Windows extended-length prefixes for stable comparisons."""
    resolved = path.resolve(strict=False)
    if os.name == "nt":
        raw = str(resolved)
        if raw.startswith("\\\\?\\UNC\\"):
            return Path("\\\\" + raw[8:])
        if raw.startswith("\\\\?\\"):
            return Path(raw[4:])
    return resolved


def _persist_proof_artifact(
    env: VerifyEnv,
    *,
    goal_digest: str = "",
    snippet: str,
) -> tuple[str | None, str | None]:
    """Persist replayable proof text addressed by full proof-content SHA-256.

    Validates artifact_dir containment inside artifact_root before touching the
    filesystem, writes atomically via a same-directory temp file + fsync, and is
    strictly idempotent when an identical content-addressed artifact already exists.
    """
    del goal_digest  # Retained for caller compatibility; identity is full content SHA-256.
    if env.retention != RetentionPolicy.REPLAY_ALLOWED:
        return None, None
    if env.artifact_dir is None:
        return None, None

    root_candidate = env.artifact_root or (
        env.file_path.parent if env.file_path is not None else env.artifact_dir
    )
    root = _canonical_path(root_candidate)
    art_dir = _canonical_path(env.artifact_dir)
    try:
        art_dir.relative_to(root)
    except ValueError:
        return None, None

    payload = snippet.encode("utf-8")
    hex_digest = hashlib.sha256(payload).hexdigest()
    digest = f"sha256:{hex_digest}"
    filename = f"negation_{hex_digest}.lean"
    raw_art_path = art_dir / filename
    try:
        resolved_art_path = _canonical_path(raw_art_path)
        resolved_art_path.relative_to(root)
        rel = normalize_rel_path(raw_art_path.relative_to(root).as_posix())
    except ValueError:
        return None, None

    with _get_artifact_lock(os.path.normcase(str(raw_art_path))):
        # Re-canonicalize under lock to close concurrent mkdir/symlink TOCTOU races.
        root = _canonical_path(root_candidate)
        art_dir = _canonical_path(env.artifact_dir)
        raw_art_path = art_dir / filename
        try:
            art_dir.relative_to(root)
            resolved_art_path = _canonical_path(raw_art_path)
            resolved_art_path.relative_to(root)
            rel = normalize_rel_path(raw_art_path.relative_to(root).as_posix())
        except ValueError:
            return None, None
        if art_dir.exists() and not art_dir.is_dir():
            return None, None
        try:
            if raw_art_path.exists() and not raw_art_path.is_symlink() and raw_art_path.is_file():
                try:
                    existing_hex = hashlib.sha256(raw_art_path.read_bytes()).hexdigest()
                except OSError:
                    existing_hex = ""
                if existing_hex == hex_digest:
                    return rel, digest
        except OSError:
            return None, None

        tmp_path: Path | None = None
        try:
            art_dir.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(
                mode="wb",
                dir=art_dir,
                prefix=f".negation_{hex_digest[:12]}.",
                suffix=".tmp",
                delete=False,
            ) as fh:
                tmp_path = Path(fh.name)
                fh.write(payload)
                fh.flush()
                os.fsync(fh.fileno())
            if raw_art_path.is_symlink():
                try:
                    _canonical_path(raw_art_path).relative_to(root)
                except ValueError:
                    return None, None
                os.replace(tmp_path, raw_art_path)
                tmp_path = None
            else:
                try:
                    os.link(tmp_path, raw_art_path)
                except FileExistsError:
                    if raw_art_path.is_symlink():
                        try:
                            _canonical_path(raw_art_path).relative_to(root)
                        except ValueError:
                            return None, None
                        os.replace(tmp_path, raw_art_path)
                        tmp_path = None
                    else:
                        try:
                            existing_hex = hashlib.sha256(raw_art_path.read_bytes()).hexdigest()
                        except OSError:
                            existing_hex = ""
                        if existing_hex != hex_digest:
                            os.replace(tmp_path, raw_art_path)
                            tmp_path = None
                except OSError:
                    os.replace(tmp_path, raw_art_path)
                    tmp_path = None
        except OSError:
            return None, None
        finally:
            if tmp_path is not None:
                with contextlib.suppress(OSError):
                    tmp_path.unlink(missing_ok=True)

    return rel, digest


def _norm_ws(s: str) -> str:
    return " ".join(s.split())


def _requalify_result(
    res: VerifyNegationResult,
    target_full_name: str,
    allowed_axioms: frozenset[str],
    witness_mode: bool,
    *,
    expected_source_digest: str | None = None,
    expected_source_len: int | None = None,
    expected_pretty_type: str | None = None,
    expected_universes: list[str] | None = None,
) -> tuple[str, str, str]:
    """Defense-in-depth Python verification of Lean verifier output.

    Returns ``(final_status, reason_code, detail)`` where ``final_status`` is one of
    ``"verified" | "rejected" | "incomplete" | "error" | "unknown"``.
    """
    if res.timed_out or res.status == "timeout" or res.reason_code == "timeout":
        return "incomplete", "timeout", res.detail or "Verification timed out."
    if res.status == "error":
        return "error", res.reason_code or "verifier_error", res.detail or "Verifier execution error."
    if res.status == "incomplete":
        return "incomplete", res.reason_code or "incomplete", res.detail or "Verification incomplete."
    if expected_source_digest is not None and res.loaded_source_digest != expected_source_digest:
        return (
            "incomplete",
            "loaded_source_mismatch",
            (
                f"Lean loaded source digest {res.loaded_source_digest!r} does not match "
                f"bound snapshot digest {expected_source_digest!r}."
            ),
        )
    if expected_source_len is not None and res.loaded_source_len != expected_source_len:
        return (
            "incomplete",
            "loaded_source_mismatch",
            (
                f"Lean loaded source length {res.loaded_source_len} does not match "
                f"bound source byte length {expected_source_len}."
            ),
        )
    if res.target_full_name and res.target_full_name != target_full_name:
        return (
            "incomplete",
            "target_name_mismatch",
            f"Verifier target {res.target_full_name!r} does not match requested target {target_full_name!r}.",
        )
    if expected_pretty_type is not None and res.target_type_pretty:
        exp_norm = _norm_ws(expected_pretty_type)
        got_norm = _norm_ws(res.target_type_pretty)
        if not exp_norm or got_norm != exp_norm:
            return (
                "incomplete",
                "decl_type_mismatch",
                (
                    f"Loaded Lean declaration type {res.target_type_pretty!r} does not match "
                    f"bound DeclIR prettyType {expected_pretty_type!r}."
                ),
            )
    if expected_universes is not None and res.target_type_pretty and list(res.target_universes) != list(expected_universes):
        return (
            "incomplete",
            "decl_universes_mismatch",
            (
                f"Loaded Lean universe params {res.target_universes!r} do not match "
                f"bound DeclIR levelParams {expected_universes!r}."
            ),
        )

    if res.status == "rejected":
        if res.reason_code == "no_proof_found":
            return "unknown", "no_proof_found", res.detail or "No proof found within search budget."
        return "rejected", res.reason_code or "rejected", res.detail or "Candidate proof rejected."

    if res.status != "verified":
        return "incomplete", "readback_corrupt", f"Unexpected verifier status {res.status!r}."

    # res.status == "verified": independently verify every single qualification condition
    if not res.ok:
        return "incomplete", "readback_corrupt", "Verifier returned status='verified' with ok=False."
    if not res.lean_version or not res.target_type_raw or not res.goal_type_raw or not res.candidate_type_raw:
        return "incomplete", "readback_corrupt", "Missing required raw type or Lean version metadata in proof receipt."
    if res.target_full_name != target_full_name:
        return (
            "incomplete",
            "target_name_mismatch",
            f"Verifier target {res.target_full_name!r} does not match requested target {target_full_name!r}.",
        )
    if expected_pretty_type is not None and not res.target_type_pretty:
        return (
            "incomplete",
            "decl_type_mismatch",
            "Verifier did not return target_type_pretty to confirm DeclIR binding.",
        )
    if res.has_skip_kernel_tc:
        return "rejected", "skip_kernel_tc", "Candidate attempted to disable kernel type checking."
    if res.meta_exec_blocked:
        return "rejected", "meta_exec_blocked", "Candidate contained blocked metaprogramming commands."
    if res.uses_forbidden_decl:
        return "rejected", "forbidden_decl_kind", "Candidate introduced forbidden declaration kinds."
    if res.tcb_signals:
        return "rejected", "tcb_signal", f"Candidate depends on disallowed TCB signals: {', '.join(res.tcb_signals)}"
    if not res.acyclic:
        return "rejected", "cyclic_target_dep", "Candidate transitively depends on the target declaration."
    if not res.axioms_complete or res.axioms is None:
        return "incomplete", "axiom_collection_failed", "Transitive axiom collection missing or incomplete."
    if "sorryAx" in res.axioms:
        return "rejected", "sorry_axiom", "Candidate proof depends on sorryAx."
    disallowed = sorted(set(res.axioms) - allowed_axioms)
    if disallowed:
        return "rejected", "forbidden_axiom", f"Candidate proof uses disallowed axioms: {', '.join(disallowed)}"
    if not res.closed:
        return "rejected", "has_mvar", "Candidate proof or type is not closed or contains unsolved metavariables."
    if not res.defeq:
        return "rejected", "type_mismatch", "Candidate type is not definitionally equal to expected negation ¬P."
    if not res.replay_ok:
        return "rejected", "replay_failed", "Independent Lean kernel replay failed."
    if witness_mode and res.witness_check_status != "verified":
        return "rejected", "witness_check_failed", res.witness_check_detail or "Concrete witness assignment or premises failed verification."
    return "verified", "", res.detail


def verify_candidate(
    candidate: Candidate,
    target: TargetRef,
    env: VerifyEnv,
    policy: Policy | None = None,
) -> CheckBatch:
    """Verify a candidate negation proof or witness bound strictly to ``target``'s original type.

    Only accepts a uniquely resolved ``DECLARATION`` target matching ``candidate.member_id``
    and ``candidate.snapshot``. Ignores any untrusted boolean fields. Returns an independent
    :class:`CheckBatch` whose ``LSG301`` finding is emitted ONLY when a qualified
    :class:`ProofReceipt` is produced in this live/fallback run.
    """
    ev_id, finding_id = _make_ids(env.check_id, candidate.candidate_id, target.target_id, env)
    context_digest = canonical_digest(
        {
            "target_id": target.target_id,
            "snapshot": target.snapshot,
            "full_name": target.full_name,
            "check_id": env.check_id,
        },
        namespace="verify_context",
    )
    policy_digest = _compute_policy_digest(env, policy)

    # 1. Explicit verification disablement
    if not env.enabled:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="verification_disabled",
            message="Negation verification was explicitly disabled; no LSG301 certification granted.",
            status=CheckStatus.DISABLED,
            verification=VerificationStatus.UNKNOWN,
            context_digest=context_digest,
            required=False,
        )

    # 2. Target kind, member binding, resolution allowlist, and snapshot checks
    if target.kind != TargetKind.DECLARATION:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="invalid_target_kind",
            message=f"Negation verification requires a concrete declaration target, got {target.kind.value!r}.",
            context_digest=context_digest,
        )
    if not target.full_name or not target.full_name.strip():
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="missing_target_full_name",
            message="Declaration target is missing full_name required for Lean environment binding.",
            context_digest=context_digest,
        )
    if candidate.member_id is None or not candidate.member_id.strip():
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="unbound_member",
            message="Candidate lacks member_id binding; refusing to guess target member.",
            context_digest=context_digest,
        )
    if candidate.member_id != target.target_id:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="member_mismatch",
            message=(
                f"Candidate member_id {candidate.member_id!r} does not match "
                f"target_id {target.target_id!r}."
            ),
            context_digest=context_digest,
        )
    if env.resolved_member_ids is not None and target.target_id not in env.resolved_member_ids:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="member_not_resolved",
            message=f"Target {target.target_id!r} is not in the uniquely resolved member allowlist.",
            context_digest=context_digest,
        )
    if candidate.snapshot != target.snapshot:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="snapshot_mismatch",
            message="Candidate snapshot does not match target snapshot; cross-snapshot verification forbidden.",
            context_digest=context_digest,
        )
    if not target.snapshot_complete:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="incomplete_snapshot",
            message="Cannot certify negation proof against an incomplete snapshot.",
            context_digest=context_digest,
        )
    if env.decl is None:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="missing_decl_ir",
            message="Original DeclIR is required for target-bound negation verification.",
            context_digest=context_digest,
        )
    if env.decl.declName != target.full_name:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="decl_name_mismatch",
            message=(
                f"Original DeclIR name {env.decl.declName!r} does not match "
                f"target full_name {target.full_name!r}."
            ),
            context_digest=context_digest,
        )
    if env.file_path is None or not env.file_path.is_file() or env.file_path.suffix != ".lean":
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="missing_source_file",
            message="Negation verification requires a local .lean source file.",
            context_digest=context_digest,
        )

    has_proof_text = bool(candidate.proof_text and candidate.proof_text.strip())
    has_assignments = bool(candidate.assignments)
    if not has_proof_text and not has_assignments:
        reason_code = (
            "digest_only_no_proof_material"
            if env.retention == RetentionPolicy.DIGEST_ONLY
            else "empty_candidate"
        )
        msg = (
            "Digest-only mode cannot restore certification without executable proof or witness material."
            if env.retention == RetentionPolicy.DIGEST_ONLY
            else "Candidate contains neither proof_text nor witness assignments."
        )
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code=reason_code,
            message=msg,
            context_digest=context_digest,
        )

    # 2b. Read immutable source bytes ONCE and bind strictly to snapshot
    if env.source_bytes is not None:
        source_bytes = env.source_bytes
    else:
        try:
            source_bytes = env.file_path.read_bytes()
        except OSError as exc:
            return _incomplete_batch(
                env=env,
                target_id=target.target_id,
                ev_id=ev_id,
                reason_code="source_read_error",
                message=f"Could not read source file bytes: {exc}",
                context_digest=context_digest,
            )
    actual_source_digest = "sha256:" + hashlib.sha256(source_bytes).hexdigest()
    if env.expected_source_digest is not None:
        if actual_source_digest != env.expected_source_digest:
            return _incomplete_batch(
                env=env,
                target_id=target.target_id,
                ev_id=ev_id,
                reason_code="source_snapshot_mismatch",
                message=(
                    f"Actual source bytes digest {actual_source_digest!r} does not match "
                    f"expected_source_digest {env.expected_source_digest!r}."
                ),
                context_digest=context_digest,
            )
    elif actual_source_digest != target.snapshot:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="snapshot_mismatch",
            message=(
                f"Actual source bytes digest {actual_source_digest!r} does not match "
                f"target snapshot {target.snapshot!r}."
            ),
            context_digest=context_digest,
        )
    try:
        source_text = source_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="source_decode_error",
            message=f"Source file bytes are not valid UTF-8: {exc}",
            context_digest=context_digest,
        )

    # 3. Prepare snippet (strictly NO fallback substitution inside verify_candidate!)
    if has_proof_text and has_assignments:
        return _incomplete_batch(
            env=env,
            target_id=target.target_id,
            ev_id=ev_id,
            reason_code="ambiguous_candidate_mode",
            message="Candidate cannot combine raw proof_text and structured assignments in a single verification.",
            status=CheckStatus.COMPLETED,
            verification=VerificationStatus.REJECTED,
            context_digest=context_digest,
        )

    open_prefix = _extract_module_open_prefix(env.decl)
    uses_mathlib = "import Mathlib" in source_text
    witness_mode = False
    witness_check_name: str | None = None
    canonical_assignments: list[dict[str, object]] = []
    witness_digest: str | None = None

    if has_proof_text:
        assert candidate.proof_text is not None
        snippet, cand_name = _normalize_candidate_snippet(candidate.proof_text, open_prefix)
    else:
        snippet, build_code, build_err, validated = _build_assignment_snippet(
            env.decl, candidate.assignments, open_prefix, uses_mathlib
        )
        if snippet is None or validated is None:
            return _incomplete_batch(
                env=env,
                target_id=target.target_id,
                ev_id=ev_id,
                reason_code=build_code or "incomplete_witness_assignments",
                message=build_err or "Could not construct witness refutation theorem.",
                status=CheckStatus.COMPLETED,
                verification=VerificationStatus.REJECTED,
                context_digest=context_digest,
            )
        cand_name = _WITNESS_THM_NAME
        witness_check_name = _WITNESS_THM_NAME
        witness_mode = True
        canonical_assignments = validated
        witness_digest = canonical_digest(
            {"assignments": canonical_assignments},
            namespace="proof_witness",
        )

    cand_digest = canonical_digest(
        {
            "proof_text": snippet,
            "assignments": canonical_assignments if witness_mode else [],
            "target_full_name": target.full_name,
        },
        namespace="proof_candidate",
    )

    # 4. Invoke Lean kernel verifier with immutable bytes (shared worker & non-worker code path)
    verifier_fn = env.lean_verifier or verify_negation_in_lean
    res = verifier_fn(
        env.file_path,
        target.full_name,
        snippet,
        candidate_name=cand_name,
        witness_check_name=witness_check_name,
        lake_root=env.lake_root,
        timeout_s=env.timeout_s,
        allow_meta_exec=env.allow_meta_exec,
        use_worker=env.use_worker,
        source_bytes=source_bytes,
        expected_source_digest=actual_source_digest,
    )

    exec_src = ExecutionSource.FALLBACK if res.execution_source == "fallback" else ExecutionSource.LIVE
    final_status, reason_code, detail = _requalify_result(
        res,
        target.full_name,
        env.allowed_axioms,
        witness_mode=witness_mode,
        expected_source_digest=actual_source_digest,
        expected_source_len=len(source_bytes),
        expected_pretty_type=env.decl.prettyType,
        expected_universes=env.decl.levelParams,
    )

    goal_digest = canonical_digest(
        {
            "target": res.target_full_name or target.full_name,
            "target_universes": res.target_universes,
            "goal_type_raw": res.goal_type_raw,
        },
        namespace="proof_goal",
    )
    term_type_digest = canonical_digest(
        {
            "candidate_universes": res.candidate_universes,
            "candidate_type_raw": res.candidate_type_raw,
        },
        namespace="proof_term_type",
    )
    env_digest = canonical_digest(
        {
            "lean_version": res.lean_version,
            "file_snapshot": actual_source_digest,
            "imports": res.imports,
            "target_full_name": res.target_full_name or target.full_name,
            "target_type_raw": res.target_type_raw,
            "target_deps": sorted(res.target_deps),
        },
        namespace="proof_env",
    )
    obligation = res.goal_pretty or f"¬ ({env.decl.prettyType})"

    receipt: ProofReceipt | None = None
    if res.goal_type_raw and res.candidate_type_raw and res.lean_version:
        receipt = ProofReceipt(
            formal_target_id=target.target_id,
            goal_digest=goal_digest,
            term_type_digest=term_type_digest,
            environment_digest=env_digest,
            policy_digest=policy_digest,
            universes=list(res.target_universes),
            axioms=list(res.axioms) if res.axioms is not None else [],
            defeq=bool(res.defeq),
            closed=bool(res.closed),
            acyclic=bool(res.acyclic),
            axioms_complete=bool(res.axioms_complete and res.axioms is not None),
            replay_ok=bool(res.replay_ok),
            witness_digest=witness_digest if (witness_mode and res.witness_check_status == "verified") else None,
            premises_verified=(
                True
                if (witness_mode and res.witness_check_status == "verified")
                else (False if witness_mode else None)
            ),
        )

    if final_status == "verified":
        assert receipt is not None
        qual_failures = receipt.check_qualified(allowed_axioms=env.allowed_axioms)
        if qual_failures:
            return _incomplete_batch(
                env=env,
                target_id=target.target_id,
                ev_id=ev_id,
                reason_code="receipt_unqualified",
                message="ProofReceipt failed qualification: " + "; ".join(qual_failures),
                execution_source=exec_src,
                attempts=1,
                elapsed_ms=res.elapsed_ms,
                candidate_digest=cand_digest,
                obligation=obligation,
                status=CheckStatus.COMPLETED,
                verification=VerificationStatus.REJECTED,
                proof=receipt,
                context_digest=context_digest,
            )

        art_ref, art_digest = _persist_proof_artifact(env, goal_digest=goal_digest, snippet=snippet)
        if env.retention == RetentionPolicy.REPLAY_ALLOWED and (
            art_ref is None or art_digest is None
        ):
            persist_msg = (
                "Replay-allowed verification requires artifact_dir to persist the replayable proof artifact."
                if env.artifact_dir is None
                else "Failed to persist replayable proof artifact inside artifact_root."
            )
            return _incomplete_batch(
                env=env,
                target_id=target.target_id,
                ev_id=ev_id,
                reason_code="artifact_persist_failed",
                message=persist_msg,
                execution_source=exec_src,
                attempts=1,
                elapsed_ms=res.elapsed_ms,
                candidate_digest=cand_digest,
                obligation=obligation,
                status=CheckStatus.INCOMPLETE,
                verification=VerificationStatus.UNKNOWN,
                proof=receipt,
                context_digest=context_digest,
            )
        scope_label = (
            "concrete witness & premises verified"
            if (witness_mode and receipt.premises_verified is True)
            else "general negation verified"
        )
        claim_stmt = f"Verified {obligation} for {target.full_name} ({scope_label})."
        chk = CheckRun(
            check_id=env.check_id,
            check_kind="verify_negation",
            target_ids=[target.target_id],
            layer=CheckLayer.L3_WITNESS,
            required=env.required,
            status=CheckStatus.COMPLETED,
            execution_source=exec_src,
            reason_code="general_negation_only" if env.general_negation_only else None,
            reasons=[claim_stmt],
            elapsed_ms=max(0, res.elapsed_ms),
            attempts=1,
            evidence_ids=[ev_id],
        )
        ev = Evidence(
            id=ev_id,
            check_id=env.check_id,
            target_ids=[target.target_id],
            kind=EvidenceKind.KERNEL,
            claim=Claim(
                kind=ClaimKind.NEGATION,
                statement=claim_stmt,
                goal_digest=receipt.goal_digest,
                subject_ids=[target.target_id],
            ),
            context_digest=context_digest,
            verification=VerificationStatus.VERIFIED,
            artifact_ref=art_ref,
            artifact_digest=art_digest,
            proof=receipt,
            detail=ProofDetail(
                candidate_digest=cand_digest,
                obligation=obligation,
                failure_code=None,
            ),
        )
        fnd = FindingV2(
            finding_id=finding_id,
            check_id=env.check_id,
            target_ids=[target.target_id],
            rule_id="LSG301",
            sci_dimension=env.sci_dimension,
            sci_category=env.sci_category,
            layer=CheckLayer.L3_WITNESS,
            claim_kind=ClaimKind.NEGATION,
            evidence_ids=[ev_id],
            severity=Severity.CRITICAL,
            title=f"Machine-verified semantic divergence ({env.sci_category})",
            detail=env.summary or claim_stmt,
            location=None,
        )
        return CheckBatch(checks=[chk], evidence=[ev], findings=[fnd], errors=[])

    chk_status = (
        CheckStatus.COMPLETED
        if final_status in ("rejected", "unknown")
        else (CheckStatus.ERROR if final_status == "error" else CheckStatus.INCOMPLETE)
    )
    verif_status = (
        VerificationStatus.REJECTED if final_status == "rejected" else VerificationStatus.UNKNOWN
    )
    return _incomplete_batch(
        env=env,
        target_id=target.target_id,
        ev_id=ev_id,
        reason_code=reason_code,
        message=detail,
        execution_source=exec_src,
        attempts=1,
        elapsed_ms=res.elapsed_ms,
        candidate_digest=cand_digest,
        obligation=obligation,
        status=chk_status,
        verification=verif_status,
        proof=receipt,
        context_digest=context_digest,
    )


def _file_snapshot_digest(file_path: Path) -> str:
    raw = file_path.read_bytes()
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def verify_witness_with_receipt(
    decl: DeclIR,
    file_path: Path,
    witness: DivergingWitness,
    *,
    timeout_s: float = 15.0,
    project_cfg: ProjectConfig | None = None,
    use_worker: bool | None = None,
    retention: RetentionPolicy = RetentionPolicy.REPLAY_ALLOWED,
    artifact_dir: Path | None = None,
    artifact_root: Path | None = None,
    lean_verifier: Callable[..., VerifyNegationResult] | None = None,
    sci_category: str = "S-SemanticDivergence",
    sci_dimension: SCIDimension = SCIDimension.SEMANTIC,
    summary: str = "",
    target_ref: TargetRef | None = None,
    source_evidence_id: str | None = None,
    check_id: str | None = None,
    source_bytes: bytes | None = None,
    proof_policy_digest: str | None = None,
    candidate: Candidate | None = None,
) -> tuple[CheckBatch | None, bool, str, str | None]:
    """Verify a model/numeric witness via :func:`verify_candidate` and return receipt batch.

    Returns ``(batch, verified, note, certified_lean_snippet)``.
    Every attempted strategy passes through :func:`verify_candidate`.
    """
    if not file_path.is_file() or file_path.suffix != ".lean":
        return None, False, "Witness lifting requires a local `.lean` source file.", None

    target_path = file_path.resolve()
    lake_root = find_lake_root(target_path)
    eff_source_bytes = source_bytes if source_bytes is not None else target_path.read_bytes()
    source_text = eff_source_bytes.decode("utf-8", errors="replace")
    uses_mathlib = "import Mathlib" in source_text
    actual_snapshot = "sha256:" + hashlib.sha256(eff_source_bytes).hexdigest()
    if target_ref is None:
        try:
            rel_path = target_path.relative_to((lake_root or target_path.parent).resolve()).as_posix()
        except ValueError:
            rel_path = target_path.name
        project_name = (lake_root.name if lake_root is not None else target_path.parent.name) or "project"
        eff_target_ref = make_declaration_ref(
            project=project_name,
            path=rel_path,
            snapshot=actual_snapshot,
            full_name=decl.declName,
        )
    else:
        eff_target_ref = target_ref
    eff_src_ev_id = source_evidence_id or "ev_model"
    eff_check_id = check_id or "verify"
    allow_meta = bool(project_cfg.allow_metaprogramming) if project_cfg is not None else False
    base_env = VerifyEnv(
        file_path=target_path,
        decl=decl,
        check_id=eff_check_id,
        required=True,
        enabled=True,
        timeout_s=timeout_s,
        allow_meta_exec=allow_meta,
        lake_root=lake_root,
        artifact_dir=artifact_dir,
        proof_policy_digest=proof_policy_digest,
        expected_source_digest=eff_target_ref.snapshot,
        source_bytes=eff_source_bytes,
        artifact_root=artifact_root,
        retention=retention,
        use_worker=use_worker,
        lean_verifier=lean_verifier,
        sci_category=sci_category,
        sci_dimension=sci_dimension,
        summary=summary,
    )

    last_batch: CheckBatch | None = None
    last_note = "Could not lift witness to a Lean 4 kernel refutation."
    open_prefix = _extract_module_open_prefix(decl)

    # 1. Try LLM-supplied optional Lean example strictly bound to target's ¬P
    if witness.optional_lean_example:
        raw_ex = witness.optional_lean_example.strip()
        cand = Candidate(
            candidate_id=candidate.candidate_id if candidate is not None else "cand_llm_example",
            source_evidence_id=candidate.source_evidence_id if candidate is not None else eff_src_ev_id,
            member_id=(
                candidate.member_id
                if (candidate is not None and candidate.member_id is not None)
                else eff_target_ref.target_id
            ),
            snapshot=candidate.snapshot if candidate is not None else eff_target_ref.snapshot,
            expected_type_digest=candidate.expected_type_digest if candidate is not None else None,
            proof_text=raw_ex,
        )
        batch = verify_candidate(cand, eff_target_ref, base_env)
        last_batch = batch
        ev = batch.evidence[0] if batch.evidence else None
        if ev is not None and ev.verification == VerificationStatus.VERIFIED and batch.findings:
            return batch, True, ev.claim.statement, raw_ex
        if ev is not None:
            last_note = ev.claim.statement
        if batch.checks and batch.checks[0].reason_code in (
            "timeout",
            "snapshot_mismatch",
            "source_snapshot_mismatch",
            "loaded_source_mismatch",
            "target_name_mismatch",
            "decl_type_mismatch",
            "decl_universes_mismatch",
            "artifact_persist_failed",
        ):
            return batch, False, last_note, None

    # 2. Try concrete witness assignments (verifies witness values AND all premises!)
    bindings = _extract_witness_bindings(decl, witness.object_description)
    if bindings:
        cand = Candidate(
            candidate_id=candidate.candidate_id if candidate is not None else "cand_witness_assign",
            source_evidence_id=candidate.source_evidence_id if candidate is not None else eff_src_ev_id,
            member_id=(
                candidate.member_id
                if (candidate is not None and candidate.member_id is not None)
                else eff_target_ref.target_id
            ),
            snapshot=candidate.snapshot if candidate is not None else eff_target_ref.snapshot,
            expected_type_digest=candidate.expected_type_digest if candidate is not None else None,
            assignments=bindings,
        )
        batch = verify_candidate(cand, eff_target_ref, base_env)
        last_batch = batch
        ev = batch.evidence[0] if batch.evidence else None
        if ev is not None and ev.verification == VerificationStatus.VERIFIED and batch.findings:
            built_snip, _, _, _ = _build_assignment_snippet(decl, bindings, open_prefix, uses_mathlib)
            return batch, True, ev.claim.statement, built_snip
        if ev is not None:
            last_note = ev.claim.statement
        if batch.checks and batch.checks[0].reason_code in (
            "timeout",
            "snapshot_mismatch",
            "source_snapshot_mismatch",
            "loaded_source_mismatch",
            "target_name_mismatch",
            "decl_type_mismatch",
            "decl_universes_mismatch",
            "artifact_persist_failed",
        ):
            return batch, False, last_note, None

    # 3. Direct general negation fallback (never claims concrete witness values were verified!)
    gen_snip, gen_err = _build_general_negation_snippet(decl, open_prefix, uses_mathlib)
    if gen_snip is None:
        return last_batch, False, gen_err or last_note, None
    cand = Candidate(
        candidate_id=candidate.candidate_id if candidate is not None else "cand_general_neg",
        source_evidence_id=candidate.source_evidence_id if candidate is not None else eff_src_ev_id,
        member_id=(
            candidate.member_id
            if (candidate is not None and candidate.member_id is not None)
            else eff_target_ref.target_id
        ),
        snapshot=candidate.snapshot if candidate is not None else eff_target_ref.snapshot,
        expected_type_digest=candidate.expected_type_digest if candidate is not None else None,
        proof_text=gen_snip,
    )
    gen_env = base_env.model_copy(update={"general_negation_only": True})
    batch = verify_candidate(cand, eff_target_ref, gen_env)
    ev = batch.evidence[0] if batch.evidence else None
    if ev is not None and ev.verification == VerificationStatus.VERIFIED and batch.findings:
        return batch, True, ev.claim.statement, gen_snip

    # Normal tactic search failing to refute P -> completed + unknown (no_proof_found)
    if batch.checks and batch.checks[0].reason_code in ("elab_error", "has_mvar", "sorry_axiom"):
        if last_batch is not None and last_batch.evidence:
            note = f"{last_note} | General negation search found no proof."
        else:
            note = "General negation search found no proof for target declaration."
        unknown_batch = _incomplete_batch(
            env=gen_env,
            target_id=eff_target_ref.target_id,
            ev_id=batch.evidence[0].id,
            reason_code="no_proof_found",
            message=note,
            execution_source=batch.checks[0].execution_source,
            attempts=batch.checks[0].attempts,
            elapsed_ms=batch.checks[0].elapsed_ms,
            status=CheckStatus.COMPLETED,
            verification=VerificationStatus.UNKNOWN,
            context_digest=batch.evidence[0].context_digest,
        )
        return unknown_batch, False, note, None

    return batch, False, (ev.claim.statement if ev is not None else last_note), None


def lift_witness_to_lean_refutation(
    decl: DeclIR,
    file_path: Path,
    witness: DivergingWitness,
    timeout_s: float = 15.0,
) -> tuple[bool, str, str | None]:
    """Attempt to lift a witness into a kernel-verified, sorry-free Lean 4 refutation term.

    Returns ``(verified, note, certified_lean_snippet)``.
    """
    _batch, ok, note, snippet = verify_witness_with_receipt(
        decl=decl,
        file_path=file_path,
        witness=witness,
        timeout_s=timeout_s,
        retention=RetentionPolicy.DIGEST_ONLY,
    )
    return ok, note, snippet


def _run_checked_refutation(
    source_text: str,
    snippet: str,
    cwd: Path,
    lake_root: Path | None,
    timeout_s: float,
    refute_name: str | None = None,
    probe_file: Path | None = None,
) -> tuple[bool, str]:
    if _FORBIDDEN_SNIPPET_RE.search(snippet):
        return False, "Rejected candidate refutation containing forbidden keyword."
    check_tail = f"\n#print axioms {refute_name}\n" if refute_name else ""
    body = (
        "set_option maxHeartbeats 50000\n"
        "set_option maxRecDepth 512\n"
        f"{snippet.strip()}{check_tail}\n"
    )
    if probe_file is not None and worker_enabled():
        res = run_lean_snippet(
            body,
            cwd=cwd,
            lake_root=lake_root,
            timeout_s=timeout_s,
            probe_file=probe_file,
        )
    else:
        sanitized = sanitize_lean_source_for_probe(source_text)
        full_code = f"{sanitized.rstrip()}\n\n{body}"
        res = run_lean_snippet(full_code, cwd=cwd, lake_root=lake_root, timeout_s=timeout_s)
    if res.returncode == 0 and not res.timed_out:
        if refute_name and not _axioms_are_pure(res.stdout, refute_name):
            return False, "Refutation compiled but depended on sorryAx or untrusted axioms."
        return True, f"Kernel-certified refutation verified in {res.elapsed_ms} ms (0 sorry, pure axioms)."
    err_excerpt = (res.stderr or res.stdout).strip().splitlines()[:2]
    return False, f"Kernel check did not pass: {' | '.join(err_excerpt)}"


def compute_signature_diff(original_sig: str, suggested_sig: str, decl_name: str) -> str:
    """Render a compact unified diff between original and suggested Lean 4 signatures."""
    orig_lines = [ln + "\n" for ln in original_sig.strip().splitlines()]
    sugg_lines = [ln + "\n" for ln in suggested_sig.strip().splitlines()]
    diff = difflib.unified_diff(
        orig_lines,
        sugg_lines,
        fromfile=f"{decl_name} (original)",
        tofile=f"{decl_name} (suggested)",
        n=2,
    )
    return "".join(diff).strip()


def recheck_suggested_fix(
    decl: DeclIR,
    file_path: Path,
    suggested_signature: str,
    project_cfg: ProjectConfig | None = None,
    timeout_s: float = 25.0,
) -> FixRecheckResult:
    """Re-audit a Layer 3 minimal suggested Lean signature through Layers 0-2."""
    cfg = project_cfg or ProjectConfig()
    clean_sugg = suggested_signature.strip()
    diff_text = compute_signature_diff(decl.prettyType, clean_sugg, decl.declName)

    if not clean_sugg or _FORBIDDEN_SNIPPET_RE.search(clean_sugg):
        return FixRecheckResult(
            ran=True,
            compiles=False,
            l0_2_clean=False,
            remaining_findings=["Suggested signature is empty or contains forbidden tokens."],
            unified_diff=diff_text,
            note="Skipped L0-2 recheck: invalid suggested signature.",
        )

    if not file_path.is_file() or file_path.suffix != ".lean":
        return FixRecheckResult(
            ran=False,
            compiles=False,
            l0_2_clean=False,
            unified_diff=diff_text,
            note="Diff computed; skipped Lean compilation recheck (no local .lean file).",
        )

    target = file_path.resolve()
    source_text = target.read_text(encoding="utf-8", errors="replace")
    fix_decl_name = "leanFaithSuggestedFix"
    if re.match(r"^(?:theorem|lemma)\s+", clean_sugg):
        sugg_decl_line = re.sub(r"^(?:theorem|lemma)\s+\S+", f"theorem {fix_decl_name}", clean_sugg, count=1)
        if ":=" not in sugg_decl_line:
            sugg_decl_line = f"{sugg_decl_line} := sorry"
    else:
        sugg_decl_line = f"theorem {fix_decl_name} : {clean_sugg} := sorry"

    tmp_path: Path | None = None
    try:
        sanitized_src = sanitize_lean_source_for_probe(source_text, allow_meta_exec=cfg.allow_metaprogramming)
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".lean",
            prefix="_lean_faith_fix_",
            dir=str(target.parent),
            encoding="utf-8",
            delete=False,
        ) as fh:
            fh.write(f"{sanitized_src.rstrip()}\n\n{sugg_decl_line}\n")
            tmp_path = Path(fh.name)

        probe = extract_file_ir(
            tmp_path,
            decl_name=fix_decl_name,
            extra_stdlib=cfg.extra_stdlib_prefixes or None,
            timeout_s=timeout_s,
        )
        if not probe.ok or not probe.declarations:
            return FixRecheckResult(
                ran=True,
                compiles=False,
                l0_2_clean=False,
                remaining_findings=[probe.error or "Suggested signature failed to elaborate in Lean 4."],
                unified_diff=diff_text,
                note="Suggested fix did not compile cleanly under Lean 4.",
            )

        fixed_decl = probe.declarations[0]
        l1 = evaluate_static_rules(
            fixed_decl,
            custom_junk_rules=cfg.custom_junk_rules,
            defer_nat_sub_to_probes=True,
        )
        batch_probes = run_dynamic_probes_batch(
            file_path=tmp_path,
            decls=[fixed_decl],
            timeout_s=min(timeout_s, cfg.probe_timeout_s),
            enable_plausible=False,
        )
        ps, l2 = batch_probes.get(fixed_decl.declName, (None, []))
        all_f = [*l1, *l2]
        severe = [
            f"[{f.rule_id}/{f.severity.value}] {f.title}"
            for f in all_f
            if f.severity.rank() >= Severity.WARN.rank()
        ]
        incomplete = ps is not None and ps.probe_status == "incomplete"
        if incomplete:
            severe.append(
                f"[INCOMPLETE] Layer 2 probes did not complete: {', '.join(ps.incomplete_probes)}"
            )

        orig_prop = (decl.probeType or decl.prettyType).strip()
        fixed_prop = (fixed_decl.probeType or fixed_decl.prettyType).strip()
        is_noop = False
        if orig_prop and fixed_prop:
            open_prefix = _extract_module_open_prefix(decl)
            noop_name = "_lean_faith_noop_defeq"
            noop_snip = (
                f"{open_prefix}"
                f"theorem {noop_name} : ({orig_prop}) = ({fixed_prop}) := rfl"
            )
            lake_root = find_lake_root(target)
            is_noop, _ = _run_checked_refutation(
                source_text,
                noop_snip,
                target.parent,
                lake_root,
                min(10.0, timeout_s),
                refute_name=noop_name,
                probe_file=target,
            )
            if is_noop:
                severe.append(
                    "[NO-OP] Suggested fix is definitionally identical (`rfl`) to the original defective statement."
                )

        clean = len(severe) == 0 and not incomplete
        return FixRecheckResult(
            ran=True,
            compiles=True,
            l0_2_clean=clean,
            remaining_findings=severe,
            unified_diff=diff_text,
            note=(
                "Suggested fix compiled and passed Layers 0-2 with 0 warnings/errors."
                if clean
                else (
                    "Suggested fix compiled but Layer 2 probes were INCOMPLETE."
                    if incomplete
                    else (
                        "Suggested fix compiled but is definitionally identical (`rfl`) to the original statement."
                        if is_noop
                        else f"Suggested fix compiled but triggered {len(severe)} Layer 1-2 finding(s)."
                    )
                )
            ),
        )
    finally:
        if tmp_path is not None and tmp_path.exists():
            with contextlib.suppress(OSError):
                tmp_path.unlink()
