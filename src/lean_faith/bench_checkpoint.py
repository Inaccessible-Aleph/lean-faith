"""Unified per-case execution terminal state, atomic checkpointing, safe resume,
redaction, and D3 consumption interface for `lean-faith` benchmarks (D2).

Key invariants:
- Unique canonical terminal state per case with strict priority:
  `error` > `fallback` > `incomplete` > `abstain` > `scored`
  (`pending` is strictly for previewing unexecuted cases, never finalized results).
- Actual execution layer and completeness are derived from real `CheckRun` /
  `DeclAuditResult` records — never filled in from the requested mode alone.
- Single-writer thread-safe commit protocol:
  1. Atomically write result artifact (`results/<exp>/<case>/attempt_<seq:04d>.json`)
     with temp file + `fsync` + `os.replace`.
  2. Append a single JSON record to `attempts.jsonl` with `fsync`.
- Resume only accepts committed records whose artifact exists, parses, matches
  `artifact_sha256`, matches `experiment_key` / `mode` / `resume_key` / `attempt_seq`,
  and passes D1 `input_verified` & `reusable` checks.
- Same `(pair_key, attempt_seq)` with identical digest is idempotent.
  Same `(pair_key, attempt_seq)` with different digest is a hard conflict that
  blocks formal summary (`summary_allowed = False`).
- Default retention is `digest_only`: raw specs, formal code, translations,
  witnesses, model outputs, and arbitrary error echoes are stripped before any
  disk write.
- Legacy checkpoint files are never overwritten or reused; incompatible stores
  record a diagnostic reason and isolate into a new experiment directory.
"""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
import re
import threading
import uuid
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from datetime import UTC, datetime
from pathlib import Path
from typing import Any, Literal

from lean_faith.audit_policy import resolve_effective_policy
from lean_faith.audit_result import (
    AlignmentStatus,
    AuditReportV2,
    CheckLayer,
    CheckRun,
    CheckStatus,
    CompletenessStatus,
    DiagnosticImpact,
    DispositionAction,
    EvidenceKind,
    ExecutionSource,
    RetentionPolicy,
    VerificationStatus,
    canonical_digest,
    canonical_json,
)
from lean_faith.bench_manifest import (
    BENCH_PROTOCOL_VERSION,
    DEFAULT_RETENTION,
    RetentionMode,
    SingleBenchMode,
    hash_text_normalized,
    normalize_text,
    resolve_retention,
)
from lean_faith.bench_metrics import BenchMetrics, _tally_execution_modes, is_findings_flagged
from lean_faith.ir import AuditReport, DeclAuditResult, Finding, Severity

CHECKPOINT_PROTOCOL_VERSION = BENCH_PROTOCOL_VERSION

TerminalStatus = Literal["error", "fallback", "incomplete", "abstain", "scored"]
PreviewStatus = Literal["error", "fallback", "incomplete", "abstain", "scored", "pending"]

TERMINAL_STATUS_PRIORITY: tuple[TerminalStatus, ...] = (
    "error",
    "fallback",
    "incomplete",
    "abstain",
    "scored",
)
VALID_TERMINAL_STATUSES: frozenset[str] = frozenset(TERMINAL_STATUS_PRIORITY)
DEFAULT_RETRY_STATUSES: tuple[TerminalStatus, ...] = ("error", "incomplete")

_SAFE_SEGMENT_RE = re.compile(r"[^A-Za-z0-9._-]+")

_RAW_CONTENT_FIELDS: frozenset[str] = frozenset(
    {
        "assignments",
        "blind_translation",
        "detail",
        "diverging_witness",
        "elab_error",
        "error",
        "error_echo",
        "evidence",
        "formal_code",
        "formal_sliced",
        "informal_spec",
        "informal_truth_value",
        "lean_truth_value",
        "missing_context",
        "object_description",
        "optional_lean_example",
        "plausible_counterexample",
        "pretty_body",
        "pretty_type",
        "prompt",
        "proof_text",
        "raw_output",
        "raw_prompt",
        "raw_response",
        "spec_text",
        "stderr",
        "stdout",
        "suggested_lean_signature",
        "summary",
        "traceback",
        "unified_diff",
        "witness",
    }
)

_SECRET_EXACT_KEYS: frozenset[str] = frozenset(
    {
        "api_key",
        "apikey",
        "access_token",
        "auth_token",
        "authorization",
        "bearer",
        "credential",
        "credentials",
        "password",
        "refresh_token",
        "secret",
    }
)

_KNOWN_REASON_CODE_PATTERNS: tuple[tuple[str, str], ...] = (
    ("maxheartbeats", "maxheartbeats"),
    ("max heartbeats", "maxheartbeats"),
    ("timed out", "timeout"),
    ("timeout", "timeout"),
    ("incomplete_batch_scope", "incomplete_batch_scope"),
    ("roundtrip_type_mismatch", "roundtrip_type_mismatch"),
    ("skipped_while_required", "skipped_while_required"),
    ("no_majority", "no_majority"),
    ("invalid_model_verdict", "invalid_model_verdict"),
    ("model_stage_error", "model_stage_error"),
    ("llm_not_run", "llm_not_run"),
    ("missing_result", "missing_result"),
    ("elab_error", "elab_error"),
    ("elaboration failed", "elab_error"),
    ("undecidable", "llm_undecidable"),
    ("ambiguous", "target_ambiguous"),
    ("excluded", "target_excluded"),
    ("missing", "target_missing"),
    ("not found", "target_missing"),
    ("probe_incomplete", "probe_incomplete"),
)


class CheckpointError(ValueError):
    """Base error for checkpoint validation and recovery failures."""


class AttemptConflictError(CheckpointError):
    """Raised when the same `(pair_key, attempt_seq)` commits conflicting digests or metadata."""


def _key_short(digest: str, length: int = 16) -> str:
    raw = str(digest or "").strip()
    if ":" in raw:
        raw = raw.split(":", 1)[1]
    safe = _SAFE_SEGMENT_RE.sub("_", raw).strip("_")
    return (safe[:length] or "unknown").lower()


def _safe_segment(text: str, max_len: int = 48) -> str:
    cleaned = _SAFE_SEGMENT_RE.sub("_", str(text or "").strip()).strip("._-")
    if not cleaned:
        return "case"
    return cleaned[:max_len]


def _utc_now_iso() -> str:
    return datetime.now(UTC).isoformat().replace("+00:00", "Z")


def _sha256_bytes(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def _is_secret_key(key: str) -> bool:
    low = str(key).strip().lower()
    if low in _SECRET_EXACT_KEYS:
        return True
    if any(part in low for part in ("api_key", "apikey", "password", "secret", "credential", "bearer", "authorization")):
        return True
    return bool(
        low.endswith("_token")
        and low not in (
            "prompt_tokens",
            "completion_tokens",
            "total_tokens",
            "total_new_tokens",
            "new_tokens",
            "historical_tokens",
            "avg_tokens_per_case",
        )
    )


_TRUSTED_REASON_CODES: frozenset[str] = frozenset(
    {
        # Generic / benchmark categories and fallbacks
        "error",
        "execution_error",
        "elab_error",
        "elaboration_error",
        "model_error",
        "model_stage_error",
        "invalid_model_verdict",
        "fatal_decision",
        "unspecified_reason",
        "unknown",
        "timeout",
        "maxheartbeats",
        "max_heartbeats",
        "disabled",
        "incomplete",
        "incomplete_error",
        "probe_incomplete",
        "no_execution_records",
        "llm_not_run",
        "llm_undecidable",
        "no_majority",
        "arbiter_undecidable",
        "not_evaluable",
        "missing_spec",
        "verdict_not_aligned",
        "numeric_error",
        # Target resolution and scope
        "incomplete_batch_scope",
        "target_error",
        "target_missing",
        "target_ambiguous",
        "target_excluded",
        "missing_joint_root",
        "empty_target",
        "empty_directory",
        "all_files_excluded",
        "invalid_target_kind",
        "missing_target_full_name",
        "ambiguous_multi_target",
        "external_ambiguous_target",
        "external_unmatched_target",
        "unscoped_finding",
        # Dynamic probes and Lean runner
        "roundtrip_type_mismatch",
        "skipped_while_required",
        "plausible_timeout",
        "plausible_elaboration_or_heartbeat_error",
        "lean_error_exit",
        "missing_axiom_output",
        "readback_corrupt",
        "axiom_readback_missing",
        "loaded_source_mismatch",
        "source_read_error",
        "source_snapshot_mismatch",
        "source_decode_error",
        "missing_decl_ir",
        "decl_name_mismatch",
        "missing_source_file",
        "snapshot_incomplete",
        "snapshot_mismatch",
        "incomplete_snapshot",
        # External gates, evidence, and witness verification
        "tool_missing",
        "missing_exit_code",
        "nonzero_exit",
        "empty_payload",
        "invalid_json",
        "invalid_schema",
        "partial_parse",
        "external_missing_exit",
        "external_nonzero_exit",
        "external_partial_parse",
        "extract_failed",
        "missing_extract_result",
        "missing_result",
        "receipt_missing",
        "receipt_unqualified",
        "artifact_persist_failed",
        "evidence_conflict",
        "cross_ctx_mismatch",
        "cross_env_mismatch",
        "legacy_unverified",
        "unverified_lsg301_downgraded",
        "verification_disabled",
        "unbound_member",
        "member_mismatch",
        "member_not_resolved",
        "ambiguous_candidate_mode",
        "incomplete_witness_assignments",
        "general_negation_only",
        "no_proof_found",
        # Contract diagnostics
        "contract:fatal",
        "contract:unexpected_error",
    }
)
_TRUSTED_LAYER_VALUES: frozenset[str] = frozenset(layer.value.lower() for layer in CheckLayer)
_REDACTED_MARKER_RE = re.compile(r"^\[redacted:[a-f0-9]+\]$")


def _is_trusted_reason_code(text: str) -> bool:
    """Return True iff `text` is a known structured protocol reason code."""
    low = str(text or "").strip().lower()
    if not low:
        return False
    if low in _TRUSTED_REASON_CODES:
        return True
    for prefix in ("missing_required_layer:", "layer_error:"):
        if low.startswith(prefix) and low[len(prefix):] in _TRUSTED_LAYER_VALUES:
            return True
    return False


def _scrub_sensitive_text(text: str, sensitive_texts: Sequence[str]) -> str:
    folded_text = text.casefold()
    norm_text = normalize_text(text).casefold()
    for secret in sensitive_texts:
        if not secret:
            continue
        if len(secret) >= 4 and secret.casefold() in folded_text:
            return f"[redacted:{_key_short(hash_text_normalized(text))}]"
        # Also catch normalized whitespace/line-ending matches (case-insensitive)
        norm_secret = normalize_text(secret).strip().casefold()
        if len(norm_secret) >= 4 and norm_secret in norm_text:
            return f"[redacted:{_key_short(hash_text_normalized(text))}]"
    return text


def sanitize_reason_code(raw: str | None, *, fallback: str = "unspecified_reason") -> str:
    """Map an arbitrary reason/error string into a known safe structured reason code."""
    text = str(raw or "").strip()
    if not text:
        return fallback
    low = text.lower()
    if _is_trusted_reason_code(low):
        return low
    for needle, code in _KNOWN_REASON_CODE_PATTERNS:
        if needle in low:
            return code
    return fallback


def sanitize_error_info(
    raw_error: str | Sequence[str] | None,
    *,
    default_category: str = "execution_error",
) -> tuple[str, list[str], str | None]:
    """Return `(error_category, reason_codes, error_digest)` without raw text echoes."""
    if raw_error is None:
        return default_category, [], None
    if isinstance(raw_error, (list, tuple)):
        joined = "; ".join(str(x) for x in raw_error if x is not None and str(x).strip())
        items = [str(x) for x in raw_error if x is not None and str(x).strip()]
    else:
        joined = str(raw_error).strip()
        items = [joined] if joined else []
    if not joined:
        return default_category, [], None
    digest = hash_text_normalized(joined)
    codes: list[str] = []
    for item in items:
        code = sanitize_reason_code(item, fallback=default_category)
        if code not in codes:
            codes.append(code)
    cat = default_category
    if codes:
        if any(c.startswith("target_") for c in codes):
            cat = next(c for c in codes if c.startswith("target_"))
        elif "elab_error" in codes:
            cat = "elab_error"
        elif "timeout" in codes:
            cat = "timeout"
        elif "maxheartbeats" in codes:
            cat = "maxheartbeats"
        elif "incomplete_batch_scope" in codes:
            cat = "incomplete_batch_scope"
    return cat, codes, digest


def redact_for_retention(
    payload: Any,
    retention: RetentionMode | str = DEFAULT_RETENTION,
    *,
    sensitive_texts: Sequence[str] = (),
    _redacted: set[str] | None = None,
) -> Any:
    """Redact persisted benchmark payloads according to the active retention policy.

    - In `digest_only` mode (default), removes all raw spec/code/translation/witness/
      model-output/error-echo fields and scrubs any matches from `sensitive_texts`.
    - In `replay_allowed` mode, preserves allowed fields while still stripping secrets.
    """
    eff = resolve_retention(str(retention) if retention is not None else None)
    redacted_out = _redacted if _redacted is not None else set()
    is_top = _redacted is None

    def _walk(value: Any, path_key: str = "") -> Any:
        if isinstance(value, Mapping):
            out: dict[str, Any] = {}
            for k in sorted(value.keys(), key=str):
                ks = str(k)
                v = value[k]
                if _is_secret_key(ks):
                    redacted_out.add(ks)
                    continue
                if eff == "digest_only" and ks in ("reason_codes", "stage_reasons") and isinstance(v, (list, tuple)):
                    safe_codes: list[str] = []
                    changed = False
                    for item in v:
                        s_item = str(item or "").strip()
                        if _is_safe_reason_token(s_item):
                            cand = _scrub_sensitive_text(s_item, sensitive_texts)
                        else:
                            cand = sanitize_reason_code(s_item, fallback="unspecified_reason")
                            changed = True
                        if cand not in safe_codes:
                            safe_codes.append(cand)
                    if changed:
                        redacted_out.add(ks)
                    out[ks] = safe_codes
                    continue
                if eff == "digest_only" and ks in _RAW_CONTENT_FIELDS:
                    if v is not None and v != "" and v != [] and v != {}:
                        redacted_out.add(ks)
                        if isinstance(v, str):
                            out[f"{ks}_digest"] = hash_text_normalized(v)
                    continue
                out[ks] = _walk(v, ks)
            return out
        if isinstance(value, list):
            return [_walk(item, path_key) for item in value]
        if isinstance(value, tuple):
            return [_walk(item, path_key) for item in value]
        if isinstance(value, str):
            if eff == "digest_only":
                return _scrub_sensitive_text(value, sensitive_texts)
            return value
        return value

    result = _walk(payload)
    if is_top and isinstance(result, dict):
        result["retention"] = eff
        result["replay_allowed"] = eff == "replay_allowed"
        if eff == "digest_only":
            result["redaction_applied"] = True
            result["redacted_fields"] = sorted(redacted_out)
            lims = list(result.get("replay_limitations") or [])
            note = "retention=digest_only: raw specs, formal code, translations, witnesses, and error echoes are redacted"
            if note not in lims:
                lims.append(note)
            result["replay_limitations"] = lims
        else:
            result.setdefault("redaction_applied", False)
            result.setdefault("redacted_fields", sorted(redacted_out))
            result.setdefault("replay_limitations", [])
    return result


def _sanitize_error_value(value: Any, *, sensitive_texts: Sequence[str] = ()) -> tuple[str, str | None]:
    """Return `(safe_error_text, error_digest)` without leaking raw error text."""
    if isinstance(value, (list, tuple)):
        joined = "; ".join(str(x) for x in value if x is not None and str(x).strip())
    else:
        joined = str(value or "").strip()
    if not joined:
        return "error", None
    cat, codes, digest = sanitize_error_info(value, default_category="execution_error")
    safe_str = "; ".join(codes) if codes else cat
    safe_str = _scrub_sensitive_text(safe_str, sensitive_texts)
    return safe_str, digest


_SAFE_ERROR_PREFIXES = (
    "Kernel probes incomplete:",
    "Lean kernel elaboration failed:",
)


def _is_safe_reason_token(token: str) -> bool:
    low = token.strip().lower()
    return _is_trusted_reason_code(low) or bool(_REDACTED_MARKER_RE.fullmatch(low))


def _is_already_safe_error_text(text: str) -> bool:
    s = text.strip()
    if not s:
        return True
    for pref in _SAFE_ERROR_PREFIXES:
        if s.startswith(pref):
            rest = s[len(pref):].strip()
            parts = [p.strip() for p in re.split(r"[;,]", rest) if p.strip()]
            return bool(parts) and all(_is_safe_reason_token(p) for p in parts)
    parts = [p.strip() for p in re.split(r"[;,]", s) if p.strip()]
    return bool(parts) and all(_is_safe_reason_token(p) for p in parts)


def redact_bench_output_payload(
    payload: Any,
    retention: RetentionMode | str = DEFAULT_RETENTION,
    *,
    sensitive_texts: Sequence[str] = (),
) -> Any:
    """Redact user-facing CLI `--out` payloads according to retention policy."""
    eff = resolve_retention(str(retention) if retention is not None else None)
    redacted_out: set[str] = set()

    def _walk(value: Any) -> Any:
        if isinstance(value, Mapping):
            out: dict[str, Any] = {}
            for k in value:
                ks = str(k)
                v = value[k]
                if _is_secret_key(ks):
                    redacted_out.add(ks)
                    continue
                if eff == "digest_only" and ks in ("error", "elab_error"):
                    if isinstance(v, str) and _is_already_safe_error_text(v):
                        out[ks] = _scrub_sensitive_text(v, sensitive_texts)
                    elif v is not None and v != "" and v != []:
                        safe_str, err_digest = _sanitize_error_value(v, sensitive_texts=sensitive_texts)
                        out[ks] = safe_str
                        if err_digest:
                            out[f"{ks}_digest"] = err_digest
                        redacted_out.add(ks)
                    else:
                        out[ks] = v
                    continue
                if eff == "digest_only" and ks in ("reason_codes", "stage_reasons") and isinstance(v, (list, tuple)):
                    safe_codes: list[str] = []
                    changed = False
                    for item in v:
                        s_item = str(item or "").strip()
                        if _is_safe_reason_token(s_item):
                            cand = _scrub_sensitive_text(s_item, sensitive_texts)
                        else:
                            cand = sanitize_reason_code(s_item, fallback="unspecified_reason")
                            changed = True
                        if cand not in safe_codes:
                            safe_codes.append(cand)
                    if changed:
                        redacted_out.add(ks)
                    out[ks] = safe_codes
                    continue
                if eff == "digest_only" and ks in _RAW_CONTENT_FIELDS:
                    if v is not None and v != "" and v != [] and v != {}:
                        redacted_out.add(ks)
                        if isinstance(v, str):
                            out[f"{ks}_digest"] = hash_text_normalized(v)
                    continue
                out[ks] = _walk(v)
            return out
        if isinstance(value, list):
            return [_walk(item) for item in value]
        if isinstance(value, tuple):
            return [_walk(item) for item in value]
        if isinstance(value, str):
            if eff == "digest_only":
                return _scrub_sensitive_text(value, sensitive_texts)
            return value
        return value

    result = _walk(payload)
    if isinstance(result, dict):
        result["retention"] = eff
        result["replay_allowed"] = eff == "replay_allowed"
        if eff == "digest_only":
            result["redaction_applied"] = True
            result["redacted_fields"] = sorted(redacted_out)
            lims = list(result.get("replay_limitations") or [])
            note = "retention=digest_only: raw specs, formal code, translations, witnesses, and error echoes are redacted"
            if note not in lims:
                lims.append(note)
            result["replay_limitations"] = lims
        else:
            result.setdefault("redaction_applied", False)
            result.setdefault("redacted_fields", sorted(redacted_out))
            result.setdefault("replay_limitations", [])
    return result


def extract_incomplete_reasons(decl_result: DeclAuditResult | Mapping[str, Any]) -> list[str]:
    """Safely extract nested `list[str]` incomplete reasons from a `DeclAuditResult`.

    Reads `dynamic_probes.incomplete_reasons`, `dynamic_probes.incomplete_probes`,
    and `incomplete_probes` without raising `AttributeError` on current IR models.
    """
    reasons: list[str] = []

    def _add(val: Any) -> None:
        if val is None:
            return
        if isinstance(val, str):
            s = val.strip()
            if s and s not in reasons:
                reasons.append(s)
        elif isinstance(val, Sequence) and not isinstance(val, (bytes, bytearray)):
            for item in val:
                if item is None:
                    continue
                s = str(item).strip()
                if s and s not in reasons:
                    reasons.append(s)
        elif isinstance(val, Mapping):
            for k, v in sorted(val.items(), key=lambda kv: str(kv[0])):
                s = f"{k}: {v}".strip()
                if s and s not in reasons:
                    reasons.append(s)

    if isinstance(decl_result, Mapping):
        dp = decl_result.get("dynamic_probes")
        if isinstance(dp, Mapping):
            _add(dp.get("incomplete_reasons"))
            _add(dp.get("incomplete_probes"))
        _add(decl_result.get("incomplete_reasons"))
        _add(decl_result.get("incomplete_probes"))
    else:
        dp = getattr(decl_result, "dynamic_probes", None)
        if dp is not None:
            _add(getattr(dp, "incomplete_reasons", None))
            _add(getattr(dp, "incomplete_probes", None))
        _add(getattr(decl_result, "incomplete_reasons", None))
        _add(getattr(decl_result, "incomplete_probes", None))

    return reasons


def classify_terminal_status(
    *,
    target_error: bool = False,
    execution_error: bool = False,
    elab_error_terminal: bool = False,
    model_error: bool = False,
    fallback_succeeded: bool = False,
    incomplete: bool = False,
    abstained: bool = False,
) -> TerminalStatus:
    """Sole authority converting real execution facts into one unique terminal status.

    Strict priority order:
    1. `error` — target resolution error or unrecoverable execution/elab/model error
    2. `fallback` — allowed and successful text-only fallback (original compile failure preserved)
    3. `incomplete` — any required check incomplete (even if findings/warnings exist)
    4. `abstain` — legitimate model abstention (`UNDECIDABLE` / `abstained`)
    5. `scored` — complete and decidable
    """
    if target_error or execution_error or elab_error_terminal or model_error:
        return "error"
    if fallback_succeeded:
        return "fallback"
    if incomplete:
        return "incomplete"
    if abstained:
        return "abstain"
    return "scored"


def resolve_checkpoint_root(checkpoint_path: Path) -> Path:
    """Map a user-supplied checkpoint path to an isolated D2 store root directory.

    Never overwrites an existing legacy `.jsonl` file (or any regular file).
    """
    if checkpoint_path.suffix.lower() == ".jsonl" or (checkpoint_path.exists() and checkpoint_path.is_file()):
        return checkpoint_path.parent / f"{checkpoint_path.stem}_d2"
    return checkpoint_path


def resolve_experiment_dir(
    checkpoint_root: Path,
    mode: SingleBenchMode | str,
    experiment_key: str,
) -> Path:
    """Return the mode- and experiment-key-isolated directory inside `checkpoint_root`."""
    safe_mode = _safe_segment(str(mode).lower(), max_len=24)
    exp_short = _key_short(experiment_key, length=16)
    return checkpoint_root / safe_mode / f"exp_{exp_short}"


def build_attempt_artifact_relpath(
    experiment_key: str,
    case_id: str,
    pair_key: str,
    attempt_seq: int,
) -> str:
    """Return canonical relative POSIX path encoding experiment, case, and attempt sequence."""
    exp_short = _key_short(experiment_key, length=16)
    case_slug = _safe_segment(case_id, max_len=40)
    pair_short = _key_short(pair_key, length=12)
    seq = max(1, int(attempt_seq))
    return f"results/{exp_short}/{case_slug}_{pair_short}/attempt_{seq:04d}.json"


def _prepare_log_append_prefix(
    log_path: Path,
    *,
    expected_experiment_key: str,
    expected_mode: str,
) -> bytes:
    """Safely isolate any unterminated tail line before appending a new log record."""
    if not log_path.is_file():
        return b""
    raw = log_path.read_bytes()
    if not raw or raw.endswith(b"\n"):
        return b""
    tail = raw.split(b"\n")[-1]
    if not tail.strip():
        return b"\n"
    try:
        json.loads(tail.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError):
        line_no = raw.count(b"\n") + 1
        quarantine_rec = {
            "code": "truncated_tail_line",
            "created_at": _utc_now_iso(),
            "experiment_key": expected_experiment_key,
            "mode": expected_mode,
            "protocol_version": CHECKPOINT_PROTOCOL_VERSION,
            "quarantined_digest": _sha256_bytes(tail),
            "quarantined_line_number": line_no,
            "record_type": "quarantine",
        }
        return b"\n" + (canonical_json(quarantine_rec) + "\n").encode("utf-8")
    return b"\n"


def _atomic_write_bytes(target_path: Path, data: bytes) -> None:
    target_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_name = f".{target_path.name}.{os.getpid()}.{threading.get_ident()}.{uuid.uuid4().hex[:8]}.tmp"
    tmp_path = target_path.with_name(tmp_name)
    try:
        with tmp_path.open("wb") as fh:
            fh.write(data)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_path, target_path)
    finally:
        if tmp_path.exists():
            with contextlib.suppress(OSError):
                tmp_path.unlink(missing_ok=True)


_MODEL_CHECK_KINDS = frozenset({"llm.audit", "numeric.falsify"})


def _summarize_check_runs(checks: Sequence[CheckRun]) -> tuple[list[dict[str, Any]], str, dict[str, Any]]:
    """Summarize real `CheckRun` objects into serializable dicts, execution_source, and usage."""
    summaries: list[dict[str, Any]] = []
    sources: set[str] = set()
    new_in = 0
    new_out = 0
    hist_ins: list[int] = []
    hist_outs: list[int] = []
    any_unknown_hist_in = False
    any_unknown_hist_out = False
    model_calls = 0
    seen_model_check_ids: set[str] = set()

    for chk in checks:
        src = chk.execution_source.value
        if src != ExecutionSource.NONE.value:
            sources.add(src)
        usage_dict: dict[str, int | None] | None = None
        if chk.usage is not None:
            usage_dict = {
                "historical_input": chk.usage.historical_input,
                "historical_output": chk.usage.historical_output,
                "new_input": int(chk.usage.new_input or 0),
                "new_output": int(chk.usage.new_output or 0),
            }
        # Only active L3 model checks (llm.audit / numeric.falsify) contribute to model_calls/token usage.
        # Non-model checks (static, Lean probes, external gates, witness verification) keep their own `attempts`.
        is_model_check = chk.layer == CheckLayer.L3_LLM or chk.check_kind in _MODEL_CHECK_KINDS
        is_active_model_check = (
            is_model_check
            and chk.status != CheckStatus.DISABLED
            and chk.execution_source != ExecutionSource.NONE
        )
        if is_active_model_check and chk.check_id not in seen_model_check_ids:
            seen_model_check_ids.add(chk.check_id)
            model_calls += max(0, int(chk.attempts or 0))
            if chk.usage is not None:
                if chk.usage.new_input is not None:
                    new_in += max(0, int(chk.usage.new_input))
                if chk.usage.new_output is not None:
                    new_out += max(0, int(chk.usage.new_output))
                if chk.usage.historical_input is not None:
                    hist_ins.append(max(0, int(chk.usage.historical_input)))
                if chk.usage.historical_output is not None:
                    hist_outs.append(max(0, int(chk.usage.historical_output)))
            if chk.execution_source == ExecutionSource.CACHE:
                if chk.usage is None or chk.usage.historical_input is None:
                    any_unknown_hist_in = True
                if chk.usage is None or chk.usage.historical_output is None:
                    any_unknown_hist_out = True
        summaries.append(
            {
                "attempts": int(chk.attempts or 0),
                "check_id": chk.check_id,
                "check_kind": chk.check_kind,
                "elapsed_ms": int(chk.elapsed_ms or 0),
                "execution_source": src,
                "layer": chk.layer.value,
                "reason_code": chk.reason_code,
                "reason_codes": (
                    [sanitize_reason_code(chk.reason_code)]
                    if chk.reason_code
                    else [sanitize_reason_code(r) for r in chk.reasons if r]
                ),
                "required": bool(chk.required),
                "status": chk.status.value,
                "usage": usage_dict,
            }
        )

    if not sources:
        exec_source = ExecutionSource.NONE.value
    elif len(sources) == 1:
        exec_source = next(iter(sources))
    else:
        exec_source = "mixed"

    usage_summary: dict[str, Any] = {
        "historical_input": None if (any_unknown_hist_in or not hist_ins) else sum(hist_ins),
        "historical_output": None if (any_unknown_hist_out or not hist_outs) else sum(hist_outs),
        "model_calls": model_calls,
        "new_input": new_in,
        "new_output": new_out,
        "total_new_tokens": new_in + new_out,
    }
    return summaries, exec_source, usage_summary


def _count_certified_evidence(
    report_v2: AuditReportV2 | None,
    decl_results: Sequence[DeclAuditResult],
) -> int:
    if report_v2 is not None:
        return sum(
            1
            for ev in report_v2.evidence
            if ev.verification == VerificationStatus.VERIFIED
            and ev.kind in (EvidenceKind.KERNEL, EvidenceKind.RELATION)
        )
    count = 0
    for r in decl_results:
        for f in r.findings:
            if f.rule_id.upper() == "LSG301" and f.machine_verified:
                count += 1
        if r.llm_verdict.diverging_witness and r.llm_verdict.diverging_witness.kernel_verified:
            count += 1
    return count


def _derive_actual_layer(
    *,
    requested_mode: SingleBenchMode,
    checks: Sequence[CheckRun],
    fallback_mode: str | None,
    target_error: bool,
    execution_error: bool,
    elab_error_terminal: bool,
    incomplete: bool,
    model_error: bool,
) -> str:
    """Derive actual execution layer from real `CheckRun`s, never from requested mode alone."""
    if fallback_mode:
        return fallback_mode
    if target_error:
        return f"lean_{requested_mode}_error"
    if elab_error_terminal:
        return f"lean_{requested_mode}_error"
    if execution_error:
        return f"lean_{requested_mode}_error"

    by_layer: dict[str, list[CheckRun]] = {}
    for chk in checks:
        by_layer.setdefault(chk.layer.value, []).append(chk)

    llm_checks = by_layer.get(CheckLayer.L3_LLM.value, [])
    probe_checks = by_layer.get(CheckLayer.L2_PROBE.value, [])
    static_checks = by_layer.get(CheckLayer.L1_STATIC.value, [])

    llm_ran = any(c.status in (CheckStatus.COMPLETED, CheckStatus.INCOMPLETE, CheckStatus.ERROR) for c in llm_checks)
    probe_ran = any(c.status in (CheckStatus.COMPLETED, CheckStatus.INCOMPLETE, CheckStatus.ERROR) for c in probe_checks)
    static_ran = any(c.status in (CheckStatus.COMPLETED, CheckStatus.INCOMPLETE, CheckStatus.ERROR) for c in static_checks)

    if model_error:
        return "lean_llm_error"
    if incomplete:
        if any(c.status == CheckStatus.INCOMPLETE and c.required for c in probe_checks):
            return "lean_kernel_incomplete"
        if any(c.status == CheckStatus.INCOMPLETE and c.required for c in llm_checks):
            return "lean_llm_incomplete"
        return f"lean_{requested_mode}_incomplete"

    if llm_ran and any(c.status == CheckStatus.COMPLETED for c in llm_checks):
        return "lean_full"
    if probe_ran and any(c.status == CheckStatus.COMPLETED for c in probe_checks):
        return "lean_kernel"
    if static_ran and any(c.status == CheckStatus.COMPLETED for c in static_checks):
        return "lean_static"
    return "none"


@dataclass
class CheckpointAnomaly:
    code: str
    message: str
    path: str | None = None
    line_number: int | None = None
    pair_key: str | None = None
    attempt_seq: int | None = None
    digest: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "attempt_seq": self.attempt_seq,
            "code": self.code,
            "digest": self.digest,
            "line_number": self.line_number,
            "message": self.message,
            "pair_key": self.pair_key,
            "path": self.path,
        }


@dataclass
class CanonicalCaseResult:
    """Canonical D2 per-case terminal result consumed by D3 and legacy projectors."""

    case_id: str
    pair_key: str
    experiment_key: str
    resume_key: str
    project_group: str
    split: str
    target: str
    gold_label: str
    gold_version: str
    gold_error_category: str
    expected_rules: list[str]
    requested_mode: SingleBenchMode
    terminal_status: TerminalStatus
    actual_execution_layer: str
    execution_source: str
    probe_status: str
    flagged: bool | None
    outcome: Literal["TP", "FP", "TN", "FN"] | None
    rules_triggered: list[str]
    max_severity: str | None
    llm_verdict: str | None
    certified_count: int
    error_category: str | None
    reason_codes: list[str]
    stage_reasons: list[str]
    checks: list[dict[str, Any]]
    usage: dict[str, Any]
    elapsed_ms: int
    attempt_seq: int
    retention: RetentionMode
    replay_allowed: bool
    replay_limitations: list[str]
    input_verified: bool
    reusable: bool
    artifact_ref: str | None = None
    artifact_sha256: str | None = None
    run_id: str | None = None
    committed_at: str | None = None
    extra_meta: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "actual_execution_layer": self.actual_execution_layer,
            "artifact_ref": self.artifact_ref,
            "artifact_sha256": self.artifact_sha256,
            "attempt_seq": self.attempt_seq,
            "case_id": self.case_id,
            "certified_count": self.certified_count,
            "checks": list(self.checks),
            "committed_at": self.committed_at,
            "elapsed_ms": self.elapsed_ms,
            "error_category": self.error_category,
            "execution_source": self.execution_source,
            "expected_rules": list(self.expected_rules),
            "experiment_key": self.experiment_key,
            "extra_meta": dict(self.extra_meta),
            "flagged": self.flagged,
            "gold_error_category": self.gold_error_category,
            "gold_label": self.gold_label,
            "gold_version": self.gold_version,
            "input_verified": self.input_verified,
            "llm_verdict": self.llm_verdict,
            "max_severity": self.max_severity,
            "outcome": self.outcome,
            "pair_key": self.pair_key,
            "probe_status": self.probe_status,
            "project_group": self.project_group,
            "reason_codes": list(self.reason_codes),
            "replay_allowed": self.replay_allowed,
            "replay_limitations": list(self.replay_limitations),
            "requested_mode": self.requested_mode,
            "resume_key": self.resume_key,
            "retention": self.retention,
            "reusable": self.reusable,
            "rules_triggered": list(self.rules_triggered),
            "run_id": self.run_id,
            "split": self.split,
            "stage_reasons": list(self.stage_reasons),
            "target": self.target,
            "terminal_status": self.terminal_status,
            "usage": dict(self.usage),
        }

    def canonical_comparable_dict(self) -> dict[str, Any]:
        """Return canonical record excluding run-local metadata (`run_id`, `elapsed_ms`, `usage`, timestamps)."""
        return {
            "actual_execution_layer": self.actual_execution_layer,
            "case_id": self.case_id,
            "certified_count": self.certified_count,
            "checks": [
                {
                    "check_kind": c.get("check_kind"),
                    "layer": c.get("layer"),
                    "reason_code": c.get("reason_code"),
                    "reason_codes": c.get("reason_codes", []),
                    "required": c.get("required"),
                    "status": c.get("status"),
                }
                for c in self.checks
            ],
            "error_category": self.error_category,
            "expected_rules": list(self.expected_rules),
            "experiment_key": self.experiment_key,
            "flagged": self.flagged,
            "gold_error_category": self.gold_error_category,
            "gold_label": self.gold_label,
            "gold_version": self.gold_version,
            "input_verified": self.input_verified,
            "llm_verdict": self.llm_verdict,
            "max_severity": self.max_severity,
            "outcome": self.outcome,
            "pair_key": self.pair_key,
            "probe_status": self.probe_status,
            "project_group": self.project_group,
            "reason_codes": list(self.reason_codes),
            "requested_mode": self.requested_mode,
            "resume_key": self.resume_key,
            "reusable": self.reusable,
            "rules_triggered": list(self.rules_triggered),
            "split": self.split,
            "stage_reasons": list(self.stage_reasons),
            "target": self.target,
            "terminal_status": self.terminal_status,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> CanonicalCaseResult:
        return cls(
            case_id=str(data["case_id"]),
            pair_key=str(data["pair_key"]),
            experiment_key=str(data["experiment_key"]),
            resume_key=str(data["resume_key"]),
            project_group=str(data.get("project_group") or ""),
            split=str(data.get("split") or "all"),
            target=str(data.get("target") or ""),
            gold_label=str(data.get("gold_label") or ""),
            gold_version=str(data.get("gold_version") or "v1"),
            gold_error_category=str(data.get("gold_error_category") or ""),
            expected_rules=list(data.get("expected_rules") or []),
            requested_mode=str(data["requested_mode"]),  # type: ignore[arg-type]
            terminal_status=str(data["terminal_status"]),  # type: ignore[arg-type]
            actual_execution_layer=str(data.get("actual_execution_layer") or "none"),
            execution_source=str(data.get("execution_source") or "none"),
            probe_status=str(data.get("probe_status") or "skipped"),
            flagged=data.get("flagged"),
            outcome=data.get("outcome"),
            rules_triggered=list(data.get("rules_triggered") or []),
            max_severity=data.get("max_severity"),
            llm_verdict=data.get("llm_verdict"),
            certified_count=int(data.get("certified_count") or 0),
            error_category=data.get("error_category"),
            reason_codes=list(data.get("reason_codes") or []),
            stage_reasons=list(data.get("stage_reasons") or []),
            checks=list(data.get("checks") or []),
            usage=dict(data.get("usage") or {}),
            elapsed_ms=int(data.get("elapsed_ms") or 0),
            attempt_seq=int(data.get("attempt_seq") or 1),
            retention=resolve_retention(str(data.get("retention") or DEFAULT_RETENTION)),
            replay_allowed=bool(data.get("replay_allowed", False)),
            replay_limitations=list(data.get("replay_limitations") or []),
            input_verified=bool(data.get("input_verified", False)),
            reusable=bool(data.get("reusable", False)),
            artifact_ref=data.get("artifact_ref"),
            artifact_sha256=data.get("artifact_sha256"),
            run_id=data.get("run_id"),
            committed_at=data.get("committed_at"),
            extra_meta=dict(data.get("extra_meta") or {}),
        )


@dataclass
class CanonicalBenchRun:
    """D2 finalized (or preview) benchmark run view exposed to D3."""

    protocol_version: str
    dataset: str
    dataset_kind: str
    mode: SingleBenchMode
    experiment_key: str
    cases_digest: str | None
    flag_threshold: str
    retention: RetentionMode
    replay_allowed: bool
    results: list[CanonicalCaseResult]
    pending_cases: list[dict[str, Any]] = field(default_factory=list)
    missing_cases: list[dict[str, Any]] = field(default_factory=list)
    summary_allowed: bool = True
    conflicts: list[dict[str, Any]] = field(default_factory=list)
    anomalies: list[dict[str, Any]] = field(default_factory=list)
    rejected_reuse: list[dict[str, Any]] = field(default_factory=list)
    attempt_history: dict[str, list[dict[str, Any]]] = field(default_factory=dict)
    experiment_dir: str | None = None

    def canonical_comparable_dict(self) -> dict[str, Any]:
        """Return canonical run snapshot excluding run IDs, timestamps, elapsed_ms, and current usage."""
        return {
            "cases_digest": self.cases_digest,
            "dataset": self.dataset,
            "dataset_kind": self.dataset_kind,
            "experiment_key": self.experiment_key,
            "flag_threshold": self.flag_threshold,
            "mode": self.mode,
            "protocol_version": self.protocol_version,
            "results": [r.canonical_comparable_dict() for r in self.results],
            "summary_allowed": self.summary_allowed,
        }

    def to_dict(self) -> dict[str, Any]:
        return {
            "anomalies": list(self.anomalies),
            "attempt_history": dict(self.attempt_history),
            "cases_digest": self.cases_digest,
            "conflicts": list(self.conflicts),
            "dataset": self.dataset,
            "dataset_kind": self.dataset_kind,
            "experiment_dir": self.experiment_dir,
            "experiment_key": self.experiment_key,
            "flag_threshold": self.flag_threshold,
            "missing_cases": list(self.missing_cases),
            "mode": self.mode,
            "pending_cases": list(self.pending_cases),
            "protocol_version": self.protocol_version,
            "rejected_reuse": list(self.rejected_reuse),
            "replay_allowed": self.replay_allowed,
            "results": [r.to_dict() for r in self.results],
            "retention": self.retention,
            "summary_allowed": self.summary_allowed,
        }


@dataclass
class LoadedExperimentState:
    experiment_dir: Path
    experiment_key: str
    mode: SingleBenchMode
    valid_meta: bool
    invalid_reason: str | None
    latest_by_pair: dict[str, dict[str, Any]]
    history_by_pair: dict[str, list[dict[str, Any]]]
    conflicts: list[dict[str, Any]]
    anomalies: list[CheckpointAnomaly]
    duplicate_count: int = 0
    summary_allowed: bool = True
    reserved_seqs_by_pair: dict[str, set[int]] = field(default_factory=dict)


def build_canonical_case_result(
    *,
    case_record: Mapping[str, Any],
    requested_mode: SingleBenchMode,
    experiment_key: str,
    flag_threshold: Severity,
    retention: RetentionMode = DEFAULT_RETENTION,
    attempt_seq: int = 1,
    elapsed_ms: int = 0,
    run_id: str | None = None,
    report_v1: AuditReport | None = None,
    report_v2: AuditReportV2 | None = None,
    matched_results: Sequence[DeclAuditResult] | None = None,
    findings: Sequence[Finding] | None = None,
    target_error: bool = False,
    execution_error: bool = False,
    elab_error_terminal: bool = False,
    fallback_mode: str | None = None,
    stage_reasons: Sequence[str] = (),
    raw_error: str | Sequence[str] | None = None,
    extra_meta: Mapping[str, Any] | None = None,
) -> CanonicalCaseResult:
    """Fold real `AuditReport` / `AuditReportV2` execution facts into a `CanonicalCaseResult`."""
    eff_retention = resolve_retention(retention)
    case_id = str(case_record.get("case_id") or case_record.get("id") or "")
    pair_key = str(case_record.get("pair_key") or "")
    resume_keys = case_record.get("resume_keys") or {}
    resume_key = str(
        case_record.get("resume_key")
        or (resume_keys.get(requested_mode) if isinstance(resume_keys, Mapping) else "")
        or ""
    )
    project_group = str(case_record.get("project_group") or "")
    split = str(case_record.get("split") or "all")
    target = str(case_record.get("target") or case_record.get("decl_root") or case_record.get("decl") or "")
    gold_label = str(case_record.get("gold_label") or case_record.get("label") or "")
    gold_version = str(case_record.get("gold_version") or "v1")
    gold_error_category = str(
        case_record.get("error_category") or ("misaligned" if gold_label == "misformalized" else "aligned")
    )
    expected_rules = sorted(str(r) for r in (case_record.get("expected_rules") or []))
    input_verified = bool(case_record.get("input_verified", False))
    reusable = bool(case_record.get("reusable", False))

    decls = list(matched_results) if matched_results is not None else (list(report_v1.results) if report_v1 is not None else [])

    # Derive real AuditReportV2 if caller provided v1 results
    eff_v2 = report_v2
    if eff_v2 is None and report_v1 is not None and not target_error and not execution_error and not elab_error_terminal and fallback_mode is None:
        from lean_faith.pipeline import AuditConfig, AuditRequest, build_v2_report_from_v1

        eff_policy = resolve_effective_policy("audit", fail_on=flag_threshold)
        eff_cfg = AuditConfig(
            decl_name=target or None,
            run_probes=(requested_mode in ("kernel", "llm")),
            run_llm=(requested_mode == "llm"),
            retention=RetentionPolicy(eff_retention),
            use_cache=False,
        )
        req = AuditRequest(
            target=Path(report_v1.target or "BenchCase.lean"),
            config=eff_cfg,
            mode="audit",
        )
        v1_for_v2 = AuditReport(
            lean_version=report_v1.lean_version,
            target=report_v1.target or "BenchCase.lean",
            results=decls,
            errors=list(report_v1.errors),
            excluded_constants=list(report_v1.excluded_constants),
            skipped_unchanged_decls=report_v1.skipped_unchanged_decls,
            external_gate_notes=list(report_v1.external_gate_notes),
        )
        eff_v2 = build_v2_report_from_v1(v1_for_v2, eff_policy, request=req, run_id=run_id)

    # Extract findings from explicit findings, matched v1 decls, or effective v2 report findings
    if findings is not None:
        all_findings: list[Any] = list(findings)
    elif decls:
        all_findings = [f for r in decls for f in r.findings]
    elif eff_v2 is not None and eff_v2.findings:
        suppressed_ids = {
            d.finding_id
            for d in eff_v2.decision.dispositions
            if d.action == DispositionAction.SUPPRESS
        }
        all_findings = [f for f in eff_v2.findings if f.finding_id not in suppressed_ids]
    else:
        all_findings = []

    rules_triggered = sorted({f.rule_id for f in all_findings})
    max_sev: str | None = None
    if all_findings:
        max_sev = max(all_findings, key=lambda f: f.severity.rank()).severity.value

    # Propagate fatal AuditReportV2 decision/diagnostics as execution_error (never scored)
    combined_raw_errors: list[str] = []
    if raw_error is not None:
        if isinstance(raw_error, (list, tuple)):
            combined_raw_errors.extend(str(x) for x in raw_error if x is not None and str(x).strip())
        elif str(raw_error).strip():
            combined_raw_errors.append(str(raw_error).strip())
    if eff_v2 is not None:
        fatal_diags = [e for e in eff_v2.errors if e.impact == DiagnosticImpact.FATAL]
        if eff_v2.decision.completeness == CompletenessStatus.FATAL or fatal_diags:
            execution_error = True
            for e in fatal_diags:
                code_txt = f"{e.code}: {e.message}" if e.message else e.code
                if code_txt not in combined_raw_errors:
                    combined_raw_errors.append(code_txt)
            if not fatal_diags and not combined_raw_errors:
                combined_raw_errors.append("fatal_decision")

    checks_list: list[CheckRun] = list(eff_v2.checks) if eff_v2 is not None else []
    check_summaries, exec_source, usage = _summarize_check_runs(checks_list)

    # Fallback mode usage if no CheckRun was present (e.g., text-only LLM fallback)
    if not checks_list and decls:
        tok_in = sum(max(0, int(r.llm_verdict.prompt_tokens or 0)) for r in decls)
        tok_out = sum(max(0, int(r.llm_verdict.completion_tokens or 0)) for r in decls)
        calls = sum(max(0, int(r.llm_verdict.model_calls or 0)) for r in decls)
        usage = {
            "historical_input": None,
            "historical_output": None,
            "model_calls": calls,
            "new_input": tok_in,
            "new_output": tok_out,
            "total_new_tokens": tok_in + tok_out,
        }
        exec_source = ExecutionSource.LIVE.value
    elif not checks_list and fallback_mode and extra_meta:
        tok_in = max(0, int(extra_meta.get("prompt_tokens") or 0))
        tok_out = max(0, int(extra_meta.get("completion_tokens") or 0))
        calls = max(0, int(extra_meta.get("model_calls") or 0))
        usage = {
            "historical_input": None,
            "historical_output": None,
            "model_calls": calls,
            "new_input": tok_in,
            "new_output": tok_out,
            "total_new_tokens": tok_in + tok_out,
        }
        exec_source = ExecutionSource.LIVE.value

    # Real incomplete / model_error / abstain signals
    nested_incomplete_reasons: list[str] = []
    for r in decls:
        for reason in extract_incomplete_reasons(r):
            if reason not in nested_incomplete_reasons:
                nested_incomplete_reasons.append(reason)

    decl_probe_incomplete = any(
        r.probe_status == "incomplete" or r.dynamic_probes.probe_status == "incomplete" for r in decls
    )
    check_required_incomplete = any(
        c.required and c.status in (CheckStatus.INCOMPLETE, CheckStatus.ERROR)
        for c in checks_list
        if c.layer != CheckLayer.L3_LLM
    )
    # In static mode, kernel probes are NOT required; do not mark incomplete for skipped L2
    incomplete = bool(
        (requested_mode in ("kernel", "llm") and (decl_probe_incomplete or check_required_incomplete))
        or (
            requested_mode == "static"
            and any(
                c.required and c.status == CheckStatus.INCOMPLETE and c.layer == CheckLayer.L1_STATIC
                for c in checks_list
            )
        )
    )

    llm_verdict_str: str | None = None
    model_error = False
    abstained = False
    llm_error_reasons: list[str] = []
    llm_abstain_reasons: list[str] = []
    extra_incomplete_reasons: list[str] = []
    if decls and requested_mode == "llm":
        ran_llms = [r.llm_verdict for r in decls if r.llm_verdict.ran]
        unrun_llms = [r for r in decls if not r.llm_verdict.ran]
        if unrun_llms and not fallback_mode:
            incomplete = True
            if "llm_not_run" not in extra_incomplete_reasons:
                extra_incomplete_reasons.append("llm_not_run")
        errored_verdicts: list[str] = []
        scored_verdicts: list[str] = []
        for llm_res in ran_llms:
            if (
                llm_res.stage_status == "error"
                or llm_res.error_reason
                or llm_res.verdict not in ("ALIGNED", "SUSPICIOUS", "MISFORMALIZED", "UNDECIDABLE")
            ):
                model_error = True
                if llm_res.verdict:
                    errored_verdicts.append(llm_res.verdict)
                if llm_res.error_reason and llm_res.error_reason not in llm_error_reasons:
                    llm_error_reasons.append(llm_res.error_reason)
            elif llm_res.verdict == "UNDECIDABLE" or llm_res.stage_status == "abstained":
                abstained = True
                if llm_res.abstain_reason and llm_res.abstain_reason not in llm_abstain_reasons:
                    llm_abstain_reasons.append(llm_res.abstain_reason)
            else:
                scored_verdicts.append(llm_res.verdict)
        if model_error:
            if "UNDECIDABLE" in errored_verdicts:
                llm_verdict_str = "UNDECIDABLE"
            elif errored_verdicts:
                llm_verdict_str = sorted(errored_verdicts)[0]
        elif abstained:
            llm_verdict_str = "UNDECIDABLE"
        elif scored_verdicts:
            for cand in ("MISFORMALIZED", "SUSPICIOUS", "ALIGNED"):
                if cand in scored_verdicts:
                    llm_verdict_str = cand
                    break
        elif not fallback_mode and any(c.layer == CheckLayer.L3_LLM and c.required and c.status == CheckStatus.INCOMPLETE for c in checks_list):
            incomplete = True
    elif fallback_mode == "llm_uncompiled_fallback" and extra_meta:
        lv = extra_meta.get("llm_verdict")
        if isinstance(lv, str) and lv:
            llm_verdict_str = lv
            if lv == "UNDECIDABLE":
                abstained = True
        if extra_meta.get("llm_stage_status") == "error":
            model_error = True
        elif extra_meta.get("llm_stage_status") == "abstained":
            abstained = True

    if eff_v2 is not None and requested_mode == "llm":
        if any(c.layer == CheckLayer.L3_LLM and c.required and c.status == CheckStatus.ERROR for c in checks_list):
            model_error = True
        if not model_error and not abstained and eff_v2.decision.alignment == AlignmentStatus.ABSTAINED:
            abstained = True

    # Enforce real execution records and required layers when not already error/fallback
    if not (target_error or execution_error or elab_error_terminal or fallback_mode):
        if not checks_list and not decls:
            incomplete = True
            extra_incomplete_reasons.append("no_execution_records")
        elif checks_list:
            if requested_mode == "static":
                required_layers: tuple[CheckLayer, ...] = (CheckLayer.L1_STATIC,)
            elif requested_mode == "kernel":
                required_layers = (CheckLayer.L1_STATIC, CheckLayer.L2_PROBE)
            else:
                required_layers = (CheckLayer.L1_STATIC, CheckLayer.L2_PROBE, CheckLayer.L3_LLM)
            for layer in required_layers:
                layer_checks = [c for c in checks_list if c.layer == layer]
                if not layer_checks:
                    incomplete = True
                    extra_incomplete_reasons.append(f"missing_required_layer:{layer.value}")
                    continue
                for c in layer_checks:
                    if not c.required:
                        continue
                    if c.status == CheckStatus.ERROR:
                        if layer == CheckLayer.L3_LLM:
                            model_error = True
                        else:
                            incomplete = True
                            extra_incomplete_reasons.append(c.reason_code or f"layer_error:{layer.value}")
                    elif c.status in (
                        CheckStatus.INCOMPLETE,
                        CheckStatus.DISABLED,
                        CheckStatus.NOT_APPLICABLE,
                    ):
                        incomplete = True
                        extra_incomplete_reasons.append(c.reason_code or f"missing_required_layer:{layer.value}")
                if not any(c.status in (CheckStatus.COMPLETED, CheckStatus.ERROR) for c in layer_checks):
                    incomplete = True
                    extra_incomplete_reasons.append(f"missing_required_layer:{layer.value}")
        if eff_v2 is not None and eff_v2.decision.completeness == CompletenessStatus.INCOMPLETE and not model_error:
            incomplete = True

    # Also treat explicit fallback_mode as fallback_succeeded unless a higher-priority error occurred
    fallback_succeeded = bool(fallback_mode) and not (target_error or execution_error or elab_error_terminal or model_error)

    terminal_status = classify_terminal_status(
        target_error=target_error,
        execution_error=execution_error,
        elab_error_terminal=elab_error_terminal,
        model_error=model_error,
        fallback_succeeded=fallback_succeeded,
        incomplete=incomplete,
        abstained=abstained,
    )

    actual_layer = _derive_actual_layer(
        requested_mode=requested_mode,
        checks=checks_list,
        fallback_mode=fallback_mode if fallback_succeeded else None,
        target_error=target_error,
        execution_error=execution_error,
        elab_error_terminal=elab_error_terminal,
        incomplete=incomplete,
        model_error=model_error,
    )

    # Probe status reflects actual L2 execution
    if fallback_mode:
        probe_status = "skipped"
    elif elab_error_terminal:
        probe_status = "error"
    elif decl_probe_incomplete or any(c.layer == CheckLayer.L2_PROBE and c.status == CheckStatus.INCOMPLETE for c in checks_list):
        probe_status = "incomplete"
    elif any(c.layer == CheckLayer.L2_PROBE and c.status == CheckStatus.COMPLETED for c in checks_list) or decls and any(r.probe_status == "complete" for r in decls):
        probe_status = "complete"
    else:
        probe_status = "skipped"

    # Flagged status reflects actual obtained findings; outcome ONLY set when scored
    flagged_val: bool | None = None
    outcome_val: Literal["TP", "FP", "TN", "FN"] | None = None
    if all_findings or terminal_status in ("scored", "fallback", "incomplete", "abstain"):
        flagged_val = is_findings_flagged(all_findings, flag_threshold)
    if terminal_status == "scored" and flagged_val is not None:
        gold_mis = gold_label == "misformalized"
        outcome_val = ("TP" if flagged_val else "FN") if gold_mis else ("FP" if flagged_val else "TN")

    # Structured sanitized reason codes & error category
    err_cat: str | None = None
    reason_codes: list[str] = []
    if terminal_status == "error":
        default_cat = "elab_error" if elab_error_terminal else ("target_error" if target_error else ("model_error" if model_error else "execution_error"))
        if combined_raw_errors:
            eff_raw_error: str | Sequence[str] | None = combined_raw_errors
        elif model_error and llm_error_reasons:
            eff_raw_error = sorted(llm_error_reasons)
        else:
            eff_raw_error = raw_error
        err_cat, reason_codes, err_digest = sanitize_error_info(eff_raw_error, default_category=default_cat)
        if not reason_codes:
            reason_codes.append(default_cat)
        if err_digest:
            extra_meta = {**dict(extra_meta), "error_digest": err_digest} if extra_meta else {"error_digest": err_digest}
    elif terminal_status == "incomplete":
        err_cat = "incomplete"
        for r in [*nested_incomplete_reasons, *extra_incomplete_reasons]:
            code = sanitize_reason_code(r, fallback="probe_incomplete")
            if code not in reason_codes:
                reason_codes.append(code)
        for c in checks_list:
            if c.status == CheckStatus.INCOMPLETE and c.reason_code:
                code = sanitize_reason_code(c.reason_code, fallback="probe_incomplete")
                if code not in reason_codes:
                    reason_codes.append(code)
        if not reason_codes:
            reason_codes.append("probe_incomplete")
    elif terminal_status == "fallback":
        err_cat = "elab_error"
        for sr in stage_reasons:
            code = sanitize_reason_code(sr, fallback="elab_error")
            if code not in reason_codes:
                reason_codes.append(code)
        if not reason_codes:
            reason_codes.append("elab_error")
    elif terminal_status == "abstain":
        err_cat = None
        for raw_ar in sorted(llm_abstain_reasons):
            code = sanitize_reason_code(raw_ar, fallback="llm_undecidable")
            if code not in reason_codes:
                reason_codes.append(code)
        for c in sorted(checks_list, key=lambda x: x.check_id):
            if c.layer == CheckLayer.L3_LLM and c.reason_code:
                code = sanitize_reason_code(c.reason_code, fallback="llm_undecidable")
                if code not in reason_codes:
                    reason_codes.append(code)
        if not reason_codes:
            reason_codes.append("llm_undecidable")

    sanitized_stage_reasons: list[str] = []
    for sr in stage_reasons:
        code = sanitize_reason_code(sr, fallback="elab_error")
        if code not in sanitized_stage_reasons:
            sanitized_stage_reasons.append(code)
    for r in nested_incomplete_reasons:
        if terminal_status == "incomplete":
            code = sanitize_reason_code(r, fallback="probe_incomplete")
            if code not in sanitized_stage_reasons:
                sanitized_stage_reasons.append(code)

    replay_lims: list[str] = []
    if eff_retention == "digest_only":
        replay_lims.append("retention=digest_only: raw specs, formal code, translations, witnesses, and error echoes are not persisted")
    if not input_verified or not reusable:
        replay_lims.append("case input unverified or non-reusable")

    safe_extra: dict[str, Any] = {}
    if extra_meta:
        # Keep only non-raw scalar metadata in canonical extra_meta
        for k in sorted(extra_meta.keys()):
            if k in _RAW_CONTENT_FIELDS or _is_secret_key(k):
                continue
            v = extra_meta[k]
            if isinstance(v, (bool, int, float)) or v is None or isinstance(v, str) and k in ("error_digest", "target_status", "sci_pred", "model_used", "llm_verdict", "llm_stage_status"):
                safe_extra[k] = v

    certified_count = _count_certified_evidence(eff_v2, decls)

    return CanonicalCaseResult(
        case_id=case_id,
        pair_key=pair_key,
        experiment_key=experiment_key,
        resume_key=resume_key,
        project_group=project_group,
        split=split,
        target=target,
        gold_label=gold_label,
        gold_version=gold_version,
        gold_error_category=gold_error_category,
        expected_rules=expected_rules,
        requested_mode=requested_mode,
        terminal_status=terminal_status,
        actual_execution_layer=actual_layer,
        execution_source=exec_source,
        probe_status=probe_status,
        flagged=flagged_val,
        outcome=outcome_val,
        rules_triggered=rules_triggered,
        max_severity=max_sev,
        llm_verdict=llm_verdict_str,
        certified_count=certified_count,
        error_category=err_cat,
        reason_codes=reason_codes,
        stage_reasons=sanitized_stage_reasons,
        checks=check_summaries,
        usage=usage,
        elapsed_ms=max(0, int(elapsed_ms)),
        attempt_seq=max(1, int(attempt_seq)),
        retention=eff_retention,
        replay_allowed=(eff_retention == "replay_allowed"),
        replay_limitations=replay_lims,
        input_verified=input_verified,
        reusable=reusable,
        run_id=run_id,
        committed_at=_utc_now_iso(),
        extra_meta=safe_extra,
    )


def project_legacy_row(
    case_result: CanonicalCaseResult,
    *,
    source: str = "",
    dataset: str = "",
    error_detail: Any = None,
    elab_error_detail: str | None = None,
    target_resolution: Mapping[str, Any] | None = None,
    model_used: str | None = None,
    sci_pred: str | None = None,
    missing_context: list[str] | None = None,
    summary: str = "",
    witness: str = "",
    include_dataset_fields: bool = False,
    is_seed: bool = False,
) -> dict[str, Any]:
    """Project a `CanonicalCaseResult` into the legacy Benchmark detail dictionary.

    Compatibility rules:
    - `incomplete` sets `verdict = "KERNEL_INCOMPLETE"`, `error = "Kernel probes incomplete: ..."`,
      preserves `rules_triggered`, and omits `outcome` (so legacy `m.errors` counts it once).
    - `fallback` preserves legacy `outcome` (`TP`/`FP`/`TN`/`FN`) ONLY in this compatibility view;
      the canonical `CanonicalCaseResult` keeps `outcome = None` and `terminal_status = "fallback"`.
    - `error` sets `error` and omits `outcome`.
    - `abstain` sets `verdict = "UNDECIDABLE"`, preserves `rules_triggered`, and omits `outcome`.
    - `scored` keeps full legacy fields and `outcome`.
    """
    gold_mis = case_result.gold_label == "misformalized"
    is_digest_only = case_result.retention == "digest_only"
    safe_summary = "" if is_digest_only else summary
    safe_witness = "" if is_digest_only else witness
    if is_digest_only:
        safe_err_cat = sanitize_reason_code(case_result.error_category, fallback="error")
        safe_reason_list = list(
            dict.fromkeys(
                sanitize_reason_code(c, fallback=safe_err_cat)
                for c in case_result.reason_codes
            )
        )
        stage_fallback = "elab_error" if case_result.terminal_status == "fallback" else "probe_incomplete"
        safe_stage_list = list(
            dict.fromkeys(
                sanitize_reason_code(c, fallback=stage_fallback)
                for c in case_result.stage_reasons
            )
        )
    else:
        safe_err_cat = case_result.error_category or "error"
        safe_reason_list = list(case_result.reason_codes)
        safe_stage_list = list(case_result.stage_reasons)
    safe_err_codes = "; ".join(safe_reason_list) or safe_err_cat
    safe_elab_codes = "; ".join(safe_stage_list or safe_reason_list or ["elab_error"])
    safe_incomplete_str = "; ".join(safe_stage_list or safe_reason_list or ["unknown"])

    if is_seed:
        if case_result.terminal_status == "error":
            eff_err_val: Any = (
                (safe_reason_list or [safe_err_cat])
                if is_digest_only
                else (error_detail if error_detail is not None else (case_result.reason_codes or ["error"]))
            )
            row: dict[str, Any] = {
                "id": case_result.case_id,
                "decl": case_result.target,
                "execution_mode": case_result.actual_execution_layer or f"lean_{case_result.requested_mode}_error",
                "error": eff_err_val,
            }
            if case_result.rules_triggered:
                row["rules_triggered"] = list(case_result.rules_triggered)
            if case_result.max_severity is not None:
                row["max_severity"] = case_result.max_severity
            if case_result.flagged is not None:
                row["flagged"] = bool(case_result.flagged)
            if case_result.extra_meta.get("target_status"):
                row["target_status"] = case_result.extra_meta["target_status"]
            if target_resolution is not None:
                row["target_resolution"] = (
                    {k: v for k, v in dict(target_resolution).items() if k != "reason"}
                    if is_digest_only
                    else dict(target_resolution)
                )
            return row
        if case_result.terminal_status == "incomplete":
            reason_str = safe_incomplete_str
            return {
                "id": case_result.case_id,
                "decl": case_result.target,
                "project_group": case_result.project_group,
                "gold": case_result.gold_label,
                "error_category": case_result.gold_error_category,
                "execution_mode": case_result.actual_execution_layer or "lean_kernel_incomplete",
                "verdict": "KERNEL_INCOMPLETE",
                "probe_status": "incomplete",
                "rules_triggered": list(case_result.rules_triggered),
                "max_severity": case_result.max_severity or "pass",
                "error": f"Kernel probes incomplete: {reason_str}",
            }
        if case_result.terminal_status == "abstain":
            return {
                "id": case_result.case_id,
                "decl": case_result.target,
                "project_group": case_result.project_group,
                "gold": case_result.gold_label,
                "error_category": case_result.gold_error_category,
                "execution_mode": case_result.actual_execution_layer,
                "verdict": case_result.llm_verdict or "UNDECIDABLE",
                "flagged": bool(case_result.flagged),
                "rules_triggered": list(case_result.rules_triggered),
                "max_severity": case_result.max_severity or "pass",
            }
        if case_result.terminal_status == "fallback":
            flagged = bool(case_result.flagged)
            if case_result.actual_execution_layer == "llm_uncompiled_fallback":
                verdict_label = case_result.llm_verdict or ("MISFORMALIZED" if flagged else "ALIGNED")
            else:
                verdict_label = "STATIC_FLAGGED" if flagged else "STATIC_CLEAN"
            return {
                "id": case_result.case_id,
                "decl": case_result.target,
                "project_group": case_result.project_group,
                "gold": case_result.gold_label,
                "error_category": case_result.gold_error_category,
                "execution_mode": case_result.actual_execution_layer,
                "verdict": verdict_label,
                "probe_status": "skipped",
                "flagged": flagged,
                "elab_error": (
                    safe_elab_codes
                    if is_digest_only
                    else (elab_error_detail if elab_error_detail is not None else safe_elab_codes)
                ),
                "rules_triggered": list(case_result.rules_triggered),
                "max_severity": case_result.max_severity or "pass",
            }
        return {
            "id": case_result.case_id,
            "decl": case_result.target,
            "project_group": case_result.project_group,
            "gold": case_result.gold_label,
            "error_category": case_result.gold_error_category,
            "execution_mode": case_result.actual_execution_layer,
            "flagged": bool(case_result.flagged),
            "outcome": case_result.outcome,
            "rules_triggered": list(case_result.rules_triggered),
            "max_severity": case_result.max_severity or "pass",
        }

    base: dict[str, Any] = {
        "id": case_result.case_id,
        "source": source,
        "project_group": case_result.project_group,
        "gold": case_result.gold_label,
        "error_category": case_result.gold_error_category,
    }
    if include_dataset_fields:
        base["dataset"] = dataset or case_result.project_group
        base["missing_context"] = list(missing_context or [])

    tokens = int(case_result.usage.get("total_new_tokens") or 0)
    eff_model = model_used or case_result.extra_meta.get("model_used") or f"ablation:{case_result.requested_mode}"
    eff_sci = sci_pred or case_result.extra_meta.get("sci_pred") or (",".join(case_result.rules_triggered) or "NONE")

    if case_result.terminal_status == "error":
        if case_result.actual_execution_layer == "lean_kernel_error" and case_result.error_category == "elab_error":
            elab_err_msg = (
                f"Lean kernel elaboration failed: {safe_err_codes}"
                if is_digest_only
                else (
                    error_detail
                    if error_detail is not None
                    else f"Lean kernel elaboration failed: {'; '.join(case_result.reason_codes or ['elab_error'])}"
                )
            )
            return {
                **base,
                "verdict": "ELAB_ERROR",
                "model_used": eff_model,
                "execution_mode": "lean_kernel_error",
                "probe_status": "error",
                "rules_triggered": list(case_result.rules_triggered),
                "sci_pred": eff_sci,
                "summary": "",
                "witness": "",
                "error": elab_err_msg,
                "tokens": tokens,
            }
        err_row: dict[str, Any] = {
            **base,
            "execution_mode": case_result.actual_execution_layer or f"lean_{case_result.requested_mode}_error",
            "error": (
                safe_err_codes
                if is_digest_only
                else (error_detail if error_detail is not None else safe_err_codes)
            ),
            "tokens": tokens,
        }
        if case_result.rules_triggered:
            err_row["rules_triggered"] = list(case_result.rules_triggered)
        if case_result.max_severity is not None:
            err_row["max_severity"] = case_result.max_severity
        if case_result.flagged is not None:
            err_row["flagged"] = bool(case_result.flagged)
        if case_result.extra_meta.get("target_status"):
            err_row["target_status"] = case_result.extra_meta["target_status"]
        if target_resolution is not None:
            err_row["target_resolution"] = (
                {k: v for k, v in dict(target_resolution).items() if k != "reason"}
                if is_digest_only
                else dict(target_resolution)
            )
        return err_row

    if case_result.terminal_status == "incomplete":
        reason_str = safe_incomplete_str
        return {
            **base,
            "verdict": "KERNEL_INCOMPLETE",
            "model_used": eff_model,
            "execution_mode": case_result.actual_execution_layer or "lean_kernel_incomplete",
            "probe_status": "incomplete",
            "rules_triggered": list(case_result.rules_triggered),
            "sci_pred": eff_sci,
            "summary": safe_summary,
            "witness": safe_witness,
            "error": f"Kernel probes incomplete: {reason_str}",
            "tokens": tokens,
        }

    if case_result.terminal_status == "fallback":
        flagged = bool(case_result.flagged)
        # Legacy compatibility ONLY: fallback keeps TP/FP/TN/FN in the compat projection.
        compat_outcome = ("TP" if flagged else "FN") if gold_mis else ("FP" if flagged else "TN")
        if case_result.actual_execution_layer == "llm_uncompiled_fallback":
            verdict_label = case_result.llm_verdict or ("MISFORMALIZED" if flagged else "ALIGNED")
        else:
            verdict_label = "STATIC_FLAGGED" if flagged else "STATIC_CLEAN"
        return {
            **base,
            "verdict": verdict_label,
            "model_used": eff_model,
            "execution_mode": case_result.actual_execution_layer,
            "probe_status": "skipped",
            "elab_error": (
                safe_elab_codes
                if is_digest_only
                else (elab_error_detail if elab_error_detail is not None else safe_elab_codes)
            ),
            "rules_triggered": list(case_result.rules_triggered),
            "sci_pred": eff_sci,
            "missing_context": list(missing_context or []),
            "summary": safe_summary,
            "witness": safe_witness,
            "outcome": compat_outcome,
            "tokens": tokens,
        }

    if case_result.terminal_status == "abstain":
        return {
            **base,
            "verdict": case_result.llm_verdict or "UNDECIDABLE",
            "model_used": eff_model,
            "execution_mode": case_result.actual_execution_layer,
            "probe_status": case_result.probe_status,
            "rules_triggered": list(case_result.rules_triggered),
            "sci_pred": eff_sci,
            "missing_context": list(missing_context or []),
            "summary": safe_summary,
            "witness": safe_witness,
            "tokens": tokens,
        }

    # Scored terminal state
    flagged = bool(case_result.flagged)
    if case_result.requested_mode == "llm":
        verdict_label = case_result.llm_verdict or ("MISFORMALIZED" if flagged else "ALIGNED")
    elif case_result.requested_mode == "kernel":
        verdict_label = "KERNEL_FLAGGED" if flagged else "KERNEL_CLEAN"
    else:
        verdict_label = "STATIC_FLAGGED" if flagged else "STATIC_CLEAN"
    out_row: dict[str, Any] = {
        **base,
        "verdict": verdict_label,
        "model_used": eff_model,
        "execution_mode": case_result.actual_execution_layer,
        "probe_status": case_result.probe_status,
        "rules_triggered": list(case_result.rules_triggered),
        "sci_pred": eff_sci,
        "summary": safe_summary,
        "witness": safe_witness,
        "outcome": case_result.outcome,
        "tokens": tokens,
    }
    if missing_context is not None or include_dataset_fields or case_result.requested_mode == "llm":
        out_row["missing_context"] = list(missing_context or [])
    return out_row


def project_legacy_metrics(
    *,
    dataset: str,
    total: int,
    legacy_rows: Sequence[Mapping[str, Any]],
    ablation_mode: str,
    project_split: str,
    flag_threshold: str,
    total_tokens: int | None = None,
) -> BenchMetrics:
    """Build legacy `BenchMetrics` strictly from projected legacy compatibility rows."""
    from lean_faith.bench_metrics import compute_bootstrap_ci, compute_per_category_recall

    rows = [dict(r) for r in legacy_rows]
    tp = sum(1 for d in rows if d.get("outcome") == "TP")
    fp = sum(1 for d in rows if d.get("outcome") == "FP")
    tn = sum(1 for d in rows if d.get("outcome") == "TN")
    fn = sum(1 for d in rows if d.get("outcome") == "FN")
    errors = sum(1 for d in rows if "error" in d)
    toks = (
        int(total_tokens)
        if total_tokens is not None
        else sum(int(d.get("tokens", 0)) for d in rows)
    )
    return BenchMetrics(
        dataset=dataset,
        total=total,
        tp=tp,
        fp=fp,
        tn=tn,
        fn=fn,
        total_tokens=toks,
        errors=errors,
        ablation_mode=ablation_mode,
        project_split=project_split,
        flag_threshold=flag_threshold,
        execution_modes=_tally_execution_modes(rows),
        bootstrap_ci_95=compute_bootstrap_ci([str(d.get("outcome", "")) for d in rows]),
        per_category_recall=compute_per_category_recall(rows),
    )


def _validate_safe_artifact_ref(exp_dir: Path, artifact_ref: str) -> Path | None:
    if not artifact_ref or os.path.isabs(artifact_ref):
        return None
    norm = artifact_ref.replace("\\", "/")
    if norm.startswith("/") or ".." in Path(norm).parts:
        return None
    try:
        root_res = exp_dir.resolve()
        full = (root_res / norm).resolve()
        if not full.is_relative_to(root_res):
            return None
        return full
    except OSError:
        return None


def load_experiment_state(
    experiment_dir: Path,
    *,
    expected_experiment_key: str,
    expected_mode: SingleBenchMode,
) -> LoadedExperimentState:
    """Load, validate, deduplicate, and anomaly-check an isolated experiment directory."""
    anomalies: list[CheckpointAnomaly] = []
    conflicts: list[dict[str, Any]] = []
    history_by_pair: dict[str, list[dict[str, Any]]] = {}
    latest_by_pair: dict[str, dict[str, Any]] = {}
    duplicate_count = 0

    meta_path = experiment_dir / "experiment.json"
    log_path = experiment_dir / "attempts.jsonl"
    results_dir = experiment_dir / "results"

    if not experiment_dir.exists():
        return LoadedExperimentState(
            experiment_dir=experiment_dir,
            experiment_key=expected_experiment_key,
            mode=expected_mode,
            valid_meta=True,
            invalid_reason=None,
            latest_by_pair={},
            history_by_pair={},
            conflicts=[],
            anomalies=[],
            duplicate_count=0,
            summary_allowed=True,
        )

    if not meta_path.is_file():
        reason = (
            "missing experiment.json; existing directory cannot be reused"
            if (log_path.exists() or results_dir.exists())
            else None
        )
        if reason:
            anomalies.append(
                CheckpointAnomaly(
                    code="missing_experiment_meta",
                    message=reason,
                    path="experiment.json",
                )
            )
            return LoadedExperimentState(
                experiment_dir=experiment_dir,
                experiment_key=expected_experiment_key,
                mode=expected_mode,
                valid_meta=False,
                invalid_reason=reason,
                latest_by_pair={},
                history_by_pair={},
                conflicts=[],
                anomalies=anomalies,
                duplicate_count=0,
                summary_allowed=False,
            )
        return LoadedExperimentState(
            experiment_dir=experiment_dir,
            experiment_key=expected_experiment_key,
            mode=expected_mode,
            valid_meta=True,
            invalid_reason=None,
            latest_by_pair={},
            history_by_pair={},
            conflicts=[],
            anomalies=[],
            duplicate_count=0,
            summary_allowed=True,
        )

    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        reason = f"corrupt experiment.json: {type(exc).__name__}"
        anomalies.append(CheckpointAnomaly(code="corrupt_experiment_meta", message=reason, path="experiment.json"))
        return LoadedExperimentState(
            experiment_dir=experiment_dir,
            experiment_key=expected_experiment_key,
            mode=expected_mode,
            valid_meta=False,
            invalid_reason=reason,
            latest_by_pair={},
            history_by_pair={},
            conflicts=[],
            anomalies=anomalies,
            duplicate_count=0,
            summary_allowed=False,
        )

    if not isinstance(meta, Mapping):
        reason = "experiment.json is not a JSON object"
        anomalies.append(CheckpointAnomaly(code="invalid_experiment_meta", message=reason, path="experiment.json"))
        return LoadedExperimentState(
            experiment_dir=experiment_dir,
            experiment_key=expected_experiment_key,
            mode=expected_mode,
            valid_meta=False,
            invalid_reason=reason,
            latest_by_pair={},
            history_by_pair={},
            conflicts=[],
            anomalies=anomalies,
            duplicate_count=0,
            summary_allowed=False,
        )

    if meta.get("protocol_version") != CHECKPOINT_PROTOCOL_VERSION:
        reason = f"incompatible protocol_version={meta.get('protocol_version')!r} (expected {CHECKPOINT_PROTOCOL_VERSION!r})"
        anomalies.append(CheckpointAnomaly(code="protocol_mismatch", message=reason, path="experiment.json"))
        return LoadedExperimentState(
            experiment_dir=experiment_dir,
            experiment_key=expected_experiment_key,
            mode=expected_mode,
            valid_meta=False,
            invalid_reason=reason,
            latest_by_pair={},
            history_by_pair={},
            conflicts=[],
            anomalies=anomalies,
            duplicate_count=0,
            summary_allowed=False,
        )

    if meta.get("mode") != expected_mode:
        reason = f"mode mismatch: stored {meta.get('mode')!r}, requested {expected_mode!r}"
        anomalies.append(CheckpointAnomaly(code="mode_mismatch", message=reason, path="experiment.json"))
        return LoadedExperimentState(
            experiment_dir=experiment_dir,
            experiment_key=expected_experiment_key,
            mode=expected_mode,
            valid_meta=False,
            invalid_reason=reason,
            latest_by_pair={},
            history_by_pair={},
            conflicts=[],
            anomalies=anomalies,
            duplicate_count=0,
            summary_allowed=False,
        )

    if meta.get("experiment_key") != expected_experiment_key:
        reason = "experiment_key mismatch; cannot reuse records across different experiments"
        anomalies.append(CheckpointAnomaly(code="experiment_key_mismatch", message=reason, path="experiment.json"))
        return LoadedExperimentState(
            experiment_dir=experiment_dir,
            experiment_key=expected_experiment_key,
            mode=expected_mode,
            valid_meta=False,
            invalid_reason=reason,
            latest_by_pair={},
            history_by_pair={},
            conflicts=[],
            anomalies=anomalies,
            duplicate_count=0,
            summary_allowed=False,
        )

    # Track seen (pair_key, attempt_seq) -> canonical committed entry
    seen_entries: dict[tuple[str, int], dict[str, Any]] = {}
    conflicted_keys: set[tuple[str, int]] = set()
    referenced_relpaths: set[str] = set()
    reserved_seqs_by_pair: dict[str, set[int]] = {}

    quarantined_lines: dict[tuple[int, str], str] = {}
    if log_path.is_file():
        raw_bytes = log_path.read_bytes()
        lines = raw_bytes.split(b"\n")
        ends_with_nl = raw_bytes.endswith(b"\n")
        # If ends with newline, last split element is empty bytes
        if ends_with_nl and lines and lines[-1] == b"":
            lines = lines[:-1]
        total_lines = len(lines)
        for line_no, raw_line in enumerate(lines, start=1):
            if not raw_line.strip():
                continue
            is_tail = (line_no == total_lines) and (not ends_with_nl)
            line_digest = _sha256_bytes(raw_line)
            try:
                text_line = raw_line.decode("utf-8")
                rec = json.loads(text_line)
            except (UnicodeDecodeError, json.JSONDecodeError):
                code = "truncated_tail_line" if is_tail else "corrupt_log_line"
                anomalies.append(
                    CheckpointAnomaly(
                        code=code,
                        message=f"{code} in attempts.jsonl at line {line_no}",
                        path="attempts.jsonl",
                        line_number=line_no,
                        digest=line_digest,
                    )
                )
                continue

            if not isinstance(rec, Mapping):
                anomalies.append(
                    CheckpointAnomaly(
                        code="invalid_log_entry",
                        message=f"attempts.jsonl line {line_no} is not a JSON object",
                        path="attempts.jsonl",
                        line_number=line_no,
                        digest=line_digest,
                    )
                )
                continue

            if rec.get("record_type") == "quarantine":
                if rec.get("experiment_key") != expected_experiment_key or rec.get("mode") != expected_mode:
                    anomalies.append(
                        CheckpointAnomaly(
                            code="log_experiment_mismatch",
                            message=f"attempts.jsonl line {line_no} quarantine record experiment_key or mode mismatch",
                            path="attempts.jsonl",
                            line_number=line_no,
                            digest=line_digest,
                        )
                    )
                    continue
                try:
                    q_line_no = int(rec.get("quarantined_line_number") or 0)
                except (TypeError, ValueError):
                    q_line_no = 0
                q_digest = str(rec.get("quarantined_digest") or "")
                q_code = str(rec.get("code") or "truncated_tail_line")
                if q_line_no >= 1 and q_digest:
                    quarantined_lines[(q_line_no, q_digest)] = q_code
                continue

            required_keys = (
                "experiment_key",
                "mode",
                "case_id",
                "pair_key",
                "resume_key",
                "attempt_seq",
                "artifact_ref",
                "artifact_sha256",
                "terminal_status",
            )
            missing = [k for k in required_keys if rec.get(k) in (None, "")]
            if missing:
                anomalies.append(
                    CheckpointAnomaly(
                        code="incomplete_log_entry",
                        message=f"attempts.jsonl line {line_no} missing field(s): {', '.join(missing)}",
                        path="attempts.jsonl",
                        line_number=line_no,
                        digest=line_digest,
                    )
                )
                continue

            if rec.get("experiment_key") != expected_experiment_key or rec.get("mode") != expected_mode:
                anomalies.append(
                    CheckpointAnomaly(
                        code="log_experiment_mismatch",
                        message=f"attempts.jsonl line {line_no} experiment_key or mode does not match store",
                        path="attempts.jsonl",
                        line_number=line_no,
                        pair_key=str(rec.get("pair_key")),
                        attempt_seq=int(rec.get("attempt_seq") or 0),
                        digest=line_digest,
                    )
                )
                continue

            term_status = str(rec.get("terminal_status"))
            if term_status not in VALID_TERMINAL_STATUSES:
                anomalies.append(
                    CheckpointAnomaly(
                        code="invalid_terminal_status",
                        message=f"attempts.jsonl line {line_no} has invalid terminal_status={term_status!r}",
                        path="attempts.jsonl",
                        line_number=line_no,
                        pair_key=str(rec.get("pair_key")),
                        digest=line_digest,
                    )
                )
                continue

            try:
                seq = int(rec["attempt_seq"])
            except (TypeError, ValueError):
                anomalies.append(
                    CheckpointAnomaly(
                        code="invalid_attempt_seq",
                        message=f"attempts.jsonl line {line_no} has invalid attempt_seq",
                        path="attempts.jsonl",
                        line_number=line_no,
                        digest=line_digest,
                    )
                )
                continue
            if seq < 1:
                anomalies.append(
                    CheckpointAnomaly(
                        code="invalid_attempt_seq",
                        message=f"attempts.jsonl line {line_no} has attempt_seq < 1",
                        path="attempts.jsonl",
                        line_number=line_no,
                        digest=line_digest,
                    )
                )
                continue

            pair_key = str(rec["pair_key"])
            art_ref = str(rec["artifact_ref"]).replace("\\", "/")
            expected_sha = str(rec["artifact_sha256"])

            reserved_seqs_by_pair.setdefault(pair_key, set()).add(seq)
            key = (pair_key, seq)
            if key in seen_entries:
                prev = seen_entries[key]
                same_digest = (
                    prev["artifact_sha256"] == expected_sha
                    and prev["terminal_status"] == term_status
                    and prev["resume_key"] == str(rec["resume_key"])
                    and prev["artifact_ref"] == art_ref
                    and prev["case_id"] == str(rec["case_id"])
                    and prev["experiment_key"] == str(rec["experiment_key"])
                    and prev["mode"] == str(rec["mode"])
                )
                if same_digest:
                    duplicate_count += 1
                    anomalies.append(
                        CheckpointAnomaly(
                            code="duplicate_idempotent",
                            message=f"duplicate identical commit for pair_key={_key_short(pair_key)} seq={seq} ignored",
                            path="attempts.jsonl",
                            line_number=line_no,
                            pair_key=pair_key,
                            attempt_seq=seq,
                            digest=expected_sha,
                        )
                    )
                    continue
                conflicted_keys.add(key)
                conflict = {
                    "attempt_seq": seq,
                    "case_id": str(rec["case_id"]),
                    "code": "attempt_digest_conflict",
                    "existing_artifact_sha256": prev["artifact_sha256"],
                    "incoming_artifact_sha256": expected_sha,
                    "line_number": line_no,
                    "pair_key": pair_key,
                }
                conflicts.append(conflict)
                anomalies.append(
                    CheckpointAnomaly(
                        code="attempt_digest_conflict",
                        message=f"conflicting digests for pair_key={_key_short(pair_key)} seq={seq}",
                        path="attempts.jsonl",
                        line_number=line_no,
                        pair_key=pair_key,
                        attempt_seq=seq,
                        digest=expected_sha,
                    )
                )
                continue

            art_path = _validate_safe_artifact_ref(experiment_dir, art_ref)
            if art_path is None or not art_path.is_file():
                anomalies.append(
                    CheckpointAnomaly(
                        code="missing_artifact",
                        message=f"committed artifact missing for line {line_no}: {art_ref}",
                        path=art_ref,
                        line_number=line_no,
                        pair_key=pair_key,
                        attempt_seq=seq,
                        digest=expected_sha,
                    )
                )
                continue

            try:
                art_bytes = art_path.read_bytes()
            except OSError:
                anomalies.append(
                    CheckpointAnomaly(
                        code="unreadable_artifact",
                        message=f"committed artifact unreadable for line {line_no}: {art_ref}",
                        path=art_ref,
                        line_number=line_no,
                        pair_key=pair_key,
                        attempt_seq=seq,
                    )
                )
                continue

            actual_sha = _sha256_bytes(art_bytes)
            if actual_sha != expected_sha:
                conflicted_keys.add(key)
                conflicts.append(
                    {
                        "attempt_seq": seq,
                        "case_id": str(rec["case_id"]),
                        "code": "artifact_sha256_mismatch",
                        "expected_sha256": expected_sha,
                        "actual_sha256": actual_sha,
                        "line_number": line_no,
                        "pair_key": pair_key,
                        "path": art_ref,
                    }
                )
                anomalies.append(
                    CheckpointAnomaly(
                        code="artifact_sha256_mismatch",
                        message=f"artifact sha256 mismatch for {art_ref}",
                        path=art_ref,
                        line_number=line_no,
                        pair_key=pair_key,
                        attempt_seq=seq,
                        digest=actual_sha,
                    )
                )
                continue

            try:
                art_obj = json.loads(art_bytes.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError):
                conflicted_keys.add(key)
                anomalies.append(
                    CheckpointAnomaly(
                        code="corrupt_artifact",
                        message=f"artifact JSON corrupt for {art_ref}",
                        path=art_ref,
                        line_number=line_no,
                        pair_key=pair_key,
                        attempt_seq=seq,
                    )
                )
                continue

            if (
                not isinstance(art_obj, Mapping)
                or art_obj.get("experiment_key") != expected_experiment_key
                or art_obj.get("pair_key") != pair_key
                or art_obj.get("resume_key") != str(rec["resume_key"])
                or int(art_obj.get("attempt_seq") or 0) != seq
                or art_obj.get("terminal_status") != term_status
                or art_obj.get("case_id") != str(rec["case_id"])
                or art_obj.get("requested_mode") != expected_mode
            ):
                anomalies.append(
                    CheckpointAnomaly(
                        code="artifact_metadata_mismatch",
                        message=f"artifact metadata mismatch for {art_ref}",
                        path=art_ref,
                        line_number=line_no,
                        pair_key=pair_key,
                        attempt_seq=seq,
                    )
                )
                continue

            entry = dict(rec)
            entry["artifact_ref"] = art_ref
            entry["artifact_sha256"] = actual_sha
            entry["attempt_seq"] = seq
            entry["_artifact"] = dict(art_obj)
            seen_entries[key] = entry
            referenced_relpaths.add(art_ref)

    if quarantined_lines:
        for anom in anomalies:
            if anom.code == "corrupt_log_line" and anom.line_number is not None and anom.digest:
                q_code = quarantined_lines.get((anom.line_number, anom.digest))
                if q_code:
                    anom.code = q_code
                    anom.message = f"{q_code} in attempts.jsonl at line {anom.line_number}"

    # Scan for orphan artifacts on disk without committed log entry
    if results_dir.is_dir():
        for fp in sorted(results_dir.rglob("*.json")):
            if not fp.is_file():
                continue
            rel = fp.relative_to(experiment_dir).as_posix()
            if rel not in referenced_relpaths:
                anomalies.append(
                    CheckpointAnomaly(
                        code="orphan_artifact",
                        message=f"uncommitted orphan artifact found: {rel}",
                        path=rel,
                    )
                )

    for (_pk, _seq), entry in sorted(seen_entries.items(), key=lambda kv: (kv[0][0], kv[0][1])):
        history_by_pair.setdefault(_pk, []).append(entry)
    conflicted_pairs = {pk for pk, _seq in conflicted_keys}
    for pk, entries in history_by_pair.items():
        entries.sort(key=lambda e: int(e["attempt_seq"]))
        if pk not in conflicted_pairs:
            latest_by_pair[pk] = entries[-1]

    corrupt_artifact_codes = sorted(
        {a.code for a in anomalies if a.code in ("artifact_sha256_mismatch", "corrupt_artifact")}
    )
    if corrupt_artifact_codes:
        return LoadedExperimentState(
            experiment_dir=experiment_dir,
            experiment_key=expected_experiment_key,
            mode=expected_mode,
            valid_meta=False,
            invalid_reason=(
                f"corrupt experiment artifact ({', '.join(corrupt_artifact_codes)}); "
                "isolating directory"
            ),
            latest_by_pair=latest_by_pair,
            history_by_pair=history_by_pair,
            conflicts=conflicts,
            anomalies=anomalies,
            duplicate_count=duplicate_count,
            summary_allowed=False,
            reserved_seqs_by_pair=reserved_seqs_by_pair,
        )

    return LoadedExperimentState(
        experiment_dir=experiment_dir,
        experiment_key=expected_experiment_key,
        mode=expected_mode,
        valid_meta=True,
        invalid_reason=None,
        latest_by_pair=latest_by_pair,
        history_by_pair=history_by_pair,
        conflicts=conflicts,
        anomalies=anomalies,
        duplicate_count=duplicate_count,
        summary_allowed=(len(conflicts) == 0),
        reserved_seqs_by_pair=reserved_seqs_by_pair,
    )


def check_reusable_attempt(
    attempt_entry: Mapping[str, Any] | None,
    *,
    case_record: Mapping[str, Any],
    mode: SingleBenchMode,
    experiment_key: str,
    retry_statuses: Sequence[str] = (),
) -> tuple[bool, str | None]:
    """Check whether a committed attempt satisfies D1/D2 reuse requirements."""
    if attempt_entry is None:
        return False, None
    if not bool(case_record.get("input_verified", False)):
        return False, "input_unverified"
    if not bool(case_record.get("reusable", False)):
        return False, "case_marked_non_reusable"
    resume_keys = case_record.get("resume_keys") or {}
    expected_rk = str(
        case_record.get("resume_key")
        or (resume_keys.get(mode) if isinstance(resume_keys, Mapping) else "")
        or ""
    )
    if not expected_rk:
        return False, "missing_resume_key"
    if str(attempt_entry.get("experiment_key") or "") != experiment_key:
        return False, "experiment_key_mismatch"
    if str(attempt_entry.get("mode") or "") != mode:
        return False, "mode_mismatch"
    if str(attempt_entry.get("resume_key") or "") != expected_rk:
        return False, "resume_key_mismatch"
    expected_cid = str(case_record.get("case_id") or "")
    if expected_cid and str(attempt_entry.get("case_id") or "") != expected_cid:
        return False, "case_id_mismatch"
    expected_pk = str(case_record.get("pair_key") or "")
    if expected_pk and str(attempt_entry.get("pair_key") or "") != expected_pk:
        return False, "pair_key_mismatch"
    art = attempt_entry.get("_artifact")
    if isinstance(art, Mapping):
        if str(art.get("experiment_key") or "") != experiment_key:
            return False, "experiment_key_mismatch"
        if str(art.get("requested_mode") or "") != mode:
            return False, "mode_mismatch"
        if str(art.get("resume_key") or "") != expected_rk:
            return False, "resume_key_mismatch"
        if expected_cid and str(art.get("case_id") or "") != expected_cid:
            return False, "case_id_mismatch"
        if expected_pk and str(art.get("pair_key") or "") != expected_pk:
            return False, "pair_key_mismatch"
        if not bool(art.get("input_verified", False)):
            return False, "artifact_input_unverified"
        if not bool(art.get("reusable", False)):
            return False, "artifact_not_reusable"
    term = str(attempt_entry.get("terminal_status") or "")
    if term not in VALID_TERMINAL_STATUSES:
        return False, "invalid_terminal_status"
    norm_retry = {str(s).strip().lower() for s in retry_statuses}
    if term in norm_retry:
        return False, f"explicit_retry:{term}"
    return True, None


class ExperimentAttemptStore:
    """Single-writer thread-safe store for isolated D2 experiment checkpoints."""

    def __init__(
        self,
        checkpoint_path: Path,
        *,
        mode: SingleBenchMode,
        experiment_key: str,
        dataset: str,
        dataset_kind: str,
        cases_digest: str | None = None,
        retention: RetentionMode | str = DEFAULT_RETENTION,
        flag_threshold: str = "warn",
        run_id: str | None = None,
    ) -> None:
        self.requested_checkpoint_path = checkpoint_path
        self.root_dir = resolve_checkpoint_root(checkpoint_path)
        self.mode: SingleBenchMode = mode
        self.experiment_key = experiment_key
        self.dataset = dataset
        self.dataset_kind = dataset_kind
        self.cases_digest = cases_digest
        self.retention: RetentionMode = resolve_retention(str(retention))
        self.flag_threshold = flag_threshold
        self.run_id = run_id or f"run_{uuid.uuid4().hex[:12]}"
        self._lock = threading.Lock()
        self.experiment_dir = resolve_experiment_dir(self.root_dir, mode, experiment_key)
        self.state: LoadedExperimentState | None = None
        self.init_anomalies: list[CheckpointAnomaly] = []
        self.recompute_reasons: list[str] = []

    def initialize(self) -> LoadedExperimentState:
        """Inspect legacy paths, validate or isolate experiment dir, and load committed state."""
        with self._lock:
            self.init_anomalies = []
            self.recompute_reasons = []

            # Never touch or overwrite an existing legacy `.jsonl` checkpoint file.
            if self.requested_checkpoint_path.exists() and self.requested_checkpoint_path.is_file():
                msg = (
                    f"legacy checkpoint file {self.requested_checkpoint_path.name} cannot be reused; "
                    f"isolating {self.mode} run in {self.experiment_dir.name}"
                )
                self.init_anomalies.append(
                    CheckpointAnomaly(
                        code="legacy_checkpoint_file_unusable",
                        message=msg,
                        path=self.requested_checkpoint_path.name,
                    )
                )
                self.recompute_reasons.append("legacy_checkpoint_file_unusable")

            state = load_experiment_state(
                self.experiment_dir,
                expected_experiment_key=self.experiment_key,
                expected_mode=self.mode,
            )
            if not state.valid_meta:
                # Never overwrite incompatible/corrupt directory; allocate a fresh sibling directory.
                old_reason = state.invalid_reason or "incompatible experiment directory"
                self.init_anomalies.extend(state.anomalies)
                self.recompute_reasons.append(old_reason)
                idx = 2
                base_dir = self.experiment_dir
                while True:
                    cand = base_dir.with_name(f"{base_dir.name}_r{idx}")
                    if not cand.exists():
                        self.experiment_dir = cand
                        break
                    cand_state = load_experiment_state(
                        cand,
                        expected_experiment_key=self.experiment_key,
                        expected_mode=self.mode,
                    )
                    if cand_state.valid_meta:
                        self.experiment_dir = cand
                        state = cand_state
                        break
                    idx += 1
                if not state.valid_meta:
                    state = LoadedExperimentState(
                        experiment_dir=self.experiment_dir,
                        experiment_key=self.experiment_key,
                        mode=self.mode,
                        valid_meta=True,
                        invalid_reason=None,
                        latest_by_pair={},
                        history_by_pair={},
                        conflicts=[],
                        anomalies=list(self.init_anomalies),
                        duplicate_count=0,
                        summary_allowed=True,
                    )

            meta_path = self.experiment_dir / "experiment.json"
            if not meta_path.is_file():
                meta_obj = {
                    "cases_digest": self.cases_digest,
                    "created_at": _utc_now_iso(),
                    "dataset": self.dataset,
                    "dataset_kind": self.dataset_kind,
                    "experiment_key": self.experiment_key,
                    "flag_threshold": self.flag_threshold,
                    "mode": self.mode,
                    "protocol_version": CHECKPOINT_PROTOCOL_VERSION,
                    "replay_allowed": self.retention == "replay_allowed",
                    "retention": self.retention,
                }
                _atomic_write_bytes(meta_path, (canonical_json(meta_obj) + "\n").encode("utf-8"))
            else:
                try:
                    existing_meta = json.loads(meta_path.read_text(encoding="utf-8"))
                    if existing_meta.get("retention") and existing_meta.get("retention") != self.retention:
                        self.init_anomalies.append(
                            CheckpointAnomaly(
                                code="retention_mismatch",
                                message=(
                                    f"experiment retention={existing_meta.get('retention')!r} "
                                    f"differs from requested {self.retention!r}"
                                ),
                                path="experiment.json",
                            )
                        )
                except (OSError, json.JSONDecodeError):
                    pass

            if self.init_anomalies:
                existing_msgs = {(a.code, a.message) for a in state.anomalies}
                for a in self.init_anomalies:
                    if (a.code, a.message) not in existing_msgs:
                        state.anomalies.append(a)
            self.state = state
            return state

    def next_attempt_seq(self, pair_key: str) -> int:
        with self._lock:
            if self.state is None:
                return 1
            hist_seqs = [int(e["attempt_seq"]) for e in self.state.history_by_pair.get(pair_key, [])]
            res_seqs = list(self.state.reserved_seqs_by_pair.get(pair_key, ()))
            all_seqs = [*hist_seqs, *res_seqs]
            if not all_seqs:
                return 1
            return max(all_seqs) + 1

    def commit_attempt(
        self,
        case_result: CanonicalCaseResult,
        *,
        attempt_seq: int | None = None,
        extra_artifact_fields: Mapping[str, Any] | None = None,
        sensitive_texts: Sequence[str] = (),
        before_log_append: Callable[[Path], None] | None = None,
        during_log_write: Callable[[Path, str], None] | None = None,
    ) -> dict[str, Any]:
        """Atomically write result artifact first, then append committed record to `attempts.jsonl`."""
        with self._lock:
            if self.state is None:
                raise CheckpointError("ExperimentAttemptStore.initialize() must be called before commit_attempt().")
            if attempt_seq is not None:
                seq = int(attempt_seq)
            else:
                reserved = self.state.reserved_seqs_by_pair.get(case_result.pair_key, set())
                hist_max = max(
                    (int(e["attempt_seq"]) for e in self.state.history_by_pair.get(case_result.pair_key, [])),
                    default=0,
                )
                seq = max(hist_max, max(reserved, default=0)) + 1
                # Never overwrite an uncommitted orphan artifact left by a crash
                # between artifact write and log append, or reuse a log-referenced seq.
                while seq in reserved or (
                    self.experiment_dir
                    / build_attempt_artifact_relpath(
                        self.experiment_key, case_result.case_id, case_result.pair_key, seq
                    )
                ).exists():
                    seq += 1
            if seq < 1:
                raise CheckpointError(f"attempt_seq must be >= 1 (got {seq}).")

            case_result.attempt_seq = seq
            case_result.retention = self.retention
            case_result.replay_allowed = self.retention == "replay_allowed"
            case_result.run_id = case_result.run_id or self.run_id
            case_result.committed_at = case_result.committed_at or _utc_now_iso()

            art_rel = build_attempt_artifact_relpath(
                self.experiment_key, case_result.case_id, case_result.pair_key, seq
            )
            art_path = self.experiment_dir / art_rel
            case_result.artifact_ref = art_rel

            raw_artifact = case_result.to_dict()
            if extra_artifact_fields:
                for k, v in extra_artifact_fields.items():
                    if k not in raw_artifact:
                        raw_artifact[k] = v
            redacted_artifact = redact_for_retention(
                raw_artifact,
                retention=self.retention,
                sensitive_texts=sensitive_texts,
            )
            # Clear temporary sha before computing final content digest
            redacted_artifact["artifact_sha256"] = None
            art_bytes = (canonical_json(redacted_artifact) + "\n").encode("utf-8")
            art_sha = _sha256_bytes(art_bytes)

            # Enforce immutability / conflict detection on existing file at same (pair_key, seq)
            if art_path.exists():
                existing_bytes = art_path.read_bytes()
                existing_sha = _sha256_bytes(existing_bytes)
                if existing_sha != art_sha:
                    self.state.conflicts.append(
                        {
                            "attempt_seq": seq,
                            "case_id": case_result.case_id,
                            "code": "attempt_digest_conflict",
                            "existing_artifact_sha256": existing_sha,
                            "incoming_artifact_sha256": art_sha,
                            "pair_key": case_result.pair_key,
                            "path": art_rel,
                        }
                    )
                    self.state.latest_by_pair.pop(case_result.pair_key, None)
                    self.state.summary_allowed = False
                    raise AttemptConflictError(
                        f"Refusing to overwrite conflicting artifact for case={case_result.case_id!r} "
                        f"seq={seq}: existing={existing_sha}, new={art_sha}"
                    )
            else:
                _atomic_write_bytes(art_path, art_bytes)

            # Check already-committed entry in memory
            for prev in self.state.history_by_pair.get(case_result.pair_key, []):
                if int(prev["attempt_seq"]) == seq:
                    if prev["artifact_sha256"] == art_sha and prev["terminal_status"] == case_result.terminal_status:
                        case_result.artifact_sha256 = art_sha
                        return prev
                    self.state.latest_by_pair.pop(case_result.pair_key, None)
                    self.state.summary_allowed = False
                    raise AttemptConflictError(
                        f"Conflicting log record for case={case_result.case_id!r} seq={seq}"
                    )

            case_result.artifact_sha256 = art_sha

            if before_log_append is not None:
                before_log_append(art_path)

            log_entry: dict[str, Any] = {
                "actual_execution_layer": case_result.actual_execution_layer,
                "artifact_ref": art_rel,
                "artifact_sha256": art_sha,
                "attempt_seq": seq,
                "case_id": case_result.case_id,
                "committed_at": case_result.committed_at,
                "elapsed_ms": case_result.elapsed_ms,
                "error_category": case_result.error_category,
                "execution_source": case_result.execution_source,
                "experiment_key": self.experiment_key,
                "mode": self.mode,
                "pair_key": case_result.pair_key,
                "protocol_version": CHECKPOINT_PROTOCOL_VERSION,
                "reason_codes": list(case_result.reason_codes),
                "record_type": "attempt",
                "replay_allowed": case_result.replay_allowed,
                "resume_key": case_result.resume_key,
                "retention": self.retention,
                "run_id": case_result.run_id,
                "terminal_status": case_result.terminal_status,
                "usage": dict(case_result.usage),
            }
            if self.retention == "digest_only":
                log_entry = redact_for_retention(
                    log_entry,
                    retention=self.retention,
                    sensitive_texts=sensitive_texts,
                )
            line_text = canonical_json(log_entry) + "\n"
            log_path = self.experiment_dir / "attempts.jsonl"
            log_path.parent.mkdir(parents=True, exist_ok=True)
            if during_log_write is not None:
                during_log_write(log_path, line_text)
            else:
                prefix = _prepare_log_append_prefix(
                    log_path,
                    expected_experiment_key=self.experiment_key,
                    expected_mode=self.mode,
                )
                with log_path.open("ab") as fh:
                    fh.write(prefix + line_text.encode("utf-8"))
                    fh.flush()
                    os.fsync(fh.fileno())

            stored = dict(log_entry)
            stored["_artifact"] = redacted_artifact
            self.state.reserved_seqs_by_pair.setdefault(case_result.pair_key, set()).add(seq)
            self.state.history_by_pair.setdefault(case_result.pair_key, []).append(stored)
            self.state.history_by_pair[case_result.pair_key].sort(key=lambda e: int(e["attempt_seq"]))
            self.state.latest_by_pair[case_result.pair_key] = self.state.history_by_pair[case_result.pair_key][-1]
            return stored

    def load_case_result_from_entry(self, entry: Mapping[str, Any]) -> CanonicalCaseResult:
        art = entry.get("_artifact")
        if not isinstance(art, Mapping):
            art_path = _validate_safe_artifact_ref(self.experiment_dir, str(entry["artifact_ref"]))
            if art_path is None or not art_path.is_file():
                raise CheckpointError(f"Artifact missing for {entry['artifact_ref']}")
            art = json.loads(art_path.read_text(encoding="utf-8"))
        res = CanonicalCaseResult.from_dict(art)
        res.artifact_ref = str(entry["artifact_ref"])
        res.artifact_sha256 = str(entry["artifact_sha256"])
        return res


def build_canonical_bench_run(
    *,
    dataset: str,
    dataset_kind: str,
    mode: SingleBenchMode,
    experiment_key: str,
    cases_digest: str | None,
    flag_threshold: str,
    retention: RetentionMode,
    ordered_case_records: Sequence[Mapping[str, Any]],
    results_by_pair: Mapping[str, CanonicalCaseResult],
    include_pending: bool = False,
    conflicts: Sequence[Mapping[str, Any]] = (),
    anomalies: Sequence[Mapping[str, Any]] = (),
    rejected_reuse: Sequence[Mapping[str, Any]] = (),
    attempt_history: Mapping[str, Sequence[Mapping[str, Any]]] | None = None,
    experiment_dir: str | None = None,
) -> CanonicalBenchRun:
    """Assemble the canonical D2 run view ordered identically to frozen `cases.jsonl`."""
    ordered_results: list[CanonicalCaseResult] = []
    pending_cases: list[dict[str, Any]] = []
    missing_cases: list[dict[str, Any]] = []
    seen_pairs: set[str] = set()

    for rec in ordered_case_records:
        pk = str(rec.get("pair_key") or "")
        if not pk or pk in seen_pairs:
            continue
        seen_pairs.add(pk)
        res = results_by_pair.get(pk)
        if res is not None:
            ordered_results.append(res)
        else:
            missing_entry = {
                "case_id": str(rec.get("case_id") or ""),
                "pair_key": pk,
                "project_group": str(rec.get("project_group") or ""),
                "split": str(rec.get("split") or "all"),
                "target": str(rec.get("target") or ""),
                "terminal_status": "pending",
            }
            missing_cases.append(missing_entry)
            if include_pending:
                pending_cases.append(dict(missing_entry))

    clean_history: dict[str, list[dict[str, Any]]] = {}
    if attempt_history:
        for pk, entries in attempt_history.items():
            clean_history[pk] = [
                {k: v for k, v in dict(e).items() if k != "_artifact"} for e in entries
            ]

    conflict_list = [dict(c) for c in conflicts]
    rejected_list = [dict(r) for r in rejected_reuse]
    return CanonicalBenchRun(
        protocol_version=CHECKPOINT_PROTOCOL_VERSION,
        dataset=dataset,
        dataset_kind=dataset_kind,
        mode=mode,
        experiment_key=experiment_key,
        cases_digest=cases_digest,
        flag_threshold=flag_threshold,
        retention=retention,
        replay_allowed=(retention == "replay_allowed"),
        results=ordered_results,
        pending_cases=pending_cases,
        missing_cases=missing_cases,
        summary_allowed=(len(conflict_list) == 0 and len(rejected_list) == 0 and len(missing_cases) == 0),
        conflicts=conflict_list,
        anomalies=[dict(a) for a in anomalies],
        rejected_reuse=rejected_list,
        attempt_history=clean_history,
        experiment_dir=experiment_dir,
    )


def load_canonical_run_for_d3(
    experiment_dir: Path,
    *,
    ordered_case_records: Sequence[Mapping[str, Any]],
    expected_experiment_key: str,
    expected_mode: SingleBenchMode,
    dataset: str = "",
    dataset_kind: str = "",
    flag_threshold: str = "warn",
    include_pending: bool = False,
) -> CanonicalBenchRun:
    """D3 consumption entrypoint: load D2's unique committed results without re-selecting logs.

    Raises nothing on conflicts; instead sets `summary_allowed = False` and populates
    `conflicts` so D3 refuses formal summary.
    """
    state = load_experiment_state(
        experiment_dir,
        expected_experiment_key=expected_experiment_key,
        expected_mode=expected_mode,
    )
    meta_path = experiment_dir / "experiment.json"
    cases_digest: str | None = None
    retention: RetentionMode = DEFAULT_RETENTION
    eff_dataset = dataset
    eff_kind = dataset_kind
    eff_threshold = flag_threshold
    if meta_path.is_file():
        try:
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
            if isinstance(meta, Mapping):
                cases_digest = meta.get("cases_digest")
                retention = resolve_retention(str(meta.get("retention") or DEFAULT_RETENTION))
                eff_dataset = eff_dataset or str(meta.get("dataset") or "")
                eff_kind = eff_kind or str(meta.get("dataset_kind") or "")
                eff_threshold = str(meta.get("flag_threshold") or eff_threshold)
        except (OSError, json.JSONDecodeError):
            pass

    expected_by_pair: dict[str, Mapping[str, Any]] = {}
    for rec in ordered_case_records:
        pk = str(rec.get("pair_key") or "")
        if pk and pk not in expected_by_pair:
            expected_by_pair[pk] = rec

    results_by_pair: dict[str, CanonicalCaseResult] = {}
    rejected_reuse: list[dict[str, Any]] = []
    for pk, entry in state.latest_by_pair.items():
        art = entry.get("_artifact")
        if not isinstance(art, Mapping):
            rejected_reuse.append({"case_id": str(entry.get("case_id") or ""), "pair_key": pk, "reasons": ["missing_artifact_payload"]})
            continue
        res = CanonicalCaseResult.from_dict(art)
        res.artifact_ref = str(entry["artifact_ref"])
        res.artifact_sha256 = str(entry["artifact_sha256"])
        exp_rec = expected_by_pair.get(pk)
        if exp_rec is None:
            rejected_reuse.append({"case_id": res.case_id, "pair_key": pk, "reasons": ["pair_not_in_ordered_cases"]})
            continue
        reasons: list[str] = []
        if entry.get("experiment_key") != expected_experiment_key or res.experiment_key != expected_experiment_key:
            reasons.append("experiment_key_mismatch")
        if entry.get("mode") != expected_mode or res.requested_mode != expected_mode:
            reasons.append("mode_mismatch")
        exp_cid = str(exp_rec.get("case_id") or "")
        if exp_cid and (res.case_id != exp_cid or str(entry.get("case_id") or "") != exp_cid):
            reasons.append("case_id_mismatch")
        rks = exp_rec.get("resume_keys")
        exp_rk = str(exp_rec.get("resume_key") or (rks.get(expected_mode) if isinstance(rks, Mapping) else "") or "")
        if exp_rk and (res.resume_key != exp_rk or str(entry.get("resume_key") or "") != exp_rk):
            reasons.append("resume_key_mismatch")
        if "input_verified" in exp_rec and not bool(exp_rec["input_verified"]):
            reasons.append("input_unverified")
        if not res.input_verified:
            reasons.append("artifact_input_unverified")
        if "reusable" in exp_rec and not bool(exp_rec["reusable"]):
            reasons.append("case_not_reusable")
        if not res.reusable:
            reasons.append("artifact_not_reusable")
        if reasons:
            rejected_reuse.append({"case_id": exp_cid or res.case_id, "pair_key": pk, "reasons": reasons})
            continue
        results_by_pair[pk] = res

    if not eff_dataset:
        eff_dataset = f"{eff_kind or 'bench'}"

    run = build_canonical_bench_run(
        dataset=eff_dataset,
        dataset_kind=eff_kind,
        mode=expected_mode,
        experiment_key=expected_experiment_key,
        cases_digest=cases_digest,
        flag_threshold=eff_threshold,
        retention=retention,
        ordered_case_records=ordered_case_records,
        results_by_pair=results_by_pair,
        include_pending=include_pending,
        conflicts=state.conflicts,
        anomalies=[a.to_dict() for a in state.anomalies],
        rejected_reuse=rejected_reuse,
        attempt_history=state.history_by_pair,
        experiment_dir=experiment_dir.name,
    )
    if not state.valid_meta or rejected_reuse or run.missing_cases:
        run.summary_allowed = False
    return run


def compute_canonical_run_digest(run: CanonicalBenchRun) -> str:
    """Compute a deterministic digest over a run's canonical comparable projection."""
    return canonical_digest(run.canonical_comparable_dict(), namespace="bench_canonical_run")
