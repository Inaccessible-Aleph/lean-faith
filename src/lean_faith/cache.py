"""Proof-body-immune legacy cache (`VerdictCache`) and versioned v2 model cache (`ModelCache`)."""

from __future__ import annotations

import contextlib
import json
import os
import re
import tempfile
import threading
import time
import uuid
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

from pydantic import BaseModel, ConfigDict, Field, StrictBool, ValidationError

from lean_faith.audit_result import (
    AUDIT_SCHEMA_VERSION,
    SUPPORTED_SCHEMA_MAJOR,
    Binding,
    Candidate,
    ContractValidationError,
    Digest,
    FindingDraft,
    Judgement,
    ModelRequest,
    ModelResult,
    ModelSource,
    ModelStage,
    NonEmptyStr,
    NonNegInt,
    PosInt,
    RetentionPolicy,
    SchemaVersion,
    TargetRef,
    Translation,
    Usage,
    canonical_digest,
    canonical_json,
    parse_json_no_duplicates,
)
from lean_faith.ir import LLMVerdict


class VerdictCache:
    """Thread-safe legacy JSON file cache keyed by declaration semantic fingerprint.

    Retained strictly for v1 API compatibility tests and legacy callers. The v2
    audit engine refuses to consume verdict-only entries stored by this class.
    """

    def __init__(self, cache_dir: Path | None = None) -> None:
        self.cache_dir = cache_dir or Path(".lean-faith-cache")
        self.cache_file = self.cache_dir / "verdicts.json"
        self._lock = threading.Lock()
        self._data: dict[str, dict] = {}
        self._load()

    def _load(self) -> None:
        if not self.cache_file.exists():
            self._data = {}
            return
        try:
            raw = json.loads(self.cache_file.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                self._data = raw
        except (OSError, json.JSONDecodeError):
            self._data = {}

    def get(self, fingerprint: str) -> LLMVerdict | None:
        with self._lock:
            entry = self._data.get(fingerprint)
        if not entry:
            return None
        try:
            verdict = LLMVerdict.model_validate(entry)
            verdict.cached = True
            verdict.prompt_tokens = 0
            verdict.completion_tokens = 0
            return verdict
        except Exception:
            return None

    def put(self, fingerprint: str, verdict: LLMVerdict, *, complete: bool = True) -> None:
        """Persist a completed LLM verdict; never cache incomplete, skipped, or unspecified runs."""
        if not complete or not verdict.ran or verdict.verdict in ("SKIPPED", "UNSPECIFIED"):
            return
        with self._lock:
            self.cache_dir.mkdir(parents=True, exist_ok=True)
            self._data[fingerprint] = verdict.model_dump()
            self.cache_file.write_text(
                json.dumps(self._data, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )


# ---------------------------------------------------------------------------
# Protocol 2.0 versioned stage model cache (B2)
# ---------------------------------------------------------------------------

MODEL_CACHE_SCHEMA_VERSION = AUDIT_SCHEMA_VERSION
MODEL_CACHE_SUPPORTED_MAJOR = SUPPORTED_SCHEMA_MAJOR
MODEL_CACHE_SUBDIR = "model_v2"

_FORBIDDEN_EXTRA_KEYS = frozenset(
    {
        "decision",
        "dispositions",
        "effective_findings",
        "exit_code",
        "threshold_hit",
        "suppressed_rules",
        "proof",
        "proof_receipt",
        "kernel_verified",
        "machine_verified",
        "fix_equivalence",
        "fix_recheck",
        "raw_prompt",
        "api_key",
        "apikey",
        "access_token",
        "auth_token",
        "password",
        "secret",
        "authorization",
        "bearer",
    }
)
_CREDENTIAL_KEY_RE = re.compile(
    r"^(?:api[_-]?key|access[_-]?token|auth[_-]?token|secret|password|authorization|bearer|raw[_-]?prompt)$",
    re.IGNORECASE,
)
_CREDENTIAL_VALUE_RE = re.compile(
    r"(?:sk-[A-Za-z0-9_-]{12,}|bearer\s+[A-Za-z0-9._-]{8,}|"
    r"(?:api[_-]?key|access[_-]?token|auth[_-]?token|password|secret)\s*[=:]\s*\S+)",
    re.IGNORECASE,
)

_KEY_LOCKS_GUARD = threading.Lock()
_KEY_LOCKS: dict[tuple[str, str], threading.RLock] = {}


def _get_key_lock(cache_dir: Path, request_digest: str) -> threading.RLock:
    lock_key = (str(cache_dir.resolve()), request_digest)
    with _KEY_LOCKS_GUARD:
        lock = _KEY_LOCKS.get(lock_key)
        if lock is None:
            lock = threading.RLock()
            _KEY_LOCKS[lock_key] = lock
        return lock


def _contains_forbidden_or_credential(value: Any, *, check_extra_keys: bool = False) -> str | None:
    """Return a violation code if value contains credentials or forbidden proof/decision fields."""
    if isinstance(value, Mapping):
        for k, v in value.items():
            key_str = str(k)
            if _CREDENTIAL_KEY_RE.match(key_str):
                return "credential_key"
            if check_extra_keys and key_str.lower() in _FORBIDDEN_EXTRA_KEYS:
                return "forbidden_field"
            nested = _contains_forbidden_or_credential(v, check_extra_keys=check_extra_keys)
            if nested is not None:
                return nested
    elif isinstance(value, (list, tuple)):
        for item in value:
            nested = _contains_forbidden_or_credential(item, check_extra_keys=check_extra_keys)
            if nested is not None:
                return nested
    elif isinstance(value, str) and _CREDENTIAL_VALUE_RE.search(value):
        return "credential_value"
    return None


def _digest_filename(request_digest: str) -> str:
    hex_part = request_digest.split(":", 1)[1] if ":" in request_digest else request_digest
    return f"{hex_part}.json"


def _atomic_write_json(target_path: Path, payload_text: str) -> None:
    """Write JSON to a temp file in the same directory and atomically replace target_path."""
    target_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            dir=target_path.parent,
            prefix=f".{target_path.stem}.",
            suffix=".tmp",
            delete=False,
        ) as handle:
            tmp_path = Path(handle.name)
            handle.write(payload_text)
            handle.flush()
            os.fsync(handle.fileno())
        last_exc: PermissionError | None = None
        for attempt in range(5):
            try:
                os.replace(tmp_path, target_path)
                tmp_path = None
                return
            except PermissionError as exc:
                last_exc = exc
                time.sleep(0.01 * (attempt + 1))
        if last_exc is not None:
            raise last_exc
    finally:
        if tmp_path is not None:
            with contextlib.suppress(OSError):
                tmp_path.unlink(missing_ok=True)


class CachedCandidate(BaseModel):
    """Run-independent model candidate stripped of run-local IDs and verification flags."""

    model_config = ConfigDict(extra="forbid")

    candidate_index: NonNegInt
    member_stable_key: Digest | None = None
    snapshot: Digest
    expected_type_digest: Digest | None = None
    assignments: list[Binding] = Field(default_factory=list)
    proof_text: str | None = None
    object_description: str = ""
    lean_truth_value: str = ""
    informal_truth_value: str = ""


class ModelCacheEntry(BaseModel):
    """Versioned persistent cache envelope for a single validated model stage."""

    model_config = ConfigDict(extra="forbid")

    schema_version: SchemaVersion = MODEL_CACHE_SCHEMA_VERSION
    complete: StrictBool = True
    retention: Literal["replay_allowed"] = "replay_allowed"
    request_digest: Digest
    prompt_digest: Digest
    input_digest: Digest
    protocol_digest: Digest
    parent_digests: list[Digest] = Field(default_factory=list)
    stage: ModelStage
    provider: NonEmptyStr
    model: NonEmptyStr
    template_version: NonEmptyStr
    sample_index: NonNegInt
    requested_samples: PosInt
    response_digest: Digest
    validated_payload: Translation | Judgement
    candidates: list[CachedCandidate] = Field(default_factory=list)
    raw_findings: list[FindingDraft] = Field(default_factory=list)
    historical_usage: Usage
    extra_fields: dict[str, Any] = Field(default_factory=dict)


@dataclass
class TargetBindingContext:
    """Run-local target and member identity map used when serializing/replaying candidates."""

    snapshot: str
    members_by_stable_key: dict[str, tuple[str, str]] = field(default_factory=dict)
    ambiguous_stable_keys: set[str] = field(default_factory=set)
    member_type_digests: dict[str, str] = field(default_factory=dict)

    @classmethod
    def from_targets(
        cls,
        snapshot: str,
        members: Sequence[TargetRef] = (),
    ) -> TargetBindingContext:
        """Build a binding context from resolved TargetRef entries, tracking key ambiguity."""
        by_key: dict[str, tuple[str, str]] = {}
        ambiguous: set[str] = set()
        type_digests: dict[str, str] = {}
        for m in members:
            existing = by_key.get(m.stable_key)
            if existing is not None and (existing[0] != m.target_id or existing[1] != m.snapshot):
                ambiguous.add(m.stable_key)
            else:
                by_key[m.stable_key] = (m.target_id, m.snapshot)
                if m.type_digest is not None:
                    type_digests[m.stable_key] = m.type_digest
        for key in ambiguous:
            by_key.pop(key, None)
            type_digests.pop(key, None)
        return cls(
            snapshot=snapshot,
            members_by_stable_key=by_key,
            ambiguous_stable_keys=ambiguous,
            member_type_digests=type_digests,
        )

    def member_id_to_stable_key(self, member_id: str) -> tuple[str, str] | None:
        """Resolve a run-local member_id uniquely to (stable_key, snapshot), or None."""
        matches = [
            (skey, snap)
            for skey, (mid, snap) in self.members_by_stable_key.items()
            if mid == member_id
        ]
        if len(matches) != 1:
            return None
        return matches[0]


@dataclass(frozen=True)
class CacheEvent:
    """Safe, content-free cache telemetry record (never carries prompts or outputs)."""

    request_digest: str
    stage: str
    outcome: Literal["hit", "miss", "bypass", "write", "rejected"]
    reason: str | None = None


def compute_response_digest(
    *,
    stage: ModelStage,
    validated_payload: Translation | Judgement,
    candidates: Sequence[CachedCandidate],
    raw_findings: Sequence[FindingDraft],
    extra_fields: Mapping[str, Any] = (),  # type: ignore[assignment]
) -> str:
    """Compute a deterministic integrity digest for a validated model stage response."""
    extras_dict = dict(extra_fields) if isinstance(extra_fields, Mapping) else {}
    body = {
        "stage": stage.value,
        "validated_payload": validated_payload.model_dump(mode="json"),
        "candidates": [c.model_dump(mode="json") for c in candidates],
        "raw_findings": [f.model_dump(mode="json") for f in raw_findings],
        "extra_fields": extras_dict,
    }
    return canonical_digest(body, namespace="model_response")


def build_cached_candidates(
    candidates: Sequence[Candidate],
    binding: TargetBindingContext | None,
) -> tuple[list[CachedCandidate] | None, str | None]:
    """Strip run-local IDs from Candidates, mapping member_id via TargetBindingContext."""
    out: list[CachedCandidate] = []
    for idx, cand in enumerate(candidates):
        stable_key: str | None = None
        if cand.member_id is not None:
            if binding is None:
                return None, "missing_binding_context"
            mapped = binding.member_id_to_stable_key(cand.member_id)
            if mapped is None:
                return None, "unmappable_member"
            stable_key, member_snap = mapped
            if member_snap != cand.snapshot:
                return None, "candidate_snapshot_mismatch"
        elif binding is not None and cand.snapshot != binding.snapshot:
            return None, "candidate_snapshot_mismatch"
        out.append(
            CachedCandidate(
                candidate_index=idx,
                member_stable_key=stable_key,
                snapshot=cand.snapshot,
                expected_type_digest=cand.expected_type_digest,
                assignments=list(cand.assignments),
                proof_text=cand.proof_text,
            )
        )
    return out, None


def rebind_cached_candidates(
    cached_candidates: Sequence[CachedCandidate],
    binding: TargetBindingContext | None,
    *,
    source_evidence_id: str | None = None,
) -> tuple[list[Candidate] | None, str | None]:
    """Reconstruct run-local Candidates from cached entries, enforcing snapshot and member checks."""
    src_eid = source_evidence_id or f"ev_src_{uuid.uuid4().hex[:12]}"
    rebound: list[Candidate] = []
    ordered = sorted(cached_candidates, key=lambda c: c.candidate_index)
    for cand in ordered:
        member_id: str | None = None
        if cand.member_stable_key is not None:
            if binding is None:
                return None, "missing_binding_context"
            if cand.member_stable_key in binding.ambiguous_stable_keys:
                return None, "ambiguous_member"
            mapped = binding.members_by_stable_key.get(cand.member_stable_key)
            if mapped is None:
                return None, "member_unmapped"
            member_id, member_snap = mapped
            if member_snap != cand.snapshot:
                return None, "snapshot_mismatch"
            expected_td = binding.member_type_digests.get(cand.member_stable_key)
            if (
                cand.expected_type_digest is not None
                and expected_td is not None
                and cand.expected_type_digest != expected_td
            ):
                return None, "type_digest_mismatch"
        elif binding is not None and cand.snapshot != binding.snapshot:
            return None, "snapshot_mismatch"
        rebound.append(
            Candidate(
                candidate_id=f"cand_{uuid.uuid4().hex[:12]}",
                source_evidence_id=src_eid,
                member_id=member_id,
                snapshot=cand.snapshot,
                expected_type_digest=cand.expected_type_digest,
                assignments=list(cand.assignments),
                proof_text=cand.proof_text,
            )
        )
    return rebound, None


def _entry_matches_request(entry: ModelCacheEntry, request: ModelRequest) -> bool:
    return (
        entry.request_digest == request.request_digest
        and entry.prompt_digest == request.prompt_digest
        and entry.input_digest == request.input_digest
        and entry.protocol_digest == request.protocol_digest
        and list(entry.parent_digests) == list(request.parent_digests)
        and entry.stage == request.stage
        and entry.provider == request.provider
        and entry.model == request.model
        and entry.template_version == request.template_version
        and entry.sample_index == request.sample_index
        and entry.requested_samples == request.requested_samples
    )


def _historical_usage_from_live(usage: Usage) -> Usage:
    hist_in = usage.historical_input if usage.historical_input is not None else usage.new_input
    hist_out = usage.historical_output if usage.historical_output is not None else usage.new_output
    return Usage(
        new_input=0,
        new_output=0,
        historical_input=hist_in,
        historical_output=hist_out,
    )


class ModelCache:
    """Versioned, per-key atomic JSON cache for validated Layer 3 model stage artifacts."""

    def __init__(
        self,
        cache_dir: Path | None = None,
        *,
        retention: RetentionPolicy = RetentionPolicy.DIGEST_ONLY,
    ) -> None:
        self.cache_dir = Path(cache_dir) if cache_dir is not None else Path(".lean-faith-cache")
        self.entries_dir = self.cache_dir / MODEL_CACHE_SUBDIR
        self.retention = retention
        self._events_lock = threading.Lock()
        self.events: list[CacheEvent] = []
        self.hits = 0
        self.misses = 0
        self.bypasses = 0
        self.writes = 0
        self.rejected = 0

    def entry_path(self, request_digest: str) -> Path:
        return self.entries_dir / _digest_filename(request_digest)

    def _record(
        self,
        request_digest: str,
        stage: ModelStage,
        outcome: Literal["hit", "miss", "bypass", "write", "rejected"],
        reason: str | None = None,
    ) -> None:
        with self._events_lock:
            self.events.append(
                CacheEvent(
                    request_digest=request_digest,
                    stage=stage.value,
                    outcome=outcome,
                    reason=reason,
                )
            )
            if outcome == "hit":
                self.hits += 1
            elif outcome == "miss":
                self.misses += 1
            elif outcome == "bypass":
                self.bypasses += 1
            elif outcome == "write":
                self.writes += 1
            elif outcome == "rejected":
                self.rejected += 1

    def _effective_retention(self, retention: RetentionPolicy | None) -> RetentionPolicy:
        if self.retention != RetentionPolicy.REPLAY_ALLOWED:
            return RetentionPolicy.DIGEST_ONLY
        if retention is not None and retention != RetentionPolicy.REPLAY_ALLOWED:
            return RetentionPolicy.DIGEST_ONLY
        return RetentionPolicy.REPLAY_ALLOWED

    def get_entry(
        self,
        request: ModelRequest,
        *,
        binding: TargetBindingContext | None = None,
        retention: RetentionPolicy | None = None,
        source_evidence_id: str | None = None,
    ) -> tuple[ModelCacheEntry, ModelResult] | None:
        """Load, verify, and rebind a cached stage entry; returns None on any miss or error."""
        if self._effective_retention(retention) == RetentionPolicy.DIGEST_ONLY:
            self._record(request.request_digest, request.stage, "bypass", "retention_digest_only")
            return None

        path = self.entry_path(request.request_digest)
        if not path.is_file():
            self._record(request.request_digest, request.stage, "miss", "not_found")
            return None

        try:
            raw_bytes = path.read_bytes()
            raw_obj = parse_json_no_duplicates(raw_bytes)
        except (OSError, ContractValidationError):
            self._record(request.request_digest, request.stage, "rejected", "corrupted_json")
            return None

        if not isinstance(raw_obj, dict):
            self._record(request.request_digest, request.stage, "rejected", "invalid_envelope")
            return None

        try:
            entry = ModelCacheEntry.model_validate(raw_obj)
        except ValidationError:
            self._record(request.request_digest, request.stage, "rejected", "schema_invalid")
            return None

        if not entry.complete:
            self._record(request.request_digest, request.stage, "rejected", "incomplete_entry")
            return None

        if not _entry_matches_request(entry, request):
            self._record(request.request_digest, request.stage, "rejected", "request_key_mismatch")
            return None

        if entry.stage == ModelStage.TRANSLATE and not isinstance(entry.validated_payload, Translation):
            self._record(request.request_digest, request.stage, "rejected", "stage_payload_mismatch")
            return None
        if entry.stage in (ModelStage.JUDGE, ModelStage.ARBITRATE) and not isinstance(
            entry.validated_payload, Judgement
        ):
            self._record(request.request_digest, request.stage, "rejected", "stage_payload_mismatch")
            return None

        secret_issue = (
            _contains_forbidden_or_credential(entry.validated_payload.model_dump(mode="json"))
            or _contains_forbidden_or_credential([c.model_dump(mode="json") for c in entry.candidates])
            or _contains_forbidden_or_credential([f.model_dump(mode="json") for f in entry.raw_findings])
            or _contains_forbidden_or_credential(entry.extra_fields, check_extra_keys=True)
        )
        if secret_issue is not None:
            self._record(request.request_digest, request.stage, "rejected", secret_issue)
            return None

        expected_resp = compute_response_digest(
            stage=entry.stage,
            validated_payload=entry.validated_payload,
            candidates=entry.candidates,
            raw_findings=entry.raw_findings,
            extra_fields=entry.extra_fields,
        )
        if entry.response_digest != expected_resp:
            self._record(request.request_digest, request.stage, "rejected", "response_digest_mismatch")
            return None

        rebound_candidates, rebind_err = rebind_cached_candidates(
            entry.candidates,
            binding,
            source_evidence_id=source_evidence_id,
        )
        if rebind_err is not None or rebound_candidates is None:
            self._record(request.request_digest, request.stage, "rejected", rebind_err or "rebind_failed")
            return None

        usage = Usage(
            new_input=0,
            new_output=0,
            historical_input=entry.historical_usage.historical_input,
            historical_output=entry.historical_usage.historical_output,
        )
        result = ModelResult(
            request_digest=request.request_digest,
            stage=entry.stage,
            source=ModelSource.CACHE,
            usage=usage,
            validated_payload=entry.validated_payload,
            candidates=rebound_candidates,
            raw_findings=list(entry.raw_findings),
        )
        self._record(request.request_digest, request.stage, "hit", None)
        return entry, result

    def get(
        self,
        request: ModelRequest,
        *,
        binding: TargetBindingContext | None = None,
        retention: RetentionPolicy | None = None,
        source_evidence_id: str | None = None,
    ) -> ModelResult | None:
        hit = self.get_entry(
            request,
            binding=binding,
            retention=retention,
            source_evidence_id=source_evidence_id,
        )
        return hit[1] if hit is not None else None

    def put_entry(
        self,
        request: ModelRequest,
        result: ModelResult,
        *,
        cached_candidates: Sequence[CachedCandidate] | None = None,
        extra_fields: Mapping[str, Any] | None = None,
        complete: bool = True,
        retention: RetentionPolicy | None = None,
        binding: TargetBindingContext | None = None,
    ) -> ModelCacheEntry | None:
        """Persist a validated, replay-allowed stage result atomically."""
        if self._effective_retention(retention) == RetentionPolicy.DIGEST_ONLY:
            self._record(request.request_digest, request.stage, "bypass", "retention_digest_only")
            return None
        if not complete:
            self._record(request.request_digest, request.stage, "bypass", "incomplete_result")
            return None
        if result.request_digest != request.request_digest or result.stage != request.stage:
            self._record(request.request_digest, request.stage, "rejected", "result_request_mismatch")
            return None

        extras = dict(extra_fields) if extra_fields is not None else {}
        if cached_candidates is None:
            stripped_cands, strip_err = build_cached_candidates(result.candidates, binding)
            if strip_err is not None or stripped_cands is None:
                self._record(request.request_digest, request.stage, "bypass", strip_err or "candidate_strip_failed")
                return None
        else:
            stripped_cands = list(cached_candidates)

        secret_issue = (
            _contains_forbidden_or_credential(result.validated_payload.model_dump(mode="json"))
            or _contains_forbidden_or_credential([c.model_dump(mode="json") for c in stripped_cands])
            or _contains_forbidden_or_credential([f.model_dump(mode="json") for f in result.raw_findings])
            or _contains_forbidden_or_credential(extras, check_extra_keys=True)
        )
        if secret_issue is not None:
            self._record(request.request_digest, request.stage, "bypass", secret_issue)
            return None

        hist_usage = _historical_usage_from_live(result.usage)
        resp_digest = compute_response_digest(
            stage=request.stage,
            validated_payload=result.validated_payload,
            candidates=stripped_cands,
            raw_findings=result.raw_findings,
            extra_fields=extras,
        )
        try:
            entry = ModelCacheEntry(
                schema_version=MODEL_CACHE_SCHEMA_VERSION,
                complete=True,
                retention="replay_allowed",
                request_digest=request.request_digest,
                prompt_digest=request.prompt_digest,
                input_digest=request.input_digest,
                protocol_digest=request.protocol_digest,
                parent_digests=list(request.parent_digests),
                stage=request.stage,
                provider=request.provider,
                model=request.model,
                template_version=request.template_version,
                sample_index=request.sample_index,
                requested_samples=request.requested_samples,
                response_digest=resp_digest,
                validated_payload=result.validated_payload,
                candidates=stripped_cands,
                raw_findings=list(result.raw_findings),
                historical_usage=hist_usage,
                extra_fields=extras,
            )
            payload_text = canonical_json(entry.model_dump(mode="json"))
        except (ValidationError, ValueError, TypeError):
            self._record(request.request_digest, request.stage, "bypass", "serialization_invalid")
            return None

        lock = _get_key_lock(self.cache_dir, request.request_digest)
        with lock:
            _atomic_write_json(self.entry_path(request.request_digest), payload_text)
        self._record(request.request_digest, request.stage, "write", None)
        return entry

    def put(
        self,
        request: ModelRequest,
        result: ModelResult,
        *,
        extra_fields: Mapping[str, Any] | None = None,
        complete: bool = True,
        retention: RetentionPolicy | None = None,
        binding: TargetBindingContext | None = None,
    ) -> ModelCacheEntry | None:
        return self.put_entry(
            request,
            result,
            extra_fields=extra_fields,
            complete=complete,
            retention=retention,
            binding=binding,
        )


def get_or_generate(
    request: ModelRequest,
    generator: Callable[[ModelRequest], ModelResult],
    *,
    cache: ModelCache | None = None,
    retention: RetentionPolicy = RetentionPolicy.DIGEST_ONLY,
    binding: TargetBindingContext | None = None,
    source_evidence_id: str | None = None,
    complete: bool = True,
) -> ModelResult:
    """Retrieve a validated cached ModelResult or invoke generator and persist if allowed."""
    effective_retention = (
        RetentionPolicy.REPLAY_ALLOWED
        if retention == RetentionPolicy.REPLAY_ALLOWED
        and cache is not None
        and cache.retention == RetentionPolicy.REPLAY_ALLOWED
        else RetentionPolicy.DIGEST_ONLY
    )
    if cache is None or effective_retention == RetentionPolicy.DIGEST_ONLY:
        if cache is not None:
            cache._record(request.request_digest, request.stage, "bypass", "retention_digest_only")
        live = generator(request)
        if live.source != ModelSource.LIVE:
            live = live.model_copy(update={"source": ModelSource.LIVE})
        return live

    lock = _get_key_lock(cache.cache_dir, request.request_digest)
    with lock:
        cached = cache.get(
            request,
            binding=binding,
            retention=effective_retention,
            source_evidence_id=source_evidence_id,
        )
        if cached is not None:
            return cached
        live = generator(request)
        if live.source != ModelSource.LIVE:
            live = live.model_copy(update={"source": ModelSource.LIVE})
        if complete:
            cache.put(
                request,
                live,
                complete=True,
                retention=effective_retention,
                binding=binding,
            )
        return live
