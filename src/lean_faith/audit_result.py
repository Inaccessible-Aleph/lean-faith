"""Protocol 2.0 audit result contracts, canonical digests, constructors, and validators.

This module defines the typed handoff records specified by the v2 audit contract without
changing any existing v1 public types in :mod:`lean_faith.ir`. All I/O, model execution,
Lean verification, Git inspection, and policy evaluation live in separate modules.
"""

from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping, Sequence
from enum import StrEnum
from typing import Annotated, Any, Literal

from pydantic import (
    AfterValidator,
    BaseModel,
    ConfigDict,
    Field,
    StrictBool,
    StrictInt,
    ValidationError,
    model_validator,
)

from lean_faith.ir import (
    FOUNDATIONAL_AXIOMS,
    NON_SUPPRESSIBLE_RULES,
    ExcludedConstIR,
    SCIDimension,
    Severity,
)

AUDIT_SCHEMA_VERSION = "2.0"
SUPPORTED_SCHEMA_MAJOR = "2"

_DIGEST_RE = re.compile(r"^sha256:[0-9a-f]{64}$")
_SCHEMA_VERSION_RE = re.compile(r"^(?P<major>\d+)\.(?P<minor>\d+)$")
_WINDOWS_DRIVE_RE = re.compile(r"^[A-Za-z]:")
_CREDENTIAL_PATTERN_RE = re.compile(
    r"(?:api[_-]?key|access[_-]?token|auth[_-]?token|password|secret|bearer)\s*[=:\s]",
    re.IGNORECASE,
)

# Re-exported for convenience by A2 and downstream modules.
ALLOWED_FOUNDATIONAL_AXIOMS = FOUNDATIONAL_AXIOMS
DEFAULT_NON_SUPPRESSIBLE_RULES = NON_SUPPRESSIBLE_RULES


def _check_non_empty(value: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValueError("must be a non-empty UTF-8 string")
    return value


def _check_digest(value: str) -> str:
    if not isinstance(value, str) or not _DIGEST_RE.match(value):
        raise ValueError("must match 'sha256:<64 lowercase hex chars>'")
    return value


def _check_schema_version(value: str) -> str:
    if not isinstance(value, str):
        raise ValueError("schema_version must be a string")
    m = _SCHEMA_VERSION_RE.match(value)
    if m is None:
        raise ValueError(f"invalid schema_version format: {value!r} (expected '<major>.<minor>')")
    if m.group("major") != SUPPORTED_SCHEMA_MAJOR:
        raise ValueError(
            f"unsupported schema_version major {m.group('major')!r} in {value!r} "
            f"(supported major: {SUPPORTED_SCHEMA_MAJOR!r})"
        )
    return value


def _check_non_neg_int(value: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError("must be a non-negative integer (bool rejected)")
    return value


def _check_pos_int(value: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 1:
        raise ValueError("must be a positive integer >= 1 (bool rejected)")
    return value


def normalize_rel_path(path: str) -> str:
    """Normalize a project-relative path using forward slashes while preserving case.

    Rejects empty paths, absolute POSIX/Windows/UNC paths, and parent-directory traversal.
    """
    if not isinstance(path, str) or not path.strip():
        raise ValueError("path must be a non-empty string")
    normalized = path.replace("\\", "/")
    if normalized.startswith("/") or _WINDOWS_DRIVE_RE.match(normalized):
        raise ValueError(f"path must be project-relative, not absolute: {path!r}")
    while normalized.startswith("./"):
        normalized = normalized[2:]
    if not normalized or normalized == ".":
        raise ValueError(f"path must identify a file within the project: {path!r}")
    parts = normalized.split("/")
    if any(part == ".." for part in parts):
        raise ValueError(f"path must not traverse parent directories: {path!r}")
    return normalized


def _check_rel_path(value: str) -> str:
    return normalize_rel_path(value)


def _check_artifact_ref(value: str) -> str:
    normalized = normalize_rel_path(value)
    if _CREDENTIAL_PATTERN_RE.search(normalized) or "key=" in normalized.lower():
        raise ValueError("artifact_ref must not contain credentials or query secrets")
    return normalized


NonEmptyStr = Annotated[str, AfterValidator(_check_non_empty)]
Digest = Annotated[str, AfterValidator(_check_digest)]
SchemaVersion = Annotated[str, AfterValidator(_check_schema_version)]
NonNegInt = Annotated[StrictInt, AfterValidator(_check_non_neg_int)]
PosInt = Annotated[StrictInt, AfterValidator(_check_pos_int)]
RelPath = Annotated[str, AfterValidator(_check_rel_path)]
ArtifactRef = Annotated[str, AfterValidator(_check_artifact_ref)]


class _ContractModel(BaseModel):
    """Base model permitting forward-compatible non-semantic extension fields within v2.x."""

    model_config = ConfigDict(extra="ignore")


class ProvenanceScope(StrEnum):
    STATIC_ONLY = "static_only"
    CONFIGURED = "configured"


class RetentionPolicy(StrEnum):
    DIGEST_ONLY = "digest_only"
    REPLAY_ALLOWED = "replay_allowed"


class EmptyReason(StrEnum):
    NO_CHANGES = "no_changes"
    ALLOWED_EMPTY = "allowed_empty"


class TargetResolutionStatus(StrEnum):
    RESOLVED = "resolved"
    MISSING = "missing"
    AMBIGUOUS = "ambiguous"
    EXCLUDED = "excluded"
    ERROR = "error"


class TargetKind(StrEnum):
    DECLARATION = "declaration"
    FILE = "file"
    JOINT = "joint"
    DIFF_PAIR = "diff_pair"


class CheckLayer(StrEnum):
    EXTRACT = "extract"
    L1_STATIC = "L1-static"
    L2_PROBE = "L2-probe"
    L3_LLM = "L3-llm"
    L3_WITNESS = "L3-witness"
    EXTERNAL = "external"


class CheckStatus(StrEnum):
    COMPLETED = "completed"
    NOT_APPLICABLE = "not_applicable"
    DISABLED = "disabled"
    INCOMPLETE = "incomplete"
    ERROR = "error"


class ExecutionSource(StrEnum):
    LIVE = "live"
    CACHE = "cache"
    FALLBACK = "fallback"
    NONE = "none"


class DiagnosticImpact(StrEnum):
    FATAL = "fatal"
    INCOMPLETE = "incomplete"
    NOTICE = "notice"


class EvidenceKind(StrEnum):
    OBSERVATION = "observation"
    RULE = "rule"
    KERNEL = "kernel"
    RELATION = "relation"
    NUMERIC = "numeric"
    MODEL = "model"
    EXTERNAL = "external"


class ClaimKind(StrEnum):
    OBSERVED_FACT = "observed_fact"
    RISK = "risk"
    CONTRADICTION = "contradiction"
    NEGATION = "negation"
    TRIVIALITY = "triviality"
    REDUNDANT = "redundant"
    REACHABLE = "reachable"
    IMPLICATION = "implication"
    SEPARATION = "separation"
    ALIGNMENT = "alignment"
    NUMERIC_CANDIDATE = "numeric_candidate"


class ClaimDirection(StrEnum):
    HEAD_TO_BASE = "head_to_base"
    BASE_TO_HEAD = "base_to_head"
    NONE = "none"


class VerificationStatus(StrEnum):
    UNVERIFIED = "unverified"
    OBSERVED = "observed"
    VERIFIED = "verified"
    REJECTED = "rejected"
    UNKNOWN = "unknown"


class OnIncompletePolicy(StrEnum):
    AUTO = "auto"
    FAIL = "fail"
    ALLOW = "allow"


class CompletenessStatus(StrEnum):
    FATAL = "fatal"
    INCOMPLETE = "incomplete"
    NO_CHANGES = "no_changes"
    COMPLETE = "complete"


class AlignmentStatus(StrEnum):
    NOT_REQUESTED = "not_requested"
    ALIGNED = "aligned"
    SUSPICIOUS = "suspicious"
    MISFORMALIZED = "misformalized"
    ABSTAINED = "abstained"
    UNKNOWN = "unknown"
    MIXED = "mixed"


class DispositionAction(StrEnum):
    KEEP = "keep"
    SUPPRESS = "suppress"
    DENY_SUPPRESSION = "deny_suppression"
    DUPLICATE = "duplicate"


class ModelStage(StrEnum):
    TRANSLATE = "translate"
    JUDGE = "judge"
    ARBITRATE = "arbitrate"


class ModelSource(StrEnum):
    LIVE = "live"
    CACHE = "cache"


class ModelVerdict(StrEnum):
    ALIGNED = "ALIGNED"
    SUSPICIOUS = "SUSPICIOUS"
    MISFORMALIZED = "MISFORMALIZED"
    UNDECIDABLE = "UNDECIDABLE"


class ExternalParseStatus(StrEnum):
    VALID = "valid"
    PARTIAL = "partial"
    INVALID = "invalid"
    ABSENT = "absent"


class ContractValidationIssue(_ContractModel):
    """Structured validation issue pinpointing field location and offending ID."""

    field: str
    message: str
    code: str = "contract_violation"
    id: str | None = None


class ContractValidationError(ValueError):
    """Raised when a v2 audit report, facts bundle, or imported payload violates contract."""

    def __init__(self, issues: Sequence[ContractValidationIssue]) -> None:
        self.issues: list[ContractValidationIssue] = list(issues)
        summary = "; ".join(
            f"{issue.field}" + (f"[{issue.id}]" if issue.id else "") + f": {issue.message}"
            for issue in self.issues
        )
        super().__init__(summary)


def canonical_json(data: Any) -> str:
    """Serialize data as compact sorted-key UTF-8 JSON forbidding non-finite numbers."""
    return json.dumps(
        data,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    )


def canonical_digest(data: Any, *, namespace: str | None = None) -> str:
    """Compute a versioned SHA-256 digest over canonical JSON."""
    payload: Any = (
        {"v": AUDIT_SCHEMA_VERSION, "ns": namespace, "data": data}
        if namespace is not None
        else data
    )
    encoded = canonical_json(payload).encode("utf-8")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def parse_json_no_duplicates(raw: str | bytes) -> Any:
    """Parse JSON rejecting duplicate object keys and non-finite numeric constants."""

    def _no_duplicate_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for key, value in pairs:
            if key in obj:
                raise ContractValidationError(
                    [
                        ContractValidationIssue(
                            field=key,
                            code="duplicate_json_key",
                            message=f"duplicate JSON object key {key!r}",
                        )
                    ]
                )
            obj[key] = value
        return obj

    def _reject_constant(token: str) -> Any:
        raise ContractValidationError(
            [
                ContractValidationIssue(
                    field="$",
                    code="non_finite_number",
                    message=f"non-finite JSON number {token!r} is forbidden",
                )
            ]
        )

    try:
        return json.loads(
            raw,
            object_pairs_hook=_no_duplicate_pairs,
            parse_constant=_reject_constant,
        )
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        raise ContractValidationError(
            [ContractValidationIssue(field="$", code="invalid_json", message=f"invalid JSON payload: {exc}")]
        ) from exc


class Location(_ContractModel):
    path: RelPath
    line: PosInt
    column: PosInt


class Provenance(_ContractModel):
    tool_version: NonEmptyStr
    python_version: NonEmptyStr
    lean_version: str | None = None
    lake_version: str | None = None
    git_base: str | None = None
    merge_base: str | None = None
    head: str | None = None
    config_digest: Digest
    rules_digest: Digest
    proof_policy_digest: Digest
    scope: ProvenanceScope
    retention: RetentionPolicy


class AnonymousAnchor(_ContractModel):
    path: RelPath
    line: PosInt
    column: PosInt
    ordinal: NonNegInt
    syntax_digest: Digest


class TargetResolution(_ContractModel):
    request_id: NonEmptyStr
    requested_name: NonEmptyStr
    status: TargetResolutionStatus
    matched_ids: list[NonEmptyStr] = Field(default_factory=list)
    candidate_ids: list[NonEmptyStr] = Field(default_factory=list)
    reason: str | None = None

    @model_validator(mode="after")
    def _validate_resolution(self) -> TargetResolution:
        if self.status == TargetResolutionStatus.RESOLVED:
            if not self.matched_ids:
                raise ValueError("resolved TargetResolution must contain at least one matched_id")
        else:
            if self.matched_ids:
                raise ValueError(
                    f"non-resolved TargetResolution ({self.status.value}) must have empty matched_ids"
                )
            if not self.reason or not self.reason.strip():
                raise ValueError(
                    f"non-resolved TargetResolution ({self.status.value}) requires a non-empty reason"
                )
        if self.status == TargetResolutionStatus.AMBIGUOUS and len(self.candidate_ids) < 2:
            raise ValueError("ambiguous TargetResolution must list at least two candidate_ids")
        return self


class TargetRef(_ContractModel):
    target_id: NonEmptyStr
    stable_key: Digest
    kind: TargetKind
    project: NonEmptyStr
    path: RelPath | None = None
    full_name: str | None = None
    anonymous_anchor: AnonymousAnchor | None = None
    snapshot: Digest
    snapshot_complete: StrictBool
    type_digest: Digest | None = None
    member_ids: list[NonEmptyStr] = Field(default_factory=list)
    request_ids: list[NonEmptyStr] = Field(default_factory=list)
    base_id: NonEmptyStr | None = None
    head_id: NonEmptyStr | None = None

    @model_validator(mode="after")
    def _validate_shape(self) -> TargetRef:
        if self.kind == TargetKind.DECLARATION:
            if self.path is None:
                raise ValueError("declaration TargetRef requires path")
            has_name = bool(self.full_name and self.full_name.strip())
            has_anchor = self.anonymous_anchor is not None
            if has_name == has_anchor:
                raise ValueError(
                    "declaration TargetRef must specify exactly one of full_name or anonymous_anchor"
                )
            if self.anonymous_anchor is not None and self.anonymous_anchor.path != self.path:
                raise ValueError("anonymous_anchor.path must match declaration path")
            if self.member_ids or self.request_ids:
                raise ValueError("declaration TargetRef cannot carry member_ids or request_ids")
            if self.base_id is not None or self.head_id is not None:
                raise ValueError("declaration TargetRef cannot carry base_id or head_id")
        elif self.kind == TargetKind.FILE:
            if self.path is None:
                raise ValueError("file TargetRef requires path")
            if self.full_name is not None or self.anonymous_anchor is not None:
                raise ValueError("file TargetRef cannot carry full_name or anonymous_anchor")
            if self.member_ids or self.request_ids:
                raise ValueError("file TargetRef cannot carry member_ids or request_ids")
            if self.base_id is not None or self.head_id is not None:
                raise ValueError("file TargetRef cannot carry base_id or head_id")
        elif self.kind == TargetKind.JOINT:
            if self.anonymous_anchor is not None:
                raise ValueError("joint TargetRef cannot carry anonymous_anchor")
            if self.base_id is not None or self.head_id is not None:
                raise ValueError("joint TargetRef cannot carry base_id or head_id")
            if len(set(self.member_ids)) != len(self.member_ids):
                raise ValueError("joint TargetRef member_ids must be deduplicated")
        elif self.kind == TargetKind.DIFF_PAIR:
            if self.anonymous_anchor is not None:
                raise ValueError("diff_pair TargetRef cannot carry anonymous_anchor")
            if self.member_ids or self.request_ids:
                raise ValueError("diff_pair TargetRef cannot carry member_ids or request_ids")
            if self.base_id is None and self.head_id is None:
                raise ValueError("diff_pair TargetRef requires at least one of base_id or head_id")
            if self.base_id is not None and self.head_id is not None and self.base_id == self.head_id:
                raise ValueError("diff_pair TargetRef base_id and head_id must be distinct targets")
        return self


class Usage(_ContractModel):
    new_input: NonNegInt | None = None
    new_output: NonNegInt | None = None
    historical_input: NonNegInt | None = None
    historical_output: NonNegInt | None = None


class CheckRun(_ContractModel):
    check_id: NonEmptyStr
    check_kind: NonEmptyStr
    target_ids: list[NonEmptyStr] = Field(min_length=1)
    layer: CheckLayer
    required: StrictBool
    status: CheckStatus
    execution_source: ExecutionSource
    reason_code: str | None = None
    reasons: list[str] = Field(default_factory=list)
    elapsed_ms: NonNegInt = 0
    attempts: NonNegInt = 0
    usage: Usage | None = None
    evidence_ids: list[NonEmptyStr] = Field(default_factory=list)

    @model_validator(mode="after")
    def _validate_check(self) -> CheckRun:
        if self.required and self.status == CheckStatus.DISABLED:
            raise ValueError("required check cannot have status 'disabled'")
        if self.status in {
            CheckStatus.INCOMPLETE,
            CheckStatus.ERROR,
            CheckStatus.DISABLED,
            CheckStatus.NOT_APPLICABLE,
        } and not ((self.reason_code and self.reason_code.strip()) or self.reasons):
            raise ValueError(
                f"check with status {self.status.value!r} requires reason_code or reasons"
            )
        if self.execution_source == ExecutionSource.NONE and self.attempts != 0:
            raise ValueError("check with execution_source 'none' must have attempts == 0")
        if self.execution_source == ExecutionSource.CACHE:
            if self.attempts != 0:
                raise ValueError("pure cache hit check must have attempts == 0")
            if self.usage is not None and (
                (self.usage.new_input is not None and self.usage.new_input != 0)
                or (self.usage.new_output is not None and self.usage.new_output != 0)
            ):
                raise ValueError("pure cache hit check cannot record non-zero new token usage")
        if self.usage is not None and self.layer != CheckLayer.L3_LLM:
            raise ValueError("only L3-llm checks may populate token usage")
        if len(set(self.evidence_ids)) != len(self.evidence_ids):
            raise ValueError("check evidence_ids must not contain duplicates")
        return self


class Claim(_ContractModel):
    kind: ClaimKind
    statement: NonEmptyStr
    goal_digest: Digest | None = None
    direction: ClaimDirection = ClaimDirection.NONE
    subject_ids: list[NonEmptyStr] = Field(min_length=1)

    @model_validator(mode="after")
    def _validate_direction(self) -> Claim:
        if self.kind == ClaimKind.IMPLICATION:
            if self.direction == ClaimDirection.NONE:
                raise ValueError("implication claim requires direction head_to_base or base_to_head")
        elif self.direction != ClaimDirection.NONE:
            raise ValueError(f"claim kind {self.kind.value!r} must have direction 'none'")
        return self


class ProofReceipt(_ContractModel):
    formal_target_id: NonEmptyStr
    goal_digest: Digest
    term_type_digest: Digest
    environment_digest: Digest
    policy_digest: Digest
    universes: list[str] = Field(default_factory=list)
    axioms: list[str] = Field(default_factory=list)
    defeq: StrictBool
    closed: StrictBool
    acyclic: StrictBool
    axioms_complete: StrictBool
    replay_ok: StrictBool
    witness_digest: Digest | None = None
    premises_verified: StrictBool | None = None

    def check_qualified(
        self,
        allowed_axioms: frozenset[str] = ALLOWED_FOUNDATIONAL_AXIOMS,
    ) -> list[str]:
        """Return qualification failure reasons; empty list means receipt is qualified."""
        failures: list[str] = []
        for field_name in ("defeq", "closed", "acyclic", "axioms_complete", "replay_ok"):
            if not getattr(self, field_name):
                failures.append(f"proof.{field_name} is False")
        if "sorryAx" in self.axioms:
            failures.append("proof uses forbidden axiom 'sorryAx'")
        extra = sorted(set(self.axioms) - allowed_axioms - {"sorryAx"})
        if extra:
            failures.append(f"proof uses disallowed axioms: {', '.join(extra)}")
        if self.premises_verified is False:
            failures.append("proof.premises_verified is False")
        if self.witness_digest is not None and self.premises_verified is not True:
            failures.append("proof with witness_digest requires premises_verified=True")
        return failures


class ObservationDetail(_ContractModel):
    predicate: NonEmptyStr
    version: NonEmptyStr
    location: Location | None = None
    input_digest: Digest


class ModelDetail(_ContractModel):
    stage: ModelStage
    verdict: ModelVerdict | None = None
    request_digest: Digest
    candidate_ids: list[NonEmptyStr] = Field(default_factory=list)

    @model_validator(mode="after")
    def _validate_stage_verdict(self) -> ModelDetail:
        if self.stage == ModelStage.TRANSLATE and self.verdict is not None:
            raise ValueError("translate stage ModelDetail must have verdict=None")
        if self.stage in {ModelStage.JUDGE, ModelStage.ARBITRATE} and self.verdict is None:
            raise ValueError(f"{self.stage.value} stage ModelDetail requires a ModelVerdict")
        return self


class NumericDetail(_ContractModel):
    input_digest: Digest
    environment_digest: Digest
    parameters: dict[str, str] = Field(default_factory=dict)
    precision_bits: PosInt
    error_bound: str | None = None
    seed: NonNegInt | None = None


class ExternalDetail(_ContractModel):
    tool: NonEmptyStr
    version: str | None = None
    return_code: StrictInt | None = None
    parse_status: ExternalParseStatus


class ProofDetail(_ContractModel):
    candidate_digest: Digest | None = None
    obligation: NonEmptyStr
    failure_code: str | None = None


EvidenceDetail = ObservationDetail | ModelDetail | NumericDetail | ExternalDetail | ProofDetail

_EXPECTED_DETAIL_TYPE: dict[EvidenceKind, type[_ContractModel]] = {
    EvidenceKind.OBSERVATION: ObservationDetail,
    EvidenceKind.RULE: ObservationDetail,
    EvidenceKind.KERNEL: ProofDetail,
    EvidenceKind.RELATION: ProofDetail,
    EvidenceKind.NUMERIC: NumericDetail,
    EvidenceKind.MODEL: ModelDetail,
    EvidenceKind.EXTERNAL: ExternalDetail,
}


class Evidence(_ContractModel):
    id: NonEmptyStr
    check_id: NonEmptyStr
    target_ids: list[NonEmptyStr] = Field(min_length=1)
    kind: EvidenceKind
    claim: Claim
    context_digest: Digest
    verification: VerificationStatus
    artifact_ref: ArtifactRef | None = None
    artifact_digest: Digest | None = None
    proof: ProofReceipt | None = None
    detail: EvidenceDetail

    @model_validator(mode="after")
    def _validate_evidence(self) -> Evidence:
        if self.claim.subject_ids != self.target_ids:
            raise ValueError("claim.subject_ids must exactly match evidence.target_ids")
        if (self.artifact_ref is None) != (self.artifact_digest is None):
            raise ValueError("artifact_ref and artifact_digest must be provided as a pair")
        expected_detail = _EXPECTED_DETAIL_TYPE[self.kind]
        if not isinstance(self.detail, expected_detail):
            raise ValueError(
                f"evidence kind {self.kind.value!r} requires {expected_detail.__name__} detail, "
                f"got {type(self.detail).__name__}"
            )
        if self.proof is not None and self.kind not in {EvidenceKind.KERNEL, EvidenceKind.RELATION}:
            raise ValueError(
                f"only kernel or relation evidence may carry a ProofReceipt (got {self.kind.value!r})"
            )
        if self.verification == VerificationStatus.OBSERVED and self.kind not in {
            EvidenceKind.OBSERVATION,
            EvidenceKind.RULE,
            EvidenceKind.EXTERNAL,
        }:
            raise ValueError(
                f"verification 'observed' is not allowed for evidence kind {self.kind.value!r}"
            )
        if self.verification == VerificationStatus.VERIFIED:
            if self.kind not in {EvidenceKind.KERNEL, EvidenceKind.RELATION}:
                raise ValueError(
                    f"verification 'verified' is only allowed for kernel/relation evidence "
                    f"(got {self.kind.value!r})"
                )
            if self.proof is None:
                raise ValueError("verified evidence requires a ProofReceipt")
            if self.claim.goal_digest is None:
                raise ValueError("verified evidence requires claim.goal_digest")
            if self.proof.goal_digest != self.claim.goal_digest:
                raise ValueError("proof.goal_digest must match claim.goal_digest")
            failures = self.proof.check_qualified()
            if failures:
                raise ValueError("unqualified ProofReceipt: " + "; ".join(failures))
        if self.kind == EvidenceKind.RELATION:
            if len(self.target_ids) != 1:
                raise ValueError("relation evidence must target exactly one diff_pair target")
            if self.claim.kind not in {ClaimKind.IMPLICATION, ClaimKind.SEPARATION}:
                raise ValueError(
                    f"relation evidence requires implication or separation claim (got {self.claim.kind.value!r})"
                )
        return self


class FindingV2(_ContractModel):
    finding_id: NonEmptyStr
    check_id: NonEmptyStr
    target_ids: list[NonEmptyStr] = Field(min_length=1)
    rule_id: NonEmptyStr
    sci_dimension: SCIDimension
    sci_category: NonEmptyStr
    layer: CheckLayer
    claim_kind: ClaimKind
    evidence_ids: list[NonEmptyStr] = Field(min_length=1)
    severity: Severity
    title: NonEmptyStr
    detail: str
    location: Location | None = None

    @model_validator(mode="after")
    def _validate_finding(self) -> FindingV2:
        if len(set(self.evidence_ids)) != len(self.evidence_ids):
            raise ValueError("finding evidence_ids must not contain duplicates")
        return self


class TargetResult(_ContractModel):
    target_id: NonEmptyStr
    check_ids: list[NonEmptyStr] = Field(default_factory=list)
    finding_ids: list[NonEmptyStr] = Field(default_factory=list)
    spec_source: str | None = None
    spec_digest: Digest | None = None
    blueprint_node_id: str | None = None
    alignment: AlignmentStatus

    @model_validator(mode="after")
    def _validate_unique_lists(self) -> TargetResult:
        if len(set(self.check_ids)) != len(self.check_ids):
            raise ValueError("TargetResult check_ids must not contain duplicates")
        if len(set(self.finding_ids)) != len(self.finding_ids):
            raise ValueError("TargetResult finding_ids must not contain duplicates")
        return self


class Diagnostic(_ContractModel):
    code: NonEmptyStr
    message: NonEmptyStr
    impact: DiagnosticImpact
    request_id: NonEmptyStr | None = None
    target_id: NonEmptyStr | None = None
    check_id: NonEmptyStr | None = None


class Suppression(_ContractModel):
    target_id: str
    rule_id: str
    source: str
    reason: str
    location: Location | None = None


class Policy(_ContractModel):
    fail_on: Severity | Literal["none"]
    on_incomplete: OnIncompletePolicy
    strict: StrictBool
    allow_empty: StrictBool
    suppressions: list[Suppression] = Field(default_factory=list)
    version: NonEmptyStr


class Disposition(_ContractModel):
    finding_id: NonEmptyStr
    action: DispositionAction
    reason: str | None = None
    canonical_id: NonEmptyStr | None = None
    effective_severity: Severity | None = None

    @model_validator(mode="after")
    def _validate_disposition(self) -> Disposition:
        if self.action in {DispositionAction.KEEP, DispositionAction.DENY_SUPPRESSION}:
            if self.effective_severity is None:
                raise ValueError(f"disposition {self.action.value!r} requires effective_severity")
            if self.canonical_id is not None:
                raise ValueError(f"disposition {self.action.value!r} must not set canonical_id")
        elif self.action == DispositionAction.SUPPRESS:
            if self.effective_severity is not None:
                raise ValueError("suppressed disposition must have effective_severity=None")
            if self.canonical_id is not None:
                raise ValueError("suppressed disposition must not set canonical_id")
        elif self.action == DispositionAction.DUPLICATE:
            if self.effective_severity is not None:
                raise ValueError("duplicate disposition must have effective_severity=None")
            if self.canonical_id is None:
                raise ValueError("duplicate disposition requires canonical_id")
            if self.canonical_id == self.finding_id:
                raise ValueError("duplicate disposition canonical_id must not reference itself")
        return self


class Decision(_ContractModel):
    completeness: CompletenessStatus
    alignment: AlignmentStatus
    dispositions: list[Disposition] = Field(default_factory=list)
    effective_findings: list[NonEmptyStr] = Field(default_factory=list)
    max_severity: Severity | None = None
    threshold_hit: StrictBool
    exit_code: Literal[0, 1, 2, 3]


class AuditFacts(_ContractModel):
    """Immutable top-level audit facts prior to policy evaluation."""

    schema_version: SchemaVersion = AUDIT_SCHEMA_VERSION
    run_id: NonEmptyStr
    provenance: Provenance
    requested_targets: list[TargetResolution] = Field(default_factory=list)
    targets: list[TargetRef] = Field(default_factory=list)
    checks: list[CheckRun] = Field(default_factory=list)
    evidence: list[Evidence] = Field(default_factory=list)
    findings: list[FindingV2] = Field(default_factory=list)
    results: list[TargetResult] = Field(default_factory=list)
    errors: list[Diagnostic] = Field(default_factory=list)
    excluded_constants: list[ExcludedConstIR] = Field(default_factory=list)
    skipped_unchanged_decls: NonNegInt = 0
    external_gate_notes: list[str] = Field(default_factory=list)
    empty_reason: EmptyReason | None = None


class AuditReportV2(AuditFacts):
    """Complete Protocol 2.0 audit report combining facts, effective policy, and decision."""

    policy: Policy
    decision: Decision


# Inter-module value types required by contract v2 §1 and §4.


class CheckSpec(_ContractModel):
    check_id: NonEmptyStr
    check_kind: NonEmptyStr
    target_ids: list[NonEmptyStr] = Field(min_length=1)
    layer: CheckLayer
    required: StrictBool
    config_digest: Digest


class CheckBatch(_ContractModel):
    checks: list[CheckRun] = Field(default_factory=list)
    evidence: list[Evidence] = Field(default_factory=list)
    findings: list[FindingV2] = Field(default_factory=list)
    errors: list[Diagnostic] = Field(default_factory=list)


class Binding(_ContractModel):
    binder_index: NonNegInt
    term: str


class Candidate(_ContractModel):
    candidate_id: NonEmptyStr
    source_evidence_id: NonEmptyStr
    member_id: NonEmptyStr | None = None
    snapshot: Digest
    expected_type_digest: Digest | None = None
    assignments: list[Binding] = Field(default_factory=list)
    proof_text: str | None = None


class Translation(_ContractModel):
    text: NonEmptyStr


class Judgement(_ContractModel):
    verdict: ModelVerdict
    summary: str
    sci_category: str
    missing_context: list[str] = Field(default_factory=list)


class FindingDraft(_ContractModel):
    stable_key: Digest
    rule_id: Literal["LSG302", "LSG303", "LSG304"]
    severity: Severity
    title: NonEmptyStr
    detail: str
    candidate_index: NonNegInt | None = None


class ModelRequest(_ContractModel):
    stage: ModelStage
    request_digest: Digest
    prompt_digest: Digest
    input_digest: Digest
    protocol_digest: Digest
    parent_digests: list[Digest] = Field(default_factory=list)
    provider: NonEmptyStr
    model: NonEmptyStr
    template_version: NonEmptyStr
    sample_index: NonNegInt
    requested_samples: PosInt
    raw_prompt: str = Field(default="", exclude=True)


class ModelResult(_ContractModel):
    request_digest: Digest
    stage: ModelStage
    source: ModelSource
    usage: Usage
    validated_payload: Translation | Judgement
    candidates: list[Candidate] = Field(default_factory=list)
    raw_findings: list[FindingDraft] = Field(default_factory=list)

    @model_validator(mode="after")
    def _validate_stage_payload(self) -> ModelResult:
        if self.stage == ModelStage.TRANSLATE and not isinstance(self.validated_payload, Translation):
            raise ValueError("translate ModelResult requires Translation payload")
        if self.stage in {ModelStage.JUDGE, ModelStage.ARBITRATE} and not isinstance(
            self.validated_payload, Judgement
        ):
            raise ValueError(f"{self.stage.value} ModelResult requires Judgement payload")
        return self


# Constructors for canonical identities and composite targets.


def make_anonymous_anchor(
    path: str,
    line: int,
    column: int,
    ordinal: int,
    syntax_digest: str,
) -> AnonymousAnchor:
    """Construct a validated 1-based anonymous declaration anchor."""
    return AnonymousAnchor(
        path=normalize_rel_path(path),
        line=line,
        column=column,
        ordinal=ordinal,
        syntax_digest=syntax_digest,
    )


def compute_target_stable_key(
    *,
    kind: TargetKind,
    project: str,
    path: str | None = None,
    full_name: str | None = None,
    anonymous_anchor: AnonymousAnchor | None = None,
    member_stable_keys: Sequence[str] = (),
    base_stable_key: str | None = None,
    head_stable_key: str | None = None,
) -> str:
    """Compute a snapshot-independent canonical stable_key digest for a target."""
    rel = normalize_rel_path(path) if path is not None else None
    payload: dict[str, Any] = {
        "kind": kind.value,
        "project": project,
        "path": rel,
        "full_name": full_name,
        "anonymous_anchor": (
            anonymous_anchor.model_dump(mode="json") if anonymous_anchor is not None else None
        ),
        "member_stable_keys": list(member_stable_keys),
        "base_stable_key": base_stable_key,
        "head_stable_key": head_stable_key,
    }
    return canonical_digest(payload, namespace="target_stable_key")


def compute_target_id(
    stable_key: str,
    snapshot: str,
    type_digest: str | None = None,
) -> str:
    """Compute a snapshot-bound target_id from stable_key, snapshot, and optional type_digest."""
    digest = canonical_digest(
        {"stable_key": stable_key, "snapshot": snapshot, "type_digest": type_digest},
        namespace="target_id",
    )
    return "tgt_" + digest.split(":", 1)[1][:16]


def make_declaration_ref(
    *,
    project: str,
    path: str,
    snapshot: str,
    full_name: str | None = None,
    anonymous_anchor: AnonymousAnchor | None = None,
    type_digest: str | None = None,
    snapshot_complete: bool = True,
    target_id: str | None = None,
) -> TargetRef:
    """Construct a named or anonymous declaration TargetRef with canonical keys."""
    rel = normalize_rel_path(path)
    stable_key = compute_target_stable_key(
        kind=TargetKind.DECLARATION,
        project=project,
        path=rel,
        full_name=full_name,
        anonymous_anchor=anonymous_anchor,
    )
    tid = target_id or compute_target_id(stable_key, snapshot, type_digest)
    return TargetRef(
        target_id=tid,
        stable_key=stable_key,
        kind=TargetKind.DECLARATION,
        project=project,
        path=rel,
        full_name=full_name,
        anonymous_anchor=anonymous_anchor,
        snapshot=snapshot,
        snapshot_complete=snapshot_complete,
        type_digest=type_digest,
    )


def make_file_ref(
    *,
    project: str,
    path: str,
    snapshot: str,
    snapshot_complete: bool = True,
    target_id: str | None = None,
) -> TargetRef:
    """Construct a file TargetRef with canonical keys."""
    rel = normalize_rel_path(path)
    stable_key = compute_target_stable_key(kind=TargetKind.FILE, project=project, path=rel)
    tid = target_id or compute_target_id(stable_key, snapshot)
    return TargetRef(
        target_id=tid,
        stable_key=stable_key,
        kind=TargetKind.FILE,
        project=project,
        path=rel,
        snapshot=snapshot,
        snapshot_complete=snapshot_complete,
    )


def make_joint_ref(
    *,
    project: str,
    request_ids: Sequence[str],
    members: Sequence[TargetRef],
    path: str | None = None,
    snapshot_complete: bool | None = None,
    target_id: str | None = None,
) -> TargetRef:
    """Construct a joint TargetRef preserving ordered requests and first-seen unique members."""
    dedup_members: list[TargetRef] = []
    seen: set[str] = set()
    for member in members:
        if member.target_id in seen:
            continue
        seen.add(member.target_id)
        dedup_members.append(member)

    rel = normalize_rel_path(path) if path is not None else None
    member_ids = [m.target_id for m in dedup_members]
    member_keys = [m.stable_key for m in dedup_members]
    member_snapshots = [m.snapshot for m in dedup_members]

    stable_key = compute_target_stable_key(
        kind=TargetKind.JOINT,
        project=project,
        path=rel,
        member_stable_keys=member_keys,
    )
    snapshot = canonical_digest(
        {"member_snapshots": member_snapshots, "request_ids": list(request_ids)},
        namespace="joint_snapshot",
    )
    complete = (
        snapshot_complete
        if snapshot_complete is not None
        else (bool(dedup_members) and all(m.snapshot_complete for m in dedup_members))
    )
    tid = target_id or compute_target_id(stable_key, snapshot)
    return TargetRef(
        target_id=tid,
        stable_key=stable_key,
        kind=TargetKind.JOINT,
        project=project,
        path=rel,
        snapshot=snapshot,
        snapshot_complete=complete,
        member_ids=member_ids,
        request_ids=list(request_ids),
    )


def make_diff_pair_ref(
    *,
    project: str,
    base: TargetRef | None,
    head: TargetRef | None,
    path: str | None = None,
    full_name: str | None = None,
    target_id: str | None = None,
) -> TargetRef:
    """Construct a diff_pair TargetRef binding independent base and head snapshots."""
    if base is None and head is None:
        raise ValueError("diff_pair requires at least one of base or head")
    if base is not None and head is not None and base.target_id == head.target_id:
        raise ValueError("diff_pair base and head must be distinct targets")

    rel = normalize_rel_path(path) if path is not None else (
        head.path if head is not None and head.path is not None else (base.path if base else None)
    )
    name = full_name if full_name is not None else (
        head.full_name if head is not None else (base.full_name if base else None)
    )
    stable_key = compute_target_stable_key(
        kind=TargetKind.DIFF_PAIR,
        project=project,
        path=rel,
        full_name=name,
        base_stable_key=base.stable_key if base is not None else None,
        head_stable_key=head.stable_key if head is not None else None,
    )
    snapshot = canonical_digest(
        {
            "base_snapshot": base.snapshot if base is not None else None,
            "head_snapshot": head.snapshot if head is not None else None,
        },
        namespace="diff_pair_snapshot",
    )
    sides = [s for s in (base, head) if s is not None]
    complete = all(s.snapshot_complete for s in sides)
    tid = target_id or compute_target_id(stable_key, snapshot)
    return TargetRef(
        target_id=tid,
        stable_key=stable_key,
        kind=TargetKind.DIFF_PAIR,
        project=project,
        path=rel,
        full_name=name,
        snapshot=snapshot,
        snapshot_complete=complete,
        base_id=base.target_id if base is not None else None,
        head_id=head.target_id if head is not None else None,
    )


# Cross-entity validation, import boundary, and round-trip serialization.


def _check_unique_ids(
    items: Sequence[Any],
    attr: str,
    collection: str,
    issues: list[ContractValidationIssue],
) -> dict[str, Any]:
    mapping: dict[str, Any] = {}
    for idx, item in enumerate(items):
        item_id = getattr(item, attr)
        if item_id in mapping:
            issues.append(
                ContractValidationIssue(
                    field=f"{collection}[{idx}].{attr}",
                    id=item_id,
                    code="duplicate_id",
                    message=f"duplicate {attr} {item_id!r} in {collection}",
                )
            )
        else:
            mapping[item_id] = item
    return mapping


def _detect_target_cycles(
    targets_by_id: dict[str, TargetRef],
    issues: list[ContractValidationIssue],
) -> None:
    color: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done

    def _children(t: TargetRef) -> list[str]:
        if t.kind == TargetKind.JOINT:
            return list(t.member_ids)
        if t.kind == TargetKind.DIFF_PAIR:
            return [tid for tid in (t.base_id, t.head_id) if tid is not None]
        return []

    def _dfs(tid: str, stack: list[str]) -> None:
        color[tid] = 1
        target = targets_by_id[tid]
        for child_id in _children(target):
            if child_id not in targets_by_id:
                continue
            state = color.get(child_id, 0)
            if state == 1:
                cycle = " -> ".join(stack[stack.index(child_id) :] + [child_id])
                issues.append(
                    ContractValidationIssue(
                        field="targets",
                        id=tid,
                        code="cyclic_target",
                        message=f"cyclic composite target reference detected: {cycle}",
                    )
                )
            elif state == 0:
                _dfs(child_id, stack + [child_id])
        color[tid] = 2

    for tid in targets_by_id:
        if color.get(tid, 0) == 0:
            _dfs(tid, [tid])


def validate_audit_facts(
    facts: AuditFacts,
    *,
    trust_mode: Literal["live_verifier", "imported"] = "live_verifier",
) -> list[ContractValidationIssue]:
    """Validate all cross-entity invariants of :class:`AuditFacts` without raising."""
    issues: list[ContractValidationIssue] = []

    req_by_id = _check_unique_ids(
        facts.requested_targets, "request_id", "requested_targets", issues
    )
    targets_by_id = _check_unique_ids(facts.targets, "target_id", "targets", issues)
    checks_by_id = _check_unique_ids(facts.checks, "check_id", "checks", issues)
    evidence_by_id = _check_unique_ids(facts.evidence, "id", "evidence", issues)
    findings_by_id = _check_unique_ids(facts.findings, "finding_id", "findings", issues)
    results_by_id = _check_unique_ids(facts.results, "target_id", "results", issues)

    # 1. TargetResolution references
    for i, res in enumerate(facts.requested_targets):
        for j, mid in enumerate(res.matched_ids):
            if mid not in targets_by_id:
                issues.append(
                    ContractValidationIssue(
                        field=f"requested_targets[{i}].matched_ids[{j}]",
                        id=mid,
                        code="dangling_target",
                        message=f"dangling target reference {mid!r}",
                    )
                )
        for j, cid in enumerate(res.candidate_ids):
            if cid not in targets_by_id:
                issues.append(
                    ContractValidationIssue(
                        field=f"requested_targets[{i}].candidate_ids[{j}]",
                        id=cid,
                        code="dangling_target",
                        message=f"dangling candidate target reference {cid!r}",
                    )
                )

    # 2. Composite target references and acyclicity
    for i, target in enumerate(facts.targets):
        if target.kind == TargetKind.JOINT:
            for j, mid in enumerate(target.member_ids):
                if mid not in targets_by_id:
                    issues.append(
                        ContractValidationIssue(
                            field=f"targets[{i}].member_ids[{j}]",
                            id=mid,
                            code="dangling_member",
                            message=f"joint target {target.target_id!r} references missing member {mid!r}",
                        )
                    )
            for j, rid in enumerate(target.request_ids):
                if rid not in req_by_id:
                    issues.append(
                        ContractValidationIssue(
                            field=f"targets[{i}].request_ids[{j}]",
                            id=rid,
                            code="dangling_request",
                            message=f"joint target {target.target_id!r} references missing request {rid!r}",
                        )
                    )
        elif target.kind == TargetKind.DIFF_PAIR:
            if target.base_id is not None and target.base_id not in targets_by_id:
                issues.append(
                    ContractValidationIssue(
                        field=f"targets[{i}].base_id",
                        id=target.base_id,
                        code="dangling_target",
                        message=f"diff_pair {target.target_id!r} references missing base_id {target.base_id!r}",
                    )
                )
            if target.head_id is not None and target.head_id not in targets_by_id:
                issues.append(
                    ContractValidationIssue(
                        field=f"targets[{i}].head_id",
                        id=target.head_id,
                        code="dangling_target",
                        message=f"diff_pair {target.target_id!r} references missing head_id {target.head_id!r}",
                    )
                )
    _detect_target_cycles(targets_by_id, issues)

    # 2b. Verify canonical identity, member order, and composite snapshot integrity.
    # NOTE: These checks verify record identity consistency only; mathematical definitional
    # equality is established exclusively by Lean's kernel via ProofReceipt.defeq.
    for i, target in enumerate(facts.targets):
        expected_stable_key: str | None = None
        expected_snapshot: str | None = None
        if target.kind == TargetKind.DECLARATION:
            expected_stable_key = compute_target_stable_key(
                kind=TargetKind.DECLARATION,
                project=target.project,
                path=target.path,
                full_name=target.full_name,
                anonymous_anchor=target.anonymous_anchor,
            )
            expected_snapshot = target.snapshot
        elif target.kind == TargetKind.FILE:
            expected_stable_key = compute_target_stable_key(
                kind=TargetKind.FILE,
                project=target.project,
                path=target.path,
            )
            expected_snapshot = target.snapshot
        elif target.kind == TargetKind.JOINT:
            if all(mid in targets_by_id for mid in target.member_ids):
                members = [targets_by_id[mid] for mid in target.member_ids]
                expected_stable_key = compute_target_stable_key(
                    kind=TargetKind.JOINT,
                    project=target.project,
                    path=target.path,
                    member_stable_keys=[m.stable_key for m in members],
                )
                expected_snapshot = canonical_digest(
                    {"member_snapshots": [m.snapshot for m in members], "request_ids": list(target.request_ids)},
                    namespace="joint_snapshot",
                )
                if target.snapshot != expected_snapshot:
                    issues.append(ContractValidationIssue(
                        field=f"targets[{i}].snapshot",
                        id=target.target_id,
                        code="joint_snapshot_mismatch",
                        message=f"joint target {target.target_id!r} snapshot does not match ordered member snapshots and request_ids",
                    ))
                if target.snapshot_complete and (
                    not members
                    or any(not m.snapshot_complete for m in members)
                    or any(
                        (req_by_id.get(rid) is not None and req_by_id[rid].status != TargetResolutionStatus.RESOLVED)
                        for rid in target.request_ids
                    )
                ):
                    issues.append(ContractValidationIssue(
                        field=f"targets[{i}].snapshot_complete",
                        id=target.target_id,
                        code="incomplete_composite_snapshot",
                        message=f"joint target {target.target_id!r} cannot set snapshot_complete=True when members or requests are missing or incomplete",
                    ))
            if target.request_ids and all(rid in req_by_id for rid in target.request_ids):
                expected_member_ids: list[str] = []
                seen_mids: set[str] = set()
                for rid in target.request_ids:
                    req = req_by_id[rid]
                    if req.status != TargetResolutionStatus.RESOLVED:
                        continue
                    for mid in req.matched_ids:
                        if mid in targets_by_id and mid not in seen_mids:
                            seen_mids.add(mid)
                            expected_member_ids.append(mid)
                if target.member_ids != expected_member_ids:
                    issues.append(ContractValidationIssue(
                        field=f"targets[{i}].member_ids",
                        id=target.target_id,
                        code="joint_member_order_mismatch",
                        message=f"joint target {target.target_id!r} member_ids {target.member_ids!r} do not match ordered unique resolved members {expected_member_ids!r}",
                    ))
        elif target.kind == TargetKind.DIFF_PAIR:
            base_t = targets_by_id.get(target.base_id) if target.base_id is not None else None
            head_t = targets_by_id.get(target.head_id) if target.head_id is not None else None
            if (target.base_id is None or base_t is not None) and (target.head_id is None or head_t is not None):
                expected_stable_key = compute_target_stable_key(
                    kind=TargetKind.DIFF_PAIR,
                    project=target.project,
                    path=target.path,
                    full_name=target.full_name,
                    base_stable_key=base_t.stable_key if base_t is not None else None,
                    head_stable_key=head_t.stable_key if head_t is not None else None,
                )
                expected_snapshot = canonical_digest(
                    {
                        "base_snapshot": base_t.snapshot if base_t is not None else None,
                        "head_snapshot": head_t.snapshot if head_t is not None else None,
                    },
                    namespace="diff_pair_snapshot",
                )
                if target.snapshot != expected_snapshot:
                    issues.append(ContractValidationIssue(
                        field=f"targets[{i}].snapshot",
                        id=target.target_id,
                        code="diff_pair_snapshot_mismatch",
                        message=f"diff_pair target {target.target_id!r} snapshot does not match base and head snapshots",
                    ))
                sides = [s for s in (base_t, head_t) if s is not None]
                if target.snapshot_complete and any(not s.snapshot_complete for s in sides):
                    issues.append(ContractValidationIssue(
                        field=f"targets[{i}].snapshot_complete",
                        id=target.target_id,
                        code="incomplete_composite_snapshot",
                        message=f"diff_pair target {target.target_id!r} cannot set snapshot_complete=True when a side snapshot is incomplete",
                    ))

        if expected_stable_key is not None and target.stable_key != expected_stable_key:
            issues.append(ContractValidationIssue(
                field=f"targets[{i}].stable_key",
                id=target.target_id,
                code="target_stable_key_mismatch",
                message=f"target {target.target_id!r} stable_key does not match canonical identity",
            ))
        if expected_stable_key is not None and expected_snapshot is not None:
            expected_id = compute_target_id(expected_stable_key, expected_snapshot, target.type_digest)
            if target.target_id != expected_id:
                issues.append(ContractValidationIssue(
                    field=f"targets[{i}].target_id",
                    id=target.target_id,
                    code="target_id_mismatch",
                    message=f"target_id {target.target_id!r} does not match canonical id {expected_id!r} for its stable_key, snapshot, and type_digest",
                ))

    # 3. CheckRun references and reverse evidence links
    for i, check in enumerate(facts.checks):
        for j, tid in enumerate(check.target_ids):
            if tid not in targets_by_id:
                issues.append(
                    ContractValidationIssue(
                        field=f"checks[{i}].target_ids[{j}]",
                        id=tid,
                        code="dangling_target",
                        message=f"check {check.check_id!r} references missing target {tid!r}",
                    )
                )
        for j, eid in enumerate(check.evidence_ids):
            ev = evidence_by_id.get(eid)
            if ev is None:
                issues.append(
                    ContractValidationIssue(
                        field=f"checks[{i}].evidence_ids[{j}]",
                        id=eid,
                        code="dangling_evidence",
                        message=f"check {check.check_id!r} references missing evidence {eid!r}",
                    )
                )
            elif ev.check_id != check.check_id:
                issues.append(
                    ContractValidationIssue(
                        field=f"checks[{i}].evidence_ids[{j}]",
                        id=eid,
                        code="reverse_link_mismatch",
                        message=(
                            f"check {check.check_id!r} lists evidence {eid!r}, "
                            f"but evidence.check_id is {ev.check_id!r}"
                        ),
                    )
                )

    # 4. Evidence references, scope subset, snapshot integrity, trust, and conflicts
    verified_rel_index: dict[tuple[str, str], set[tuple[ClaimKind, ClaimDirection]]] = {}
    for i, ev in enumerate(facts.evidence):
        check = checks_by_id.get(ev.check_id)
        if check is None:
            issues.append(
                ContractValidationIssue(
                    field=f"evidence[{i}].check_id",
                    id=ev.check_id,
                    code="dangling_check",
                    message=f"evidence {ev.id!r} references missing check {ev.check_id!r}",
                )
            )
        else:
            if ev.id not in check.evidence_ids:
                issues.append(
                    ContractValidationIssue(
                        field=f"evidence[{i}].check_id",
                        id=ev.id,
                        code="reverse_link_mismatch",
                        message=(
                            f"evidence {ev.id!r} points to check {check.check_id!r}, "
                            f"but check.evidence_ids omits {ev.id!r}"
                        ),
                    )
                )
            check_targets = set(check.target_ids)
            for j, tid in enumerate(ev.target_ids):
                if tid not in check_targets:
                    issues.append(
                        ContractValidationIssue(
                            field=f"evidence[{i}].target_ids[{j}]",
                            id=tid,
                            code="target_scope_violation",
                            message=(
                                f"evidence {ev.id!r} target {tid!r} is not within "
                                f"owning check {check.check_id!r} scope"
                            ),
                        )
                    )

        ev_targets: list[TargetRef] = []
        for j, tid in enumerate(ev.target_ids):
            t = targets_by_id.get(tid)
            if t is None:
                issues.append(
                    ContractValidationIssue(
                        field=f"evidence[{i}].target_ids[{j}]",
                        id=tid,
                        code="dangling_target",
                        message=f"evidence {ev.id!r} references missing target {tid!r}",
                    )
                )
            else:
                ev_targets.append(t)

        if ev.kind == EvidenceKind.KERNEL:
            if (ev.proof is not None or ev.verification == VerificationStatus.VERIFIED) and len(ev.target_ids) != 1:
                issues.append(ContractValidationIssue(
                    field=f"evidence[{i}].target_ids",
                    id=ev.id,
                    code="kernel_proof_multi_target",
                    message=f"kernel proof evidence {ev.id!r} must bind exactly one concrete declaration target, got {ev.target_ids!r}",
                ))
            for j, t in enumerate(ev_targets):
                if t.kind == TargetKind.JOINT:
                    issues.append(
                        ContractValidationIssue(
                            field=f"evidence[{i}].target_ids[{j}]",
                            id=t.target_id,
                            code="joint_target_proof_forbidden",
                            message=(
                                f"kernel evidence {ev.id!r} must bind a concrete member, "
                                f"not joint target {t.target_id!r}"
                            ),
                        )
                    )

        if ev.kind == EvidenceKind.RELATION and len(ev_targets) == 1:
            pair = ev_targets[0]
            if pair.kind != TargetKind.DIFF_PAIR:
                issues.append(
                    ContractValidationIssue(
                        field=f"evidence[{i}].target_ids[0]",
                        id=pair.target_id,
                        code="invalid_relation_target",
                        message=(
                            f"relation evidence {ev.id!r} must target a diff_pair, "
                            f"got {pair.kind.value!r}"
                        ),
                    )
                )
            elif pair.base_id is None or pair.head_id is None:
                issues.append(
                    ContractValidationIssue(
                        field=f"evidence[{i}].target_ids[0]",
                        id=pair.target_id,
                        code="incomplete_diff_pair",
                        message=(
                            f"relation evidence {ev.id!r} requires diff_pair {pair.target_id!r} "
                            "to have both base_id and head_id"
                        ),
                    )
                )

        if ev.proof is not None:
            formal_target = targets_by_id.get(ev.proof.formal_target_id)
            if formal_target is None:
                issues.append(
                    ContractValidationIssue(
                        field=f"evidence[{i}].proof.formal_target_id",
                        id=ev.proof.formal_target_id,
                        code="dangling_formal_target",
                        message=(
                            f"proof on evidence {ev.id!r} references missing target "
                            f"{ev.proof.formal_target_id!r}"
                        ),
                    )
                )
            else:
                if formal_target.kind == TargetKind.JOINT:
                    issues.append(
                        ContractValidationIssue(
                            field=f"evidence[{i}].proof.formal_target_id",
                            id=formal_target.target_id,
                            code="joint_target_proof_forbidden",
                            message=(
                                f"proof on evidence {ev.id!r} cannot target joint target "
                                f"{formal_target.target_id!r}"
                            ),
                        )
                    )
                if ev.kind == EvidenceKind.KERNEL and formal_target.target_id not in ev.target_ids:
                    ev_snaps = {t.snapshot for t in ev_targets}
                    code = (
                        "cross_snapshot_proof"
                        if ev_snaps and formal_target.snapshot not in ev_snaps
                        else "proof_target_mismatch"
                    )
                    issues.append(
                        ContractValidationIssue(
                            field=f"evidence[{i}].proof.formal_target_id",
                            id=formal_target.target_id,
                            code=code,
                            message=(
                                f"kernel proof formal_target_id {formal_target.target_id!r} "
                                f"does not match evidence {ev.id!r} target_ids {ev.target_ids!r}"
                            ),
                        )
                    )
                if ev.kind == EvidenceKind.RELATION and formal_target.target_id != ev.target_ids[0]:
                    issues.append(
                        ContractValidationIssue(
                            field=f"evidence[{i}].proof.formal_target_id",
                            id=formal_target.target_id,
                            code="proof_target_mismatch",
                            message=(
                                f"relation proof formal_target_id {formal_target.target_id!r} "
                                f"must equal diff_pair target {ev.target_ids[0]!r}"
                            ),
                        )
                    )
                if ev.verification == VerificationStatus.VERIFIED and not formal_target.snapshot_complete:
                    issues.append(
                        ContractValidationIssue(
                            field=f"evidence[{i}].proof.formal_target_id",
                            id=formal_target.target_id,
                            code="incomplete_snapshot_proof",
                            message=(
                                f"cannot verify proof against incomplete snapshot on target "
                                f"{formal_target.target_id!r}"
                            ),
                        )
                    )

        if ev.verification == VerificationStatus.VERIFIED:
            if trust_mode == "imported":
                issues.append(
                    ContractValidationIssue(
                        field=f"evidence[{i}].verification",
                        id=ev.id,
                        code="untrusted_verified_import",
                        message=(
                            f"imported JSON cannot grant 'verified' status on evidence {ev.id!r}; "
                            "re-verify with the live verifier or downgrade before import"
                        ),
                    )
                )
            if check is not None:
                chk_idx = facts.checks.index(check)
                if check.status != CheckStatus.COMPLETED:
                    issues.append(ContractValidationIssue(
                        field=f"evidence[{i}].verification",
                        id=ev.id,
                        code="verified_check_not_completed",
                        message=f"verified evidence {ev.id!r} requires completed check {check.check_id!r} (got {check.status.value!r})",
                    ))
                if check.execution_source not in {ExecutionSource.LIVE, ExecutionSource.FALLBACK}:
                    issues.append(ContractValidationIssue(
                        field=f"checks[{chk_idx}].execution_source",
                        id=check.check_id,
                        code="verified_execution_source_forbidden",
                        message=f"verified evidence {ev.id!r} requires live or fallback execution on check {check.check_id!r}, got {check.execution_source.value!r}",
                    ))
                if check.attempts < 1:
                    issues.append(ContractValidationIssue(
                        field=f"checks[{chk_idx}].attempts",
                        id=check.check_id,
                        code="verified_check_zero_attempts",
                        message=f"verified evidence {ev.id!r} requires check {check.check_id!r} to have attempts >= 1",
                    ))
                if ev.kind == EvidenceKind.KERNEL and check.target_ids != ev.target_ids:
                    issues.append(ContractValidationIssue(
                        field=f"checks[{chk_idx}].target_ids",
                        id=check.check_id,
                        code="verified_check_target_mismatch",
                        message=f"verified kernel evidence {ev.id!r} target_ids {ev.target_ids!r} must match check {check.check_id!r} target_ids {check.target_ids!r}",
                    ))
            if ev.proof is not None and ev.proof.policy_digest != facts.provenance.proof_policy_digest:
                issues.append(ContractValidationIssue(
                    field=f"evidence[{i}].proof.policy_digest",
                    id=ev.id,
                    code="proof_policy_digest_mismatch",
                    message=f"proof.policy_digest on evidence {ev.id!r} does not match provenance.proof_policy_digest",
                ))
            if facts.provenance.retention == RetentionPolicy.REPLAY_ALLOWED and (
                ev.artifact_ref is None or ev.artifact_digest is None
            ):
                issues.append(ContractValidationIssue(
                    field=f"evidence[{i}].artifact_ref",
                    id=ev.id,
                    code="missing_proof_artifact",
                    message=f"verified evidence {ev.id!r} requires artifact_ref and artifact_digest when retention is 'replay_allowed'",
                ))
            if ev.kind == EvidenceKind.RELATION and ev.proof is not None:
                key = (ev.target_ids[0], ev.proof.environment_digest)
                verified_rel_index.setdefault(key, set()).add((ev.claim.kind, ev.claim.direction))

    for (pair_id, env_digest), claims in verified_rel_index.items():
        has_fwd = (ClaimKind.IMPLICATION, ClaimDirection.HEAD_TO_BASE) in claims
        has_bwd = (ClaimKind.IMPLICATION, ClaimDirection.BASE_TO_HEAD) in claims
        has_sep = (ClaimKind.SEPARATION, ClaimDirection.NONE) in claims
        if has_fwd and has_bwd and has_sep:
            issues.append(
                ContractValidationIssue(
                    field="evidence",
                    id=pair_id,
                    code="evidence_conflict",
                    message=(
                        f"diff_pair {pair_id!r} has both verified bidirectional implication "
                        f"and verified separation under environment {env_digest}"
                    ),
                )
            )

    # 5. Findings references, scope subset, layer match, and LSG301 admission
    for i, finding in enumerate(facts.findings):
        check = checks_by_id.get(finding.check_id)
        if check is None:
            issues.append(
                ContractValidationIssue(
                    field=f"findings[{i}].check_id",
                    id=finding.check_id,
                    code="dangling_check",
                    message=f"finding {finding.finding_id!r} references missing check {finding.check_id!r}",
                )
            )
        else:
            if finding.layer != check.layer:
                issues.append(
                    ContractValidationIssue(
                        field=f"findings[{i}].layer",
                        id=finding.finding_id,
                        code="layer_mismatch",
                        message=(
                            f"finding {finding.finding_id!r} layer {finding.layer.value!r} "
                            f"does not match check {check.check_id!r} layer {check.layer.value!r}"
                        ),
                    )
                )
            check_targets = set(check.target_ids)
            for j, tid in enumerate(finding.target_ids):
                if tid not in check_targets:
                    issues.append(
                        ContractValidationIssue(
                            field=f"findings[{i}].target_ids[{j}]",
                            id=tid,
                            code="target_scope_violation",
                            message=(
                                f"finding {finding.finding_id!r} target {tid!r} is not within "
                                f"check {check.check_id!r} scope"
                            ),
                        )
                    )

        for j, tid in enumerate(finding.target_ids):
            if tid not in targets_by_id:
                issues.append(
                    ContractValidationIssue(
                        field=f"findings[{i}].target_ids[{j}]",
                        id=tid,
                        code="dangling_target",
                        message=f"finding {finding.finding_id!r} references missing target {tid!r}",
                    )
                )

        supporting: list[Evidence] = []
        target_set = set(finding.target_ids)
        for j, eid in enumerate(finding.evidence_ids):
            ev = evidence_by_id.get(eid)
            if ev is None:
                issues.append(
                    ContractValidationIssue(
                        field=f"findings[{i}].evidence_ids[{j}]",
                        id=eid,
                        code="dangling_evidence",
                        message=f"finding {finding.finding_id!r} references missing evidence {eid!r}",
                    )
                )
            elif ev.claim.kind == finding.claim_kind and target_set.issubset(set(ev.target_ids)):
                supporting.append(ev)

        if not supporting:
            issues.append(
                ContractValidationIssue(
                    field=f"findings[{i}].evidence_ids",
                    id=finding.finding_id,
                    code="missing_supporting_evidence",
                    message=(
                        f"finding {finding.finding_id!r} lacks evidence supporting "
                        f"claim_kind {finding.claim_kind.value!r} for targets {finding.target_ids!r}"
                    ),
                )
            )
        if finding.rule_id == "LSG301":
            single_decl = (
                len(finding.target_ids) == 1
                and targets_by_id.get(finding.target_ids[0]) is not None
                and targets_by_id[finding.target_ids[0]].kind == TargetKind.DECLARATION
            )
            finding_check_exact = check is not None and check.target_ids == finding.target_ids
            valid_neg = (
                single_decl
                and finding_check_exact
                and any(
                    ev.kind == EvidenceKind.KERNEL
                    and ev.claim.kind == ClaimKind.NEGATION
                    and ev.verification == VerificationStatus.VERIFIED
                    and ev.target_ids == finding.target_ids
                    and ev.proof is not None
                    and ev.proof.formal_target_id == finding.target_ids[0]
                    and (ev_chk := checks_by_id.get(ev.check_id)) is not None
                    and ev_chk.status == CheckStatus.COMPLETED
                    and ev_chk.execution_source in {ExecutionSource.LIVE, ExecutionSource.FALLBACK}
                    and ev_chk.attempts >= 1
                    and ev_chk.target_ids == finding.target_ids
                    for ev in supporting
                )
            )
            if not valid_neg:
                issues.append(ContractValidationIssue(
                    field=f"findings[{i}].evidence_ids",
                    id=finding.finding_id,
                    code="lsg301_unverified_negation",
                    message=f"finding {finding.finding_id!r} (LSG301) requires verified kernel negation evidence, check, subject, and receipt all bound to the same single concrete declaration",
                ))
        if finding.claim_kind == ClaimKind.SEPARATION:
            valid_sep = any(
                ev.kind == EvidenceKind.RELATION
                and ev.claim.kind == ClaimKind.SEPARATION
                and ev.verification == VerificationStatus.VERIFIED
                and ev.target_ids == finding.target_ids
                for ev in supporting
            )
            if not valid_sep:
                issues.append(ContractValidationIssue(
                    field=f"findings[{i}].evidence_ids",
                    id=finding.finding_id,
                    code="separation_unverified",
                    message=f"finding {finding.finding_id!r} claiming 'separation' requires verified relation separation evidence bound to the same diff_pair",
                ))

    # 6. TargetResult references, target ownership, and completeness for audited targets
    for i, res in enumerate(facts.results):
        if res.target_id not in targets_by_id:
            issues.append(ContractValidationIssue(
                field=f"results[{i}].target_id", id=res.target_id, code="dangling_target",
                message=f"TargetResult references missing target {res.target_id!r}",
            ))
        for j, cid in enumerate(res.check_ids):
            chk = checks_by_id.get(cid)
            if chk is None:
                issues.append(ContractValidationIssue(
                    field=f"results[{i}].check_ids[{j}]", id=cid, code="dangling_check",
                    message=f"TargetResult {res.target_id!r} references missing check {cid!r}",
                ))
            elif res.target_id not in chk.target_ids:
                issues.append(ContractValidationIssue(
                    field=f"results[{i}].check_ids[{j}]", id=cid, code="result_check_target_mismatch",
                    message=f"TargetResult {res.target_id!r} lists check {cid!r}, whose target_ids are {chk.target_ids!r}",
                ))
        for j, fid in enumerate(res.finding_ids):
            fnd = findings_by_id.get(fid)
            if fnd is None:
                issues.append(ContractValidationIssue(
                    field=f"results[{i}].finding_ids[{j}]", id=fid, code="dangling_finding",
                    message=f"TargetResult {res.target_id!r} references missing finding {fid!r}",
                ))
            elif res.target_id not in fnd.target_ids:
                issues.append(ContractValidationIssue(
                    field=f"results[{i}].finding_ids[{j}]", id=fid, code="result_finding_target_mismatch",
                    message=f"TargetResult {res.target_id!r} lists finding {fid!r}, whose target_ids are {fnd.target_ids!r}",
                ))

    audited_target_ids: set[str] = set()
    for chk in facts.checks:
        audited_target_ids.update(tid for tid in chk.target_ids if tid in targets_by_id)
    for ev in facts.evidence:
        audited_target_ids.update(tid for tid in ev.target_ids if tid in targets_by_id)
    for fnd in facts.findings:
        audited_target_ids.update(tid for tid in fnd.target_ids if tid in targets_by_id)
    for req in facts.requested_targets:
        if req.status == TargetResolutionStatus.RESOLVED:
            audited_target_ids.update(mid for mid in req.matched_ids if mid in targets_by_id)

    for tid in sorted(audited_target_ids):
        if tid not in results_by_id:
            issues.append(ContractValidationIssue(
                field="results", id=tid, code="missing_target_result",
                message=f"audited target {tid!r} is missing a TargetResult entry",
            ))

    for chk in facts.checks:
        for tid in chk.target_ids:
            res = results_by_id.get(tid)
            if res is not None and chk.check_id not in res.check_ids:
                issues.append(ContractValidationIssue(
                    field="results", id=chk.check_id, code="missing_result_check",
                    message=f"check {chk.check_id!r} targets {tid!r}, but TargetResult.check_ids omits it",
                ))

    for fnd in facts.findings:
        for tid in fnd.target_ids:
            res = results_by_id.get(tid)
            if res is not None and fnd.finding_id not in res.finding_ids:
                issues.append(ContractValidationIssue(
                    field="results", id=fnd.finding_id, code="missing_result_finding",
                    message=f"finding {fnd.finding_id!r} targets {tid!r}, but TargetResult.finding_ids omits it",
                ))

    # 7. Diagnostic references
    for i, diag in enumerate(facts.errors):
        if diag.request_id is not None and diag.request_id not in req_by_id:
            issues.append(
                ContractValidationIssue(
                    field=f"errors[{i}].request_id",
                    id=diag.request_id,
                    code="dangling_request",
                    message=f"diagnostic {diag.code!r} references missing request {diag.request_id!r}",
                )
            )
        if diag.target_id is not None and diag.target_id not in targets_by_id:
            issues.append(
                ContractValidationIssue(
                    field=f"errors[{i}].target_id",
                    id=diag.target_id,
                    code="dangling_target",
                    message=f"diagnostic {diag.code!r} references missing target {diag.target_id!r}",
                )
            )
        if diag.check_id is not None and diag.check_id not in checks_by_id:
            issues.append(
                ContractValidationIssue(
                    field=f"errors[{i}].check_id",
                    id=diag.check_id,
                    code="dangling_check",
                    message=f"diagnostic {diag.code!r} references missing check {diag.check_id!r}",
                )
            )

    # 8. empty_reason and non-empty report consistency
    req_failures = [
        res
        for res in facts.requested_targets
        if res.status in {TargetResolutionStatus.MISSING, TargetResolutionStatus.AMBIGUOUS, TargetResolutionStatus.ERROR}
    ]
    if facts.empty_reason == EmptyReason.NO_CHANGES:
        if facts.findings or facts.results:
            issues.append(ContractValidationIssue(
                field="empty_reason", code="invalid_empty_reason",
                message="empty_reason 'no_changes' cannot coexist with findings or results",
            ))
        if req_failures or any(d.impact in {DiagnosticImpact.FATAL, DiagnosticImpact.INCOMPLETE} for d in facts.errors):
            issues.append(ContractValidationIssue(
                field="empty_reason", code="invalid_empty_reason",
                message="empty_reason 'no_changes' cannot coexist with fatal/incomplete diagnostics or unresolved requests",
            ))
        has_diff_context = facts.provenance.git_base is not None or any(
            t.kind == TargetKind.DIFF_PAIR for t in facts.targets
        )
        if not has_diff_context:
            issues.append(ContractValidationIssue(
                field="empty_reason", code="invalid_empty_reason",
                message="empty_reason 'no_changes' requires valid diff provenance or diff_pair target",
            ))
    elif facts.empty_reason == EmptyReason.ALLOWED_EMPTY:
        if facts.findings or facts.results:
            issues.append(ContractValidationIssue(
                field="empty_reason", code="invalid_empty_reason",
                message="empty_reason 'allowed_empty' cannot coexist with findings or results",
            ))
        if req_failures:
            issues.append(ContractValidationIssue(
                field="empty_reason", code="invalid_empty_reason",
                message="empty_reason 'allowed_empty' is invalid when explicit requests failed resolution",
            ))
    else:
        has_fatal_diag = any(d.impact == DiagnosticImpact.FATAL for d in facts.errors)
        all_requests_failed = (
            bool(facts.requested_targets)
            and bool(req_failures)
            and not any(res.status == TargetResolutionStatus.RESOLVED for res in facts.requested_targets)
        )
        is_trivially_empty = (
            not facts.targets
            and not facts.checks
            and not facts.evidence
            and not facts.findings
            and not facts.results
            and not has_fatal_diag
            and not all_requests_failed
        )
        if is_trivially_empty:
            issues.append(ContractValidationIssue(
                field="empty_reason", code="invalid_empty_report",
                message="empty report with no targets, checks, results, or fatal/resolution errors requires an explicit empty_reason",
            ))

    return issues


def derive_completeness(facts: AuditFacts) -> CompletenessStatus:
    """Derive run-level completeness from immutable audit facts.

    Priority order: fatal > incomplete > no_changes > complete.
    """
    if any(diag.impact == DiagnosticImpact.FATAL for diag in facts.errors):
        return CompletenessStatus.FATAL
    if (
        facts.requested_targets
        and any(
            res.status
            in {
                TargetResolutionStatus.MISSING,
                TargetResolutionStatus.AMBIGUOUS,
                TargetResolutionStatus.ERROR,
            }
            for res in facts.requested_targets
        )
        and not any(res.status == TargetResolutionStatus.RESOLVED for res in facts.requested_targets)
    ):
        return CompletenessStatus.FATAL
    if any(diag.impact == DiagnosticImpact.INCOMPLETE for diag in facts.errors):
        return CompletenessStatus.INCOMPLETE
    if any(
        res.status in {TargetResolutionStatus.MISSING, TargetResolutionStatus.AMBIGUOUS, TargetResolutionStatus.ERROR}
        for res in facts.requested_targets
    ):
        return CompletenessStatus.INCOMPLETE
    if any(check.required and check.status in {CheckStatus.INCOMPLETE, CheckStatus.ERROR} for check in facts.checks):
        return CompletenessStatus.INCOMPLETE
    if facts.empty_reason == EmptyReason.NO_CHANGES:
        return CompletenessStatus.NO_CHANGES
    return CompletenessStatus.COMPLETE


def derive_alignment(facts: AuditFacts) -> AlignmentStatus:
    """Aggregate model alignment opinions across requested target results."""
    opinions = [res.alignment for res in facts.results if res.alignment != AlignmentStatus.NOT_REQUESTED]
    if not opinions:
        return AlignmentStatus.NOT_REQUESTED
    return opinions[0] if len(set(opinions)) == 1 else AlignmentStatus.MIXED


def compute_threshold_hit(
    fail_on: Severity | Literal["none"],
    max_severity: Severity | None,
) -> bool:
    """Return True iff ``max_severity`` meets or exceeds the active ``fail_on`` threshold."""
    return fail_on != "none" and max_severity is not None and max_severity.rank() >= fail_on.rank()


def should_block_incomplete(policy: Policy) -> bool:
    """Return True iff incomplete runs should exit with code 3 under ``policy``."""
    return policy.on_incomplete == OnIncompletePolicy.FAIL or (
        policy.on_incomplete == OnIncompletePolicy.AUTO and policy.fail_on != "none"
    )


def compute_exit_code(
    completeness: CompletenessStatus,
    threshold_hit: bool,
    policy: Policy,
) -> Literal[0, 1, 2, 3]:
    """Compute the single run-level exit code: fatal(2) > threshold(1) > incomplete(3) > clean(0)."""
    if completeness == CompletenessStatus.FATAL:
        return 2
    if threshold_hit:
        return 1
    if completeness == CompletenessStatus.INCOMPLETE and should_block_incomplete(policy):
        return 3
    return 0


def recompute_decision_from_dispositions(
    facts: AuditFacts,
    policy: Policy,
    dispositions: Sequence[Disposition],
) -> Decision:
    """Build a consistent :class:`Decision` from facts, policy, and finalized dispositions."""
    disp_list = list(dispositions)
    effective_findings = [
        d.finding_id
        for d in disp_list
        if d.action in {DispositionAction.KEEP, DispositionAction.DENY_SUPPRESSION}
    ]
    eff_set = set(effective_findings)
    eff_sevs = [
        d.effective_severity
        for d in disp_list
        if d.finding_id in eff_set and d.effective_severity is not None
    ]
    max_severity = max(eff_sevs, key=lambda s: s.rank()) if eff_sevs else None
    completeness = derive_completeness(facts)
    alignment = derive_alignment(facts)
    threshold_hit = compute_threshold_hit(policy.fail_on, max_severity)
    exit_code = compute_exit_code(completeness, threshold_hit, policy)
    return Decision(
        completeness=completeness,
        alignment=alignment,
        dispositions=disp_list,
        effective_findings=effective_findings,
        max_severity=max_severity,
        threshold_hit=threshold_hit,
        exit_code=exit_code,
    )


_derive_expected_completeness = derive_completeness
_derive_expected_alignment = derive_alignment


def validate_audit_report_v2(
    report: AuditReportV2,
    *,
    trust_mode: Literal["live_verifier", "imported"] = "live_verifier",
) -> list[ContractValidationIssue]:
    """Validate all facts invariants plus Policy/Decision consistency."""
    issues = validate_audit_facts(report, trust_mode=trust_mode)
    findings_by_id = {f.finding_id: f for f in report.findings}
    decision = report.decision
    policy = report.policy

    # Check dispositions cover every finding exactly once
    disp_by_id: dict[str, Disposition] = {}
    for i, disp in enumerate(decision.dispositions):
        if disp.finding_id not in findings_by_id:
            issues.append(
                ContractValidationIssue(
                    field=f"decision.dispositions[{i}].finding_id",
                    id=disp.finding_id,
                    code="dangling_finding",
                    message=f"disposition references missing finding {disp.finding_id!r}",
                )
            )
            continue
        if disp.finding_id in disp_by_id:
            issues.append(
                ContractValidationIssue(
                    field=f"decision.dispositions[{i}].finding_id",
                    id=disp.finding_id,
                    code="duplicate_disposition",
                    message=f"duplicate disposition for finding {disp.finding_id!r}",
                )
            )
            continue
        disp_by_id[disp.finding_id] = disp

        finding = findings_by_id[disp.finding_id]
        if (
            disp.action in {DispositionAction.KEEP, DispositionAction.DENY_SUPPRESSION}
            and disp.effective_severity != finding.severity
        ):
            issues.append(
                ContractValidationIssue(
                    field=f"decision.dispositions[{i}].effective_severity",
                    id=disp.finding_id,
                    code="severity_mutation",
                    message=(
                        f"effective_severity {disp.effective_severity!r} must preserve original "
                        f"finding severity {finding.severity.value!r}"
                    ),
                )
            )

    for fid in findings_by_id:
        if fid not in disp_by_id:
            issues.append(
                ContractValidationIssue(
                    field="decision.dispositions",
                    id=fid,
                    code="missing_disposition",
                    message=f"missing disposition for finding {fid!r}",
                )
            )

    for i, disp in enumerate(decision.dispositions):
        if disp.action == DispositionAction.DUPLICATE and disp.canonical_id is not None:
            canon = disp_by_id.get(disp.canonical_id)
            if canon is None:
                issues.append(
                    ContractValidationIssue(
                        field=f"decision.dispositions[{i}].canonical_id",
                        id=disp.canonical_id,
                        code="dangling_finding",
                        message=f"duplicate disposition references missing canonical_id {disp.canonical_id!r}",
                    )
                )
            elif canon.action == DispositionAction.DUPLICATE:
                issues.append(
                    ContractValidationIssue(
                        field=f"decision.dispositions[{i}].canonical_id",
                        id=disp.canonical_id,
                        code="chained_duplicate",
                        message=f"duplicate canonical_id {disp.canonical_id!r} must not itself be duplicate",
                    )
                )

    expected_effective = [
        d.finding_id
        for d in decision.dispositions
        if d.action in {DispositionAction.KEEP, DispositionAction.DENY_SUPPRESSION}
        and d.finding_id in findings_by_id
    ]
    if decision.effective_findings != expected_effective:
        issues.append(
            ContractValidationIssue(
                field="decision.effective_findings",
                code="decision_inconsistent",
                message=(
                    f"effective_findings {decision.effective_findings!r} does not match "
                    f"keep/deny_suppression dispositions {expected_effective!r}"
                ),
            )
        )

    eff_sevs = [
        disp_by_id[fid].effective_severity
        for fid in decision.effective_findings
        if fid in disp_by_id and disp_by_id[fid].effective_severity is not None
    ]
    expected_max = max(eff_sevs, key=lambda s: s.rank()) if eff_sevs else None
    if decision.max_severity != expected_max:
        issues.append(
            ContractValidationIssue(
                field="decision.max_severity",
                code="decision_inconsistent",
                message=(
                    f"max_severity {decision.max_severity!r} does not match "
                    f"computed max {expected_max!r}"
                ),
            )
        )

    if report.empty_reason == EmptyReason.ALLOWED_EMPTY and not policy.allow_empty:
        issues.append(ContractValidationIssue(
            field="empty_reason", code="invalid_empty_reason",
            message="empty_reason 'allowed_empty' requires policy.allow_empty=True",
        ))

    expected_alignment = _derive_expected_alignment(report)
    if decision.alignment != expected_alignment:
        issues.append(ContractValidationIssue(
            field="decision.alignment", code="decision_inconsistent",
            message=f"alignment {decision.alignment.value!r} does not match aggregated target alignment {expected_alignment.value!r}",
        ))

    expected_completeness = _derive_expected_completeness(report)
    if decision.completeness != expected_completeness:
        issues.append(
            ContractValidationIssue(
                field="decision.completeness",
                code="decision_inconsistent",
                message=(
                    f"completeness {decision.completeness.value!r} does not match "
                    f"facts completeness {expected_completeness.value!r}"
                ),
            )
        )

    expected_hit = compute_threshold_hit(policy.fail_on, expected_max)
    if decision.threshold_hit != expected_hit:
        issues.append(
            ContractValidationIssue(
                field="decision.threshold_hit",
                code="decision_inconsistent",
                message=(
                    f"threshold_hit {decision.threshold_hit!r} does not match "
                    f"expected {expected_hit!r}"
                ),
            )
        )

    expected_exit = compute_exit_code(expected_completeness, expected_hit, policy)

    if decision.exit_code != expected_exit:
        issues.append(
            ContractValidationIssue(
                field="decision.exit_code",
                code="decision_inconsistent",
                message=(
                    f"exit_code {decision.exit_code} does not match "
                    f"expected exit_code {expected_exit}"
                ),
            )
        )

    return issues


def assert_valid_audit_facts(
    facts: AuditFacts,
    *,
    trust_mode: Literal["live_verifier", "imported"] = "live_verifier",
) -> AuditFacts:
    """Validate :class:`AuditFacts` and raise :class:`ContractValidationError` on failure."""
    issues = validate_audit_facts(facts, trust_mode=trust_mode)
    if issues:
        raise ContractValidationError(issues)
    return facts


def assert_valid_audit_report_v2(
    report: AuditReportV2,
    *,
    trust_mode: Literal["live_verifier", "imported"] = "live_verifier",
) -> AuditReportV2:
    """Validate :class:`AuditReportV2` and raise :class:`ContractValidationError` on failure."""
    issues = validate_audit_report_v2(report, trust_mode=trust_mode)
    if issues:
        raise ContractValidationError(issues)
    return report


_DETAIL_MODELS_BY_KIND: dict[str, type[_ContractModel]] = {
    EvidenceKind.OBSERVATION.value: ObservationDetail,
    EvidenceKind.RULE.value: ObservationDetail,
    EvidenceKind.KERNEL.value: ProofDetail,
    EvidenceKind.RELATION.value: ProofDetail,
    EvidenceKind.NUMERIC.value: NumericDetail,
    EvidenceKind.MODEL.value: ModelDetail,
    EvidenceKind.EXTERNAL.value: ExternalDetail,
}


def _check_required_keys(
    raw: Any,
    model_cls: type[BaseModel],
    path: str,
    issues: list[ContractValidationIssue],
) -> None:
    if not isinstance(raw, Mapping):
        return
    for field_name in model_cls.model_fields:
        if field_name not in raw:
            issues.append(
                ContractValidationIssue(
                    field=f"{path}.{field_name}" if path else field_name,
                    code="missing_required_field",
                    message=f"missing required key {field_name!r}",
                )
            )


def _check_wire_object(
    raw: Mapping[str, Any],
    key: str,
    model_cls: type[BaseModel],
    path: str,
    issues: list[ContractValidationIssue],
) -> Mapping[str, Any] | None:
    if key not in raw:
        return None
    value = raw[key]
    if value is None:
        return None
    if not isinstance(value, Mapping):
        issues.append(
            ContractValidationIssue(
                field=path,
                code="invalid_type",
                message=f"expected JSON object for {path}, got {type(value).__name__}",
            )
        )
        return None
    _check_required_keys(value, model_cls, path, issues)
    return value


def _iter_wire_list(
    raw: Mapping[str, Any],
    key: str,
    path: str,
    issues: list[ContractValidationIssue],
) -> list[tuple[int, Any]]:
    if key not in raw:
        return []
    value = raw[key]
    if not isinstance(value, list):
        issues.append(
            ContractValidationIssue(
                field=path,
                code="invalid_type",
                message=f"expected JSON array for {path}, got {type(value).__name__}",
            )
        )
        return []
    return list(enumerate(value))


def _check_wire_list_item(
    item: Any,
    model_cls: type[BaseModel],
    path: str,
    issues: list[ContractValidationIssue],
) -> Mapping[str, Any] | None:
    if not isinstance(item, Mapping):
        issues.append(
            ContractValidationIssue(
                field=path,
                code="invalid_type",
                message=f"expected JSON object for {path}, got {type(item).__name__}",
            )
        )
        return None
    _check_required_keys(item, model_cls, path, issues)
    return item


def _check_wire_required_keys(raw: Mapping[str, Any]) -> list[ContractValidationIssue]:
    issues: list[ContractValidationIssue] = []
    _check_required_keys(raw, AuditReportV2, "", issues)

    _check_wire_object(raw, "provenance", Provenance, "provenance", issues)
    policy_raw = _check_wire_object(raw, "policy", Policy, "policy", issues)
    if policy_raw is not None:
        for i, sup in _iter_wire_list(policy_raw, "suppressions", "policy.suppressions", issues):
            _check_wire_list_item(sup, Suppression, f"policy.suppressions[{i}]", issues)

    decision_raw = _check_wire_object(raw, "decision", Decision, "decision", issues)
    if decision_raw is not None:
        for i, disp in _iter_wire_list(decision_raw, "dispositions", "decision.dispositions", issues):
            _check_wire_list_item(disp, Disposition, f"decision.dispositions[{i}]", issues)

    for i, item in _iter_wire_list(raw, "requested_targets", "requested_targets", issues):
        _check_wire_list_item(item, TargetResolution, f"requested_targets[{i}]", issues)
    for i, item in _iter_wire_list(raw, "targets", "targets", issues):
        obj = _check_wire_list_item(item, TargetRef, f"targets[{i}]", issues)
        if obj is not None:
            _check_wire_object(
                obj, "anonymous_anchor", AnonymousAnchor, f"targets[{i}].anonymous_anchor", issues
            )
    for i, item in _iter_wire_list(raw, "checks", "checks", issues):
        obj = _check_wire_list_item(item, CheckRun, f"checks[{i}]", issues)
        if obj is not None:
            _check_wire_object(obj, "usage", Usage, f"checks[{i}].usage", issues)
    for i, item in _iter_wire_list(raw, "evidence", "evidence", issues):
        obj = _check_wire_list_item(item, Evidence, f"evidence[{i}]", issues)
        if obj is not None:
            _check_wire_object(obj, "claim", Claim, f"evidence[{i}].claim", issues)
            _check_wire_object(obj, "proof", ProofReceipt, f"evidence[{i}].proof", issues)
            detail_cls = _DETAIL_MODELS_BY_KIND.get(str(obj.get("kind")))
            if detail_cls is not None:
                _check_wire_object(obj, "detail", detail_cls, f"evidence[{i}].detail", issues)
    for i, item in _iter_wire_list(raw, "findings", "findings", issues):
        obj = _check_wire_list_item(item, FindingV2, f"findings[{i}]", issues)
        if obj is not None:
            _check_wire_object(obj, "location", Location, f"findings[{i}].location", issues)
    for i, item in _iter_wire_list(raw, "results", "results", issues):
        _check_wire_list_item(item, TargetResult, f"results[{i}]", issues)
    for i, item in _iter_wire_list(raw, "errors", "errors", issues):
        _check_wire_list_item(item, Diagnostic, f"errors[{i}]", issues)
    for i, item in _iter_wire_list(raw, "excluded_constants", "excluded_constants", issues):
        _check_wire_list_item(item, ExcludedConstIR, f"excluded_constants[{i}]", issues)
    return issues


def dump_audit_report_v2(report: AuditReportV2, *, indent: int | None = 2) -> str:
    """Serialize an :class:`AuditReportV2` to UTF-8 JSON keeping all nullable keys explicit."""
    payload = report.model_dump(mode="json")
    return json.dumps(payload, indent=indent, ensure_ascii=False, allow_nan=False)


def parse_audit_report_v2(
    raw: str | bytes | Mapping[str, Any],
    *,
    trust_mode: Literal["live_verifier", "imported"] = "imported",
    require_all_nullable_keys: bool = True,
) -> AuditReportV2:
    """Strictly parse and validate a Protocol 2.0 audit report.

    Defaults to ``trust_mode="imported"`` so untrusted JSON cannot grant ``verified`` status.
    Pass ``trust_mode="live_verifier"`` only when validating output produced by the current
    process's trusted verifier.
    """
    if isinstance(raw, (str, bytes)):
        data = parse_json_no_duplicates(raw)
    elif isinstance(raw, Mapping):
        data = dict(raw)
    else:
        raise ContractValidationError(
            [
                ContractValidationIssue(
                    field="$",
                    code="invalid_type",
                    message=f"AuditReportV2 must be a JSON object, got {type(raw).__name__}",
                )
            ]
        )

    if not isinstance(data, Mapping):
        raise ContractValidationError(
            [
                ContractValidationIssue(
                    field="$",
                    code="invalid_type",
                    message=f"AuditReportV2 must be a JSON object, got {type(data).__name__}",
                )
            ]
        )

    if require_all_nullable_keys:
        wire_issues = _check_wire_required_keys(data)
        if wire_issues:
            raise ContractValidationError(wire_issues)

    try:
        report = AuditReportV2.model_validate(data)
    except ValidationError as exc:
        issues = [
            ContractValidationIssue(
                field=".".join(str(part) for part in err["loc"]) if err["loc"] else "$",
                code=err["type"],
                message=err["msg"],
            )
            for err in exc.errors()
        ]
        raise ContractValidationError(issues) from exc
    except Exception as exc:
        if isinstance(exc, ContractValidationError):
            raise
        raise ContractValidationError(
            [
                ContractValidationIssue(
                    field="$",
                    code="schema_validation_failed",
                    message=str(exc),
                )
            ]
        ) from exc

    assert_valid_audit_report_v2(report, trust_mode=trust_mode)
    return report


def strip_live_certifications(report: AuditReportV2) -> AuditReportV2:
    """Project a report into a self-consistent historical view with no live ``verified`` claims.

    Downgrades every ``verified`` evidence record to ``unknown``, records a ``legacy_unverified``
    incomplete diagnostic for each stripped item, drops ``LSG301`` and ``separation`` findings
    that lose their verified proof backing, updates ``TargetResult.finding_ids`` and
    ``Decision`` dispositions (promoting any ``duplicate`` whose canonical finding was dropped),
    and recomputes ``Decision`` before validating under ``trust_mode="imported"``.
    """
    stripped_ids: list[str] = []
    updated_evidence: list[Evidence] = []
    for ev in report.evidence:
        if ev.verification == VerificationStatus.VERIFIED:
            stripped_ids.append(ev.id)
            updated_evidence.append(ev.model_copy(update={"verification": VerificationStatus.UNKNOWN}))
        else:
            updated_evidence.append(ev)

    if not stripped_ids:
        assert_valid_audit_report_v2(report, trust_mode="imported")
        return report

    targets_by_id = {t.target_id: t for t in report.targets}
    checks_by_id = {c.check_id: c for c in report.checks}
    ev_by_id = {ev.id: ev for ev in updated_evidence}

    added_diags = [
        Diagnostic(
            code="legacy_unverified",
            message=f"live certification stripped for imported evidence {ev_id!r}",
            impact=DiagnosticImpact.INCOMPLETE,
            target_id=(
                ev_by_id[ev_id].target_ids[0]
                if len(ev_by_id[ev_id].target_ids) == 1
                and ev_by_id[ev_id].target_ids[0] in targets_by_id
                else None
            ),
            check_id=ev_by_id[ev_id].check_id if ev_by_id[ev_id].check_id in checks_by_id else None,
        )
        for ev_id in stripped_ids
    ]

    kept_findings: list[FindingV2] = []
    dropped_finding_ids: set[str] = set()
    for fnd in report.findings:
        supports = [ev_by_id[eid] for eid in fnd.evidence_ids if eid in ev_by_id]
        needs_drop = False
        if fnd.rule_id == "LSG301":
            has_verified_neg = any(
                ev.kind == EvidenceKind.KERNEL
                and ev.claim.kind == ClaimKind.NEGATION
                and ev.verification == VerificationStatus.VERIFIED
                for ev in supports
            )
            needs_drop = not has_verified_neg
        elif fnd.claim_kind == ClaimKind.SEPARATION:
            has_verified_sep = any(
                ev.kind == EvidenceKind.RELATION
                and ev.claim.kind == ClaimKind.SEPARATION
                and ev.verification == VerificationStatus.VERIFIED
                for ev in supports
            )
            needs_drop = not has_verified_sep
        if needs_drop:
            dropped_finding_ids.add(fnd.finding_id)
        else:
            kept_findings.append(fnd)

    kept_findings_by_id = {f.finding_id: f for f in kept_findings}
    updated_results = [
        res.model_copy(
            update={"finding_ids": [fid for fid in res.finding_ids if fid not in dropped_finding_ids]}
        )
        for res in report.results
    ]

    updated_dispositions: list[Disposition] = []
    for disp in report.decision.dispositions:
        if disp.finding_id in dropped_finding_ids:
            continue
        if disp.action == DispositionAction.DUPLICATE and disp.canonical_id in dropped_finding_ids:
            fnd = kept_findings_by_id[disp.finding_id]
            updated_dispositions.append(
                Disposition(
                    finding_id=disp.finding_id,
                    action=DispositionAction.KEEP,
                    reason=(
                        f"promoted from duplicate after canonical finding "
                        f"{disp.canonical_id!r} was stripped"
                    ),
                    canonical_id=None,
                    effective_severity=fnd.severity,
                )
            )
        else:
            updated_dispositions.append(disp)

    intermediate = report.model_copy(
        update={
            "evidence": updated_evidence,
            "findings": kept_findings,
            "results": updated_results,
            "errors": [*report.errors, *added_diags],
        }
    )
    decision = recompute_decision_from_dispositions(intermediate, report.policy, updated_dispositions)
    projected = intermediate.model_copy(update={"decision": decision})
    assert_valid_audit_report_v2(projected, trust_mode="imported")
    return projected


def validate_and_freeze(
    plan: Sequence[CheckSpec],
    batches: Sequence[CheckBatch],
    resolutions: Sequence[TargetResolution],
    *,
    run_id: str,
    provenance: Provenance,
    targets: Sequence[TargetRef],
    results: Sequence[TargetResult] = (),
    errors: Sequence[Diagnostic] = (),
    excluded_constants: Sequence[ExcludedConstIR] = (),
    skipped_unchanged_decls: int = 0,
    external_gate_notes: Sequence[str] = (),
    empty_reason: EmptyReason | None = None,
    trust_mode: Literal["live_verifier", "imported"] = "live_verifier",
) -> AuditFacts:
    """Reconcile planned checks with returned batches, fill missing terminals, and freeze facts.

    Enforces invariant #3 (every planned check has exactly one terminal state; unplanned checks
    are rejected) and validates all cross-entity invariants before returning canonical
    :class:`AuditFacts`.
    """
    issues: list[ContractValidationIssue] = []
    plan_by_id: dict[str, CheckSpec] = {}
    for idx, spec in enumerate(plan):
        if spec.check_id in plan_by_id:
            issues.append(
                ContractValidationIssue(
                    field=f"plan[{idx}].check_id",
                    id=spec.check_id,
                    code="duplicate_id",
                    message=f"duplicate planned check_id {spec.check_id!r}",
                )
            )
        else:
            plan_by_id[spec.check_id] = spec

    checks_by_id: dict[str, CheckRun] = {}
    all_evidence: list[Evidence] = []
    all_findings: list[FindingV2] = []
    all_errors: list[Diagnostic] = list(errors)

    for b_idx, batch in enumerate(batches):
        for c_idx, chk in enumerate(batch.checks):
            if chk.check_id not in plan_by_id:
                issues.append(
                    ContractValidationIssue(
                        field=f"batches[{b_idx}].checks[{c_idx}].check_id",
                        id=chk.check_id,
                        code="unplanned_check",
                        message=f"check {chk.check_id!r} was not registered in the execution plan",
                    )
                )
                continue
            spec = plan_by_id[chk.check_id]
            if chk.check_id in checks_by_id:
                issues.append(
                    ContractValidationIssue(
                        field=f"batches[{b_idx}].checks[{c_idx}].check_id",
                        id=chk.check_id,
                        code="duplicate_id",
                        message=f"duplicate terminal CheckRun for check_id {chk.check_id!r}",
                    )
                )
                continue
            if chk.required != spec.required:
                issues.append(
                    ContractValidationIssue(
                        field=f"batches[{b_idx}].checks[{c_idx}].required",
                        id=chk.check_id,
                        code="plan_mismatch",
                        message=(
                            f"check {chk.check_id!r} required={chk.required} does not match "
                            f"planned required={spec.required}"
                        ),
                    )
                )
            if chk.layer != spec.layer:
                issues.append(
                    ContractValidationIssue(
                        field=f"batches[{b_idx}].checks[{c_idx}].layer",
                        id=chk.check_id,
                        code="plan_mismatch",
                        message=(
                            f"check {chk.check_id!r} layer={chk.layer.value!r} does not match "
                            f"planned layer={spec.layer.value!r}"
                        ),
                    )
                )
            if chk.check_kind != spec.check_kind:
                issues.append(
                    ContractValidationIssue(
                        field=f"batches[{b_idx}].checks[{c_idx}].check_kind",
                        id=chk.check_id,
                        code="plan_mismatch",
                        message=(
                            f"check {chk.check_id!r} check_kind={chk.check_kind!r} does not match "
                            f"planned check_kind={spec.check_kind!r}"
                        ),
                    )
                )
            if len(chk.target_ids) != len(set(chk.target_ids)):
                issues.append(
                    ContractValidationIssue(
                        field=f"batches[{b_idx}].checks[{c_idx}].target_ids",
                        id=chk.check_id,
                        code="duplicate_id",
                        message=(
                            f"check {chk.check_id!r} target_ids contains duplicate entries: "
                            f"{chk.target_ids}"
                        ),
                    )
                )
            actual_tids = set(chk.target_ids)
            planned_tids = set(spec.target_ids)
            if actual_tids != planned_tids:
                missing_tids = sorted(planned_tids - actual_tids)
                extra_tids = sorted(actual_tids - planned_tids)
                issues.append(
                    ContractValidationIssue(
                        field=f"batches[{b_idx}].checks[{c_idx}].target_ids",
                        id=chk.check_id,
                        code="plan_mismatch",
                        message=(
                            f"check {chk.check_id!r} target_ids={sorted(actual_tids)} does not match "
                            f"planned target_ids={sorted(planned_tids)} "
                            f"(missing={missing_tids}, extra={extra_tids})"
                        ),
                    )
                )
            checks_by_id[chk.check_id] = chk
        all_evidence.extend(batch.evidence)
        all_findings.extend(batch.findings)
        all_errors.extend(batch.errors)

    if issues:
        raise ContractValidationError(issues)

    # Synthesize missing terminal CheckRun records for planned items that returned no result.
    for cid in sorted(plan_by_id):
        if cid in checks_by_id:
            continue
        spec = plan_by_id[cid]
        label = "required" if spec.required else "optional"
        reason = f"{label} check {spec.check_id!r} ({spec.check_kind}) returned no result"
        checks_by_id[cid] = CheckRun(
            check_id=spec.check_id,
            check_kind=spec.check_kind,
            target_ids=list(spec.target_ids),
            layer=spec.layer,
            required=spec.required,
            status=CheckStatus.INCOMPLETE,
            execution_source=ExecutionSource.NONE,
            reason_code="missing_result",
            reasons=[reason],
            elapsed_ms=0,
            attempts=0,
        )
        all_errors.append(
            Diagnostic(
                code="missing_result" if spec.required else "optional_missing_result",
                message=reason,
                impact=DiagnosticImpact.INCOMPLETE if spec.required else DiagnosticImpact.NOTICE,
                check_id=spec.check_id,
                target_id=spec.target_ids[0] if len(spec.target_ids) == 1 else None,
            )
        )

    # Canonical deterministic ordering for checks, evidence, findings, targets, and results.
    sorted_targets = sorted(targets, key=lambda t: t.target_id)
    sorted_checks = [checks_by_id[cid] for cid in sorted(checks_by_id)]
    sorted_evidence = sorted(all_evidence, key=lambda e: e.id)
    sorted_findings = sorted(all_findings, key=lambda f: f.finding_id)

    # Reconcile TargetResult entries so every audited target owns its checks and findings.
    target_ids_known = {t.target_id for t in sorted_targets}
    results_map: dict[str, TargetResult] = {}
    for res in results:
        results_map[res.target_id] = res.model_copy(
            update={"check_ids": list(res.check_ids), "finding_ids": list(res.finding_ids)}
        )

    audited_target_ids: set[str] = set()
    for chk in sorted_checks:
        for tid in chk.target_ids:
            if tid in target_ids_known:
                audited_target_ids.add(tid)
    for ev in sorted_evidence:
        for tid in ev.target_ids:
            if tid in target_ids_known:
                audited_target_ids.add(tid)
    for fnd in sorted_findings:
        for tid in fnd.target_ids:
            if tid in target_ids_known:
                audited_target_ids.add(tid)
    for req in resolutions:
        if req.status == TargetResolutionStatus.RESOLVED:
            for mid in req.matched_ids:
                if mid in target_ids_known:
                    audited_target_ids.add(mid)

    check_ids_by_target: dict[str, list[str]] = {tid: [] for tid in audited_target_ids}
    for chk in sorted_checks:
        for tid in chk.target_ids:
            if tid in check_ids_by_target:
                check_ids_by_target[tid].append(chk.check_id)

    finding_ids_by_target: dict[str, list[str]] = {tid: [] for tid in audited_target_ids}
    for fnd in sorted_findings:
        for tid in fnd.target_ids:
            if tid in finding_ids_by_target:
                finding_ids_by_target[tid].append(fnd.finding_id)

    for tid in sorted(audited_target_ids):
        existing = results_map.get(tid)
        merged_cids = sorted(set((existing.check_ids if existing else []) + check_ids_by_target[tid]))
        merged_fids = sorted(set((existing.finding_ids if existing else []) + finding_ids_by_target[tid]))
        if existing is None:
            results_map[tid] = TargetResult(
                target_id=tid,
                check_ids=merged_cids,
                finding_ids=merged_fids,
                alignment=AlignmentStatus.NOT_REQUESTED,
            )
        else:
            results_map[tid] = existing.model_copy(
                update={"check_ids": merged_cids, "finding_ids": merged_fids}
            )

    sorted_results = [results_map[tid] for tid in sorted(results_map)]

    def _diag_sort_key(d: Diagnostic) -> tuple[str, str, str, str, str, str]:
        return (
            d.code,
            d.impact.value,
            d.request_id or "",
            d.target_id or "",
            d.check_id or "",
            d.message,
        )

    facts = AuditFacts(
        run_id=run_id,
        provenance=provenance,
        requested_targets=list(resolutions),
        targets=sorted_targets,
        checks=sorted_checks,
        evidence=sorted_evidence,
        findings=sorted_findings,
        results=sorted_results,
        errors=sorted(all_errors, key=_diag_sort_key),
        excluded_constants=list(excluded_constants),
        skipped_unchanged_decls=skipped_unchanged_decls,
        external_gate_notes=list(external_gate_notes),
        empty_reason=empty_reason,
    )
    assert_valid_audit_facts(facts, trust_mode=trust_mode)
    return facts


def build_contract_error_report(
    *,
    run_id: str,
    provenance: Provenance,
    policy: Policy,
    error: ContractValidationError | Exception,
    extra_diagnostics: Sequence[Diagnostic] = (),
) -> AuditReportV2:
    """Build a minimal valid fatal :class:`AuditReportV2` when contract validation fails."""
    diags: list[Diagnostic] = list(extra_diagnostics)
    if isinstance(error, ContractValidationError):
        for issue in error.issues:
            diags.append(
                Diagnostic(
                    code=f"contract:{issue.code}",
                    message=f"{issue.field}" + (f"[{issue.id}]" if issue.id else "") + f": {issue.message}",
                    impact=DiagnosticImpact.FATAL,
                )
            )
    else:
        diags.append(
            Diagnostic(
                code="contract:unexpected_error",
                message=str(error) or type(error).__name__,
                impact=DiagnosticImpact.FATAL,
            )
        )
    if not any(d.impact == DiagnosticImpact.FATAL for d in diags):
        diags.append(
            Diagnostic(
                code="contract:fatal",
                message="contract validation failed",
                impact=DiagnosticImpact.FATAL,
            )
        )
    facts = AuditFacts(
        run_id=run_id,
        provenance=provenance,
        errors=diags,
    )
    decision = recompute_decision_from_dispositions(facts, policy, [])
    report = AuditReportV2(**facts.model_dump(), policy=policy, decision=decision)
    assert_valid_audit_report_v2(report, trust_mode="live_verifier")
    return report
