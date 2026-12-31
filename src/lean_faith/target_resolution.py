"""Unified explicit target, joint-root, and reference resolution for Protocol 2.0.

Provides the single source of truth for resolving declarations, files, joint roots,
paper/blueprint citations, external gate violations, MCP slice lookups, and benchmark
cases against a project-wide snapshot-bound :class:`TargetIndex`.

Matching invariants (Contract v2 §1, §2, §4):
  - Qualified names (containing ``.``) require an **exact** ``full_name`` match.
  - Short names (no ``.``) match an exact top-level ``full_name`` first, or else
    ``short_name`` **only when unique** in the active scope.
  - Ambiguous requests return ``status="ambiguous"`` with deterministically sorted
    ``candidate_ids`` and empty ``matched_ids`` (never picking the first candidate).
  - Duplicate requests each retain their own :class:`TargetResolution` record in input
    order, while resolved :class:`TargetRef` outputs are deduplicated by first appearance.
  - Cross-file joint root sets return ``status="error"`` with reason prefix
    ``unsupported_cross_file`` rather than silently broadening or dropping scope.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from lean_faith.audit_result import (
    TargetKind,
    TargetRef,
    TargetResolution,
    TargetResolutionStatus,
    canonical_digest,
    make_declaration_ref,
    make_file_ref,
    make_joint_ref,
    normalize_rel_path,
)

UNSUPPORTED_CROSS_FILE = "unsupported_cross_file"
INCOMPLETE_BATCH_SCOPE = "incomplete_batch_scope"
_EMPTY_SNAPSHOT = canonical_digest({"empty": True}, namespace="snapshot_missing")


def _safe_rel(path: Path, base_root: Path) -> str:
    try:
        rel = path.resolve().relative_to(base_root.resolve()).as_posix()
    except ValueError:
        rel = path.name
    return normalize_rel_path(rel)


def is_qualified_name(name: str) -> bool:
    """Return True when ``name`` contains a namespace qualifier (``.``)."""
    return "." in name.strip()


def split_qualified_request(raw: str) -> tuple[str | None, str]:
    """Split optional ``rel/path.lean::Decl.Name`` syntax into ``(rel_path_or_none, name)``."""
    text = raw.strip()
    if "::" in text:
        path_part, name_part = text.split("::", 1)
        rel: str | None = None
        if path_part.strip():
            try:
                rel = normalize_rel_path(path_part.strip())
            except ValueError:
                rel = path_part.strip().replace("\\", "/")
        return rel, name_part.strip()
    return None, text


def match_decl_name_strict(
    requested: str,
    candidates: Sequence[str],
) -> tuple[str | None, list[str], str | None]:
    """Match a declaration name strictly without suffix guessing.

    Returns ``(unique_match_or_none, sorted_candidate_names, reason_or_none)``.
    Qualified names require exact match; short names require exact match or a unique
    ``short_name`` match across ``candidates``.
    """
    req = requested.strip()
    if not req:
        return None, [], "empty declaration name"

    unique_cands = sorted(set(c for c in candidates if c))
    exact = [c for c in unique_cands if c == req]
    if len(exact) == 1:
        return exact[0], exact, None
    if len(exact) > 1:
        return None, exact, f"ambiguous exact match for {req!r}: {', '.join(exact)}"

    if is_qualified_name(req):
        return None, [], f"qualified target {req!r} not found (exact match required)"

    short_hits = [c for c in unique_cands if c.rsplit(".", 1)[-1] == req]
    if len(short_hits) == 1:
        return short_hits[0], short_hits, None
    if len(short_hits) > 1:
        return None, short_hits, f"ambiguous short name {req!r}: matched {', '.join(short_hits)}"
    return None, [], f"target {req!r} not found"


@dataclass(frozen=True)
class TargetRequest:
    """Normalized target resolution request preserving caller identity and ordering."""

    requested_name: str
    request_id: str | None = None
    path: str | None = None
    kind: TargetKind | None = None


@dataclass(frozen=True)
class TargetIndexEntry:
    """Indexed declaration or file entry carrying canonical identity and exclusion state."""

    target: TargetRef
    file_path: Path | None = None
    full_name: str | None = None
    short_name: str | None = None
    excluded: bool = False
    exclude_reason: str | None = None
    decl: Any | None = None


@dataclass
class TargetIndex:
    """Global project-wide index of active and excluded targets bound to snapshots."""

    project: str = "lean-faith"
    entries: list[TargetIndexEntry] = field(default_factory=list)
    snapshots: dict[str, str] = field(default_factory=dict)

    def entry_for_id(self, target_id: str) -> TargetIndexEntry | None:
        for entry in self.entries:
            if entry.target.target_id == target_id:
                return entry
        return None

    def refs(self, *, include_excluded: bool = False) -> list[TargetRef]:
        return [
            e.target for e in self.entries if include_excluded or not e.excluded
        ]

    def active_entries(self) -> list[TargetIndexEntry]:
        return [e for e in self.entries if not e.excluded]

    def excluded_entries(self) -> list[TargetIndexEntry]:
        return [e for e in self.entries if e.excluded]


@dataclass(frozen=True)
class MemberIdentityRef:
    """Canonical member identity handoff record for downstream proof verification (B3)."""

    member_id: str | None
    stable_key: str
    snapshot: str
    full_name: str | None
    path: str | None
    type_digest: str | None
    snapshot_complete: bool


@dataclass
class JointTargetResolution:
    """Result of resolving an ordered list of joint root requests against a :class:`TargetIndex`."""

    resolutions: list[TargetResolution] = field(default_factory=list)
    request_ids: list[str] = field(default_factory=list)
    members: list[TargetRef] = field(default_factory=list)
    member_entries: list[TargetIndexEntry] = field(default_factory=list)
    candidate_targets: list[TargetRef] = field(default_factory=list)
    joint_target: TargetRef | None = None
    member_identity_map: dict[str, MemberIdentityRef] = field(default_factory=dict)
    member_id_by_name: dict[str, str] = field(default_factory=dict)
    stable_key_by_id: dict[str, str] = field(default_factory=dict)
    snapshot_by_id: dict[str, str] = field(default_factory=dict)
    missing_names: list[str] = field(default_factory=list)
    ambiguous_names: list[str] = field(default_factory=list)
    excluded_names: list[str] = field(default_factory=list)
    error_names: list[str] = field(default_factory=list)
    cross_file: bool = False
    error_code: str | None = None
    error_message: str | None = None
    resolved_file_path: Path | None = None


def _default_file_snapshot(file_path: Path, fallback: str) -> tuple[str, bool]:
    try:
        data = file_path.read_bytes()
    except OSError:
        return canonical_digest({"unreadable": fallback}, namespace="file_snapshot"), False
    import hashlib

    return "sha256:" + hashlib.sha256(data).hexdigest(), True


def _unique_tid(base_tid: str, seen: dict[str, int]) -> str:
    count = seen.get(base_tid, 0) + 1
    seen[base_tid] = count
    return base_tid if count == 1 else f"{base_tid}_{count}"


def _entry_sort_key(entry: TargetIndexEntry) -> tuple[str, str, str]:
    return (
        entry.target.path or "",
        entry.full_name or "",
        entry.target.target_id,
    )


@dataclass(frozen=True)
class BatchIRCoverage:
    """Completeness summary for expected Lean files against ``extract_files_batch`` output."""

    valid_probes: dict[Path, Any]
    missing_files: list[Path]
    failed_files: list[Path]

    @property
    def incomplete_files(self) -> list[Path]:
        return [*self.missing_files, *self.failed_files]

    @property
    def is_complete(self) -> bool:
        return not self.missing_files and not self.failed_files

    def describe(self, base_root: Path | None = None) -> str:
        def _fmt(p: Path) -> str:
            return _safe_rel(p, base_root) if base_root is not None else p.name

        parts: list[str] = []
        if self.missing_files:
            parts.append("missing IR: " + ", ".join(_fmt(p) for p in self.missing_files))
        if self.failed_files:
            parts.append("failed IR: " + ", ".join(_fmt(p) for p in self.failed_files))
        return "; ".join(parts)


def inspect_batch_ir_coverage(
    expected_files: Sequence[Path],
    batch_ir: Mapping[Path, Any] | None,
) -> BatchIRCoverage:
    """Normalize ``batch_ir`` keys and report missing, ``None``, or failed (``not ok``) files."""
    valid_probes: dict[Path, Any] = {}
    if batch_ir:
        for fp, probe in batch_ir.items():
            if probe is not None:
                valid_probes[fp.resolve()] = probe
    seen_expected: set[Path] = set()
    missing_files: list[Path] = []
    failed_files: list[Path] = []
    for raw_fp in expected_files:
        resolved = raw_fp.resolve()
        if resolved in seen_expected:
            continue
        seen_expected.add(resolved)
        probe = valid_probes.get(resolved)
        if probe is None:
            missing_files.append(resolved)
        elif not getattr(probe, "ok", False):
            failed_files.append(resolved)
    return BatchIRCoverage(
        valid_probes=valid_probes,
        missing_files=missing_files,
        failed_files=failed_files,
    )


def build_target_index_from_probes(
    base_root: Path,
    probes_by_file: Mapping[Path, Any],
    *,
    project: str | None = None,
    excluded_files: Mapping[Path, str] | None = None,
    snapshot_fn: Any | None = None,
) -> TargetIndex:
    """Build a global deterministic :class:`TargetIndex` from extracted ``ProbeOutput`` objects."""
    proj_name = project or base_root.name or "lean-faith"
    snap_helper = snapshot_fn or _default_file_snapshot
    entries: list[TargetIndexEntry] = []
    snapshots: dict[str, str] = {}
    seen_tids: dict[str, int] = {}

    for file_path in sorted(probes_by_file.keys(), key=lambda p: p.as_posix()):
        resolved = file_path.resolve()
        probe = probes_by_file[file_path]
        rel = _safe_rel(resolved, base_root)
        snap, snap_ok = snap_helper(resolved, rel)
        snapshots[rel] = snap

        if probe is None:
            continue

        decls = getattr(probe, "declarations", ()) or ()
        for decl in decls:
            full_name = getattr(decl, "declName", None)
            if not full_name:
                continue
            pretty_type = getattr(decl, "prettyType", "") or ""
            td = canonical_digest({"decl": full_name, "type": pretty_type}, namespace="decl_type")
            raw_ref = make_declaration_ref(
                project=proj_name,
                path=rel,
                snapshot=snap,
                full_name=full_name,
                type_digest=td,
                snapshot_complete=bool(snap_ok and getattr(probe, "ok", True)),
            )
            tid = _unique_tid(raw_ref.target_id, seen_tids)
            ref = raw_ref if tid == raw_ref.target_id else raw_ref.model_copy(update={"target_id": tid})
            entries.append(
                TargetIndexEntry(
                    target=ref,
                    file_path=resolved,
                    full_name=full_name,
                    short_name=full_name.rsplit(".", 1)[-1],
                    excluded=False,
                    decl=decl,
                )
            )

        excluded_consts = getattr(probe, "excludedConstants", ()) or ()
        for ex in excluded_consts:
            ex_name = getattr(ex, "name", None)
            if not ex_name:
                continue
            ex_reason = getattr(ex, "reason", None) or "excluded_constant"
            raw_ref = make_declaration_ref(
                project=proj_name,
                path=rel,
                snapshot=snap,
                full_name=ex_name,
                snapshot_complete=bool(snap_ok),
            )
            tid = _unique_tid(raw_ref.target_id, seen_tids)
            ref = raw_ref if tid == raw_ref.target_id else raw_ref.model_copy(update={"target_id": tid})
            entries.append(
                TargetIndexEntry(
                    target=ref,
                    file_path=resolved,
                    full_name=ex_name,
                    short_name=ex_name.rsplit(".", 1)[-1],
                    excluded=True,
                    exclude_reason=ex_reason,
                )
            )

    if excluded_files:
        for file_path in sorted(excluded_files.keys(), key=lambda p: p.as_posix()):
            resolved = file_path.resolve()
            rel = _safe_rel(resolved, base_root)
            snap, snap_ok = snap_helper(resolved, rel)
            snapshots.setdefault(rel, snap)
            raw_ref = make_file_ref(
                project=proj_name,
                path=rel,
                snapshot=snap,
                snapshot_complete=bool(snap_ok),
            )
            tid = _unique_tid(raw_ref.target_id, seen_tids)
            ref = raw_ref if tid == raw_ref.target_id else raw_ref.model_copy(update={"target_id": tid})
            entries.append(
                TargetIndexEntry(
                    target=ref,
                    file_path=resolved,
                    full_name=None,
                    short_name=None,
                    excluded=True,
                    exclude_reason=excluded_files[file_path],
                )
            )

    entries.sort(key=_entry_sort_key)
    return TargetIndex(project=proj_name, entries=entries, snapshots=snapshots)


def build_target_index_from_blocks(
    blocks: Sequence[Any],
    *,
    project: str = "lean-faith",
    snapshot_by_file: Mapping[str, str] | None = None,
) -> TargetIndex:
    """Build a deterministic :class:`TargetIndex` from parsed ``dep_slicer.DeclBlock`` items."""
    entries: list[TargetIndexEntry] = []
    snapshots: dict[str, str] = {}
    seen_tids: dict[str, int] = {}

    for blk in sorted(blocks, key=lambda b: (getattr(b, "file_rel", ""), getattr(b, "full_name", ""))):
        raw_rel = getattr(blk, "file_rel", "") or ""
        try:
            rel = normalize_rel_path(raw_rel)
        except ValueError:
            rel = raw_rel.replace("\\", "/") or "unknown.lean"
        full_name = getattr(blk, "full_name", "") or ""
        if not full_name:
            continue
        code = getattr(blk, "code", "") or ""
        snap = (
            snapshot_by_file[rel]
            if (snapshot_by_file is not None and rel in snapshot_by_file)
            else canonical_digest({"file": rel, "code": code}, namespace="block_snapshot")
        )
        snapshots.setdefault(rel, snap)
        td = canonical_digest({"decl": full_name, "code": code}, namespace="block_type")
        raw_ref = make_declaration_ref(
            project=project,
            path=rel,
            snapshot=snap,
            full_name=full_name,
            type_digest=td,
            snapshot_complete=snapshot_by_file is not None and rel in snapshot_by_file,
        )
        tid = _unique_tid(raw_ref.target_id, seen_tids)
        ref = raw_ref if tid == raw_ref.target_id else raw_ref.model_copy(update={"target_id": tid})
        entries.append(
            TargetIndexEntry(
                target=ref,
                file_path=None,
                full_name=full_name,
                short_name=getattr(blk, "short_name", None) or full_name.rsplit(".", 1)[-1],
                excluded=False,
                decl=blk,
            )
        )

    entries.sort(key=_entry_sort_key)
    return TargetIndex(project=project, entries=entries, snapshots=snapshots)


def build_target_index_from_refs(
    targets: Sequence[TargetRef],
    *,
    project: str | None = None,
    excluded_ids: Mapping[str, str] | None = None,
) -> TargetIndex:
    """Build a :class:`TargetIndex` from existing :class:`TargetRef` records."""
    excl = excluded_ids or {}
    proj = project or (targets[0].project if targets else "lean-faith")
    entries: list[TargetIndexEntry] = []
    snapshots: dict[str, str] = {}
    for t in targets:
        if t.path:
            snapshots.setdefault(t.path, t.snapshot)
        full_name = t.full_name
        short_name = full_name.rsplit(".", 1)[-1] if full_name else None
        is_excl = t.target_id in excl
        entries.append(
            TargetIndexEntry(
                target=t,
                file_path=None,
                full_name=full_name,
                short_name=short_name,
                excluded=is_excl,
                exclude_reason=excl.get(t.target_id),
            )
        )
    entries.sort(key=_entry_sort_key)
    return TargetIndex(project=proj, entries=entries, snapshots=snapshots)


def _coerce_index(
    index: TargetIndex | Sequence[TargetRef] | Mapping[str, TargetRef],
) -> TargetIndex:
    if isinstance(index, TargetIndex):
        return index
    if isinstance(index, Mapping):
        refs = [v for v in index.values() if isinstance(v, TargetRef)]
        return build_target_index_from_refs(refs)
    return build_target_index_from_refs(list(index))


def _coerce_request(raw: str | Mapping[str, Any] | TargetRequest, idx: int, prefix: str) -> TargetRequest:
    if isinstance(raw, TargetRequest):
        req_id = raw.request_id or f"{prefix}{idx}"
        path, name = (raw.path, raw.requested_name.strip()) if raw.path else split_qualified_request(raw.requested_name)
        return TargetRequest(requested_name=name, request_id=req_id, path=path, kind=raw.kind)
    if isinstance(raw, Mapping):
        raw_name = str(raw.get("requested_name") or raw.get("name") or "")
        raw_id = str(raw.get("request_id") or f"{prefix}{idx}")
        raw_path = raw.get("path")
        path, name = (
            (normalize_rel_path(str(raw_path)), raw_name.strip())
            if raw_path
            else split_qualified_request(raw_name)
        )
        kind_raw = raw.get("kind")
        kind = kind_raw if isinstance(kind_raw, TargetKind) else (TargetKind(kind_raw) if kind_raw else None)
        return TargetRequest(requested_name=name, request_id=raw_id, path=path, kind=kind)
    path, name = split_qualified_request(str(raw))
    return TargetRequest(requested_name=name, request_id=f"{prefix}{idx}", path=path)


def _entry_matches_path(entry: TargetIndexEntry, req_path: str | None) -> bool:
    if not req_path:
        return True
    if entry.target.path is None:
        return False
    return entry.target.path == req_path


def _find_candidates(
    req: TargetRequest,
    entries: Sequence[TargetIndexEntry],
) -> list[TargetIndexEntry]:
    if req.kind == TargetKind.FILE:
        target_path = req.path or req.requested_name
        try:
            norm = normalize_rel_path(target_path)
        except ValueError:
            norm = target_path.replace("\\", "/")
        hits = [
            e
            for e in entries
            if e.target.kind == TargetKind.FILE and e.target.path == norm
        ]
        return sorted(hits, key=_entry_sort_key)

    scoped = [
        e
        for e in entries
        if _entry_matches_path(e, req.path)
        and (req.kind is None or e.target.kind == req.kind)
        and e.full_name is not None
    ]
    name = req.requested_name
    if not name:
        return []

    exact = [e for e in scoped if e.full_name == name]
    if exact:
        return sorted(exact, key=_entry_sort_key)

    if is_qualified_name(name):
        return []

    short_hits = [e for e in scoped if e.short_name == name]
    return sorted(short_hits, key=_entry_sort_key)


def _format_candidate_summary(entries: Sequence[TargetIndexEntry]) -> str:
    parts: list[str] = []
    for e in entries:
        label = e.full_name or e.target.path or e.target.target_id
        if e.target.path and e.full_name:
            parts.append(f"{e.target.path}::{label} ({e.target.target_id})")
        else:
            parts.append(f"{label} ({e.target.target_id})")
    return ", ".join(parts)


def resolve_targets(
    requests: Sequence[str | Mapping[str, Any] | TargetRequest],
    index: TargetIndex | Sequence[TargetRef] | Mapping[str, TargetRef],
    snapshots: Mapping[str, str] | None = None,
    *,
    request_id_prefix: str = "req_",
) -> tuple[list[TargetResolution], list[TargetRef]]:
    """Resolve explicit requests against ``index`` preserving order and duplicate records.

    Returns ``(resolutions, resolved_refs)`` where:
      - ``len(resolutions) == len(requests)`` in exact input order (duplicates preserved).
      - ``resolved_refs`` contains unique :class:`TargetRef` objects in first-seen order.
    """
    idx_obj = _coerce_index(index)
    active = idx_obj.active_entries()
    excluded = idx_obj.excluded_entries()

    resolutions: list[TargetResolution] = []
    resolved_refs: list[TargetRef] = []
    seen_ref_ids: set[str] = set()

    for pos, raw_req in enumerate(requests):
        req = _coerce_request(raw_req, pos, request_id_prefix)
        display_name = req.requested_name or (req.path or "<empty>")
        if req.path and req.requested_name:
            display_name = f"{req.path}::{req.requested_name}"

        if not req.requested_name and req.kind != TargetKind.FILE:
            resolutions.append(
                TargetResolution(
                    request_id=req.request_id or f"{request_id_prefix}{pos}",
                    requested_name=display_name,
                    status=TargetResolutionStatus.ERROR,
                    reason="empty target request",
                )
            )
            continue

        active_hits = _find_candidates(req, active)
        if len(active_hits) == 1:
            hit = active_hits[0]
            # Validate caller-supplied snapshot binding when present.
            if snapshots is not None:
                expected_snap = (
                    snapshots.get(hit.target.target_id)
                    or (snapshots.get(hit.target.path) if hit.target.path else None)
                )
                if expected_snap is not None and expected_snap != hit.target.snapshot:
                    resolutions.append(
                        TargetResolution(
                            request_id=req.request_id or f"{request_id_prefix}{pos}",
                            requested_name=display_name,
                            status=TargetResolutionStatus.ERROR,
                            candidate_ids=[hit.target.target_id],
                            reason=(
                                f"snapshot_mismatch: target {hit.target.target_id} has snapshot "
                                f"{hit.target.snapshot}, expected {expected_snap}"
                            ),
                        )
                    )
                    continue
            resolutions.append(
                TargetResolution(
                    request_id=req.request_id or f"{request_id_prefix}{pos}",
                    requested_name=display_name,
                    status=TargetResolutionStatus.RESOLVED,
                    matched_ids=[hit.target.target_id],
                    candidate_ids=[hit.target.target_id],
                )
            )
            if hit.target.target_id not in seen_ref_ids:
                seen_ref_ids.add(hit.target.target_id)
                resolved_refs.append(hit.target)
            continue

        if len(active_hits) > 1:
            resolutions.append(
                TargetResolution(
                    request_id=req.request_id or f"{request_id_prefix}{pos}",
                    requested_name=display_name,
                    status=TargetResolutionStatus.AMBIGUOUS,
                    candidate_ids=[h.target.target_id for h in active_hits],
                    reason=(
                        f"Ambiguous target {display_name!r} matched {len(active_hits)} candidates: "
                        f"{_format_candidate_summary(active_hits)}"
                    ),
                )
            )
            continue

        excl_hits = _find_candidates(req, excluded)
        if excl_hits:
            reasons = sorted({e.exclude_reason or "excluded" for e in excl_hits})
            resolutions.append(
                TargetResolution(
                    request_id=req.request_id or f"{request_id_prefix}{pos}",
                    requested_name=display_name,
                    status=TargetResolutionStatus.EXCLUDED,
                    candidate_ids=[e.target.target_id for e in excl_hits],
                    reason=(
                        f"Target {display_name!r} is excluded ({', '.join(reasons)}): "
                        f"{_format_candidate_summary(excl_hits)}"
                    ),
                )
            )
            continue

        if is_qualified_name(req.requested_name):
            reason = f"Qualified target {display_name!r} not found (exact match required)"
        else:
            reason = f"Target {display_name!r} not found in indexed scope"
        resolutions.append(
            TargetResolution(
                request_id=req.request_id or f"{request_id_prefix}{pos}",
                requested_name=display_name,
                status=TargetResolutionStatus.MISSING,
                reason=reason,
            )
        )

    return resolutions, resolved_refs


def build_member_identity_map(members: Sequence[TargetRef]) -> dict[str, MemberIdentityRef]:
    """Build a mapping from ``target_id`` and unique ``full_name`` to :class:`MemberIdentityRef`.

    Designed for B3 witness verification and cache replay so candidates bind strictly to
    real member identities (``member_id``, ``stable_key``, ``snapshot``) instead of a joint
    pseudo-declaration or an arbitrary first member.
    """
    out: dict[str, MemberIdentityRef] = {}
    for m in members:
        out[m.target_id] = MemberIdentityRef(
            member_id=m.target_id,
            stable_key=m.stable_key,
            snapshot=m.snapshot,
            full_name=m.full_name,
            path=m.path,
            type_digest=m.type_digest,
            snapshot_complete=m.snapshot_complete,
        )
    return out


def extract_member_identities_for_joint(
    joint_target: TargetRef | None,
    members: Sequence[TargetRef],
) -> list[MemberIdentityRef]:
    """Return ordered member identity handoff records matching ``joint_target.member_ids``."""
    by_id = {m.target_id: m for m in members}
    ordered = [by_id[mid] for mid in joint_target.member_ids if mid in by_id] if joint_target else list(members)
    return [
        MemberIdentityRef(
            member_id=m.target_id,
            stable_key=m.stable_key,
            snapshot=m.snapshot,
            full_name=m.full_name,
            path=m.path,
            type_digest=m.type_digest,
            snapshot_complete=m.snapshot_complete,
        )
        for m in ordered
    ]


def resolve_member_id_from_targets(
    member_key: str,
    targets: Sequence[TargetRef],
    *,
    snapshot: str | None = None,
) -> str | None:
    """Resolve a real declaration ``member_id`` from ``targets`` without guessing.

    Matches only declaration targets (never ``joint`` pseudo-declarations) by exact
    ``target_id``, exact ``stable_key``, or unique ``full_name`` (and matching ``snapshot``
    when provided). Returns ``None`` on missing or ambiguous matches.
    """
    decl_targets = [t for t in targets if t.kind == TargetKind.DECLARATION]
    if snapshot is not None:
        decl_targets = [t for t in decl_targets if t.snapshot == snapshot]

    by_id = [t for t in decl_targets if t.target_id == member_key]
    if len(by_id) == 1:
        return by_id[0].target_id

    by_key = [t for t in decl_targets if t.stable_key == member_key]
    if len(by_key) == 1:
        return by_key[0].target_id
    if len(by_key) > 1:
        return None

    by_name = [t for t in decl_targets if t.full_name == member_key]
    if len(by_name) == 1:
        return by_name[0].target_id
    return None


def _collect_candidate_targets(
    resolutions: Sequence[TargetResolution],
    index: TargetIndex,
    *,
    exclude_ids: set[str] | None = None,
) -> list[TargetRef]:
    seen: set[str] = set(exclude_ids or ())
    out: list[TargetRef] = []
    for res in resolutions:
        for cid in res.candidate_ids:
            if cid in seen:
                continue
            entry = index.entry_for_id(cid)
            if entry is not None:
                seen.add(cid)
                out.append(entry.target)
    return out


def resolve_joint_targets(
    requests: Sequence[str | Mapping[str, Any] | TargetRequest],
    index: TargetIndex | Sequence[TargetRef] | Mapping[str, TargetRef],
    snapshots: Mapping[str, str] | None = None,
    *,
    project: str | None = None,
    request_id_prefix: str = "req_root_",
) -> JointTargetResolution:
    """Resolve multi-root joint requests against ``index``, flagging cross-file sets as errors."""
    idx_obj = _coerce_index(index)
    resolutions, resolved_refs = resolve_targets(
        requests,
        idx_obj,
        snapshots=snapshots,
        request_id_prefix=request_id_prefix,
    )
    request_ids = [r.request_id for r in resolutions]
    member_entries = [
        e for r in resolved_refs if (e := idx_obj.entry_for_id(r.target_id)) is not None
    ]

    missing_names = [r.requested_name for r in resolutions if r.status == TargetResolutionStatus.MISSING]
    ambiguous_names = [r.requested_name for r in resolutions if r.status == TargetResolutionStatus.AMBIGUOUS]
    excluded_names = [r.requested_name for r in resolutions if r.status == TargetResolutionStatus.EXCLUDED]
    error_names = [r.requested_name for r in resolutions if r.status == TargetResolutionStatus.ERROR]

    distinct_paths = sorted({r.path for r in resolved_refs if r.path is not None})
    cross_file = len(distinct_paths) > 1

    if cross_file:
        msg = (
            f"{UNSUPPORTED_CROSS_FILE}: joint root audit across multiple files is not supported "
            f"({', '.join(distinct_paths)})"
        )
        updated_resolutions: list[TargetResolution] = []
        for res in resolutions:
            if res.status == TargetResolutionStatus.RESOLVED:
                updated_resolutions.append(
                    TargetResolution(
                        request_id=res.request_id,
                        requested_name=res.requested_name,
                        status=TargetResolutionStatus.ERROR,
                        matched_ids=[],
                        candidate_ids=list(res.matched_ids),
                        reason=msg,
                    )
                )
            else:
                updated_resolutions.append(res)
        cross_candidates = _collect_candidate_targets(
            updated_resolutions,
            idx_obj,
            exclude_ids={m.target_id for m in resolved_refs},
        )
        return JointTargetResolution(
            resolutions=updated_resolutions,
            request_ids=request_ids,
            members=resolved_refs,
            member_entries=member_entries,
            candidate_targets=cross_candidates,
            joint_target=None,
            member_identity_map=build_member_identity_map(resolved_refs),
            member_id_by_name={
                m.full_name: m.target_id for m in resolved_refs if m.full_name
            },
            stable_key_by_id={m.target_id: m.stable_key for m in resolved_refs},
            snapshot_by_id={m.target_id: m.snapshot for m in resolved_refs},
            missing_names=missing_names,
            ambiguous_names=ambiguous_names,
            excluded_names=excluded_names,
            error_names=list(dict.fromkeys([*error_names, *(r.requested_name for r in resolutions if r.status == TargetResolutionStatus.RESOLVED)])),
            cross_file=True,
            error_code=UNSUPPORTED_CROSS_FILE,
            error_message=msg,
            resolved_file_path=None,
        )

    all_complete = bool(
        resolved_refs
        and not missing_names
        and not ambiguous_names
        and not excluded_names
        and not error_names
        and all(m.snapshot_complete for m in resolved_refs)
    )
    single_path = distinct_paths[0] if len(distinct_paths) == 1 else None
    resolved_fp = next(
        (e.file_path for e in member_entries if e.file_path is not None),
        None,
    )
    joint_target = (
        make_joint_ref(
            project=project or idx_obj.project,
            request_ids=request_ids,
            members=resolved_refs,
            path=single_path,
            snapshot_complete=all_complete,
        )
        if resolved_refs
        else None
    )

    name_counts: dict[str, int] = {}
    for m in resolved_refs:
        if m.full_name:
            name_counts[m.full_name] = name_counts.get(m.full_name, 0) + 1
    member_id_by_name = {
        m.full_name: m.target_id
        for m in resolved_refs
        if m.full_name and name_counts.get(m.full_name) == 1
    }

    candidate_targets = _collect_candidate_targets(
        resolutions,
        idx_obj,
        exclude_ids={m.target_id for m in resolved_refs},
    )
    return JointTargetResolution(
        resolutions=resolutions,
        request_ids=request_ids,
        members=resolved_refs,
        member_entries=member_entries,
        candidate_targets=candidate_targets,
        joint_target=joint_target,
        member_identity_map=build_member_identity_map(resolved_refs),
        member_id_by_name=member_id_by_name,
        stable_key_by_id={m.target_id: m.stable_key for m in resolved_refs},
        snapshot_by_id={m.target_id: m.snapshot for m in resolved_refs},
        missing_names=missing_names,
        ambiguous_names=ambiguous_names,
        excluded_names=excluded_names,
        error_names=error_names,
        cross_file=False,
        error_code=None,
        error_message=None,
        resolved_file_path=resolved_fp,
    )
