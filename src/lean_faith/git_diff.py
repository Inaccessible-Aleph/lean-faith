"""Declaration-level incremental Git diff auditing with BASE-vs-HEAD equivalence and security checks."""

from __future__ import annotations

import contextlib
import os
import subprocess
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import TYPE_CHECKING

from lean_faith.cache import VerdictCache
from lean_faith.config import (
    ProjectConfig,
    detect_config_weakening,
    load_project_config,
    parse_project_config_text,
)
from lean_faith.dep_slicer import DeclBlock
from lean_faith.ir import (
    AuditReport,
    DeclAuditResult,
    DeclIR,
    ExcludedConstIR,
    Finding,
    LocalDefIR,
    ProbeOutput,
    SCIDimension,
    Severity,
    compute_fingerprint,
)
from lean_faith.lean_runner import extract_files_batch, find_lake_root
from lean_faith.spec_resolver import resolve_spec

if TYPE_CHECKING:
    from lean_faith.pipeline import AuditConfig


def get_changed_lean_files_with_status(
    base_ref: str, repo_dir: Path
) -> tuple[list[Path], list[str], dict[Path, str]]:
    """Return `(modified_or_added_files, deleted_rel_paths, rename_base_rel_map)` relative to `base_ref`."""
    proc = subprocess.run(
        ["git", "diff", "--name-status", "--diff-filter=AMDR", f"{base_ref}...HEAD"],
        cwd=str(repo_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        proc = subprocess.run(
            ["git", "diff", "--name-status", "--diff-filter=AMDR", base_ref],
            cwd=str(repo_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    files: list[Path] = []
    deleted: list[str] = []
    rename_map: dict[Path, str] = {}
    for line in proc.stdout.splitlines():
        parts = line.strip().split("\t")
        if len(parts) < 2:
            continue
        status = parts[0]
        if status.startswith("R") and len(parts) >= 3:
            old_rel, new_rel = parts[1].strip(), parts[2].strip()
            if new_rel.endswith(".lean"):
                p = (repo_dir / new_rel).resolve()
                if p.exists():
                    files.append(p)
                    if old_rel.endswith(".lean"):
                        rename_map[p] = old_rel
            elif old_rel.endswith(".lean"):
                deleted.append(old_rel)
        elif status == "D":
            rel = parts[1].strip()
            if rel.endswith(".lean"):
                deleted.append(rel)
        else:
            rel = parts[1].strip()
            if rel.endswith(".lean"):
                p = (repo_dir / rel).resolve()
                if p.exists():
                    files.append(p)
    return sorted(set(files)), sorted(set(deleted)), rename_map


def get_changed_lean_files(base_ref: str, repo_dir: Path) -> list[Path]:
    """Return `.lean` files added or modified relative to `base_ref`."""
    files, _, _ = get_changed_lean_files_with_status(base_ref, repo_dir)
    return files


def _read_git_blob(base_ref: str, rel_posix: str, repo_dir: Path) -> str | None:
    proc = subprocess.run(
        ["git", "show", f"{base_ref}:{rel_posix}"],
        cwd=str(repo_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        return None
    return proc.stdout


def _extract_base_snapshots(
    base_ref: str,
    changed_files: list[Path],
    repo_dir: Path,
    cfg: AuditConfig,
    project_cfg: ProjectConfig,
    deleted_rel_paths: list[str] | None = None,
    rename_map: dict[Path, str] | None = None,
    base_notes_out: list[str] | None = None,
) -> tuple[
    dict[Path, dict[str, str]],
    dict[Path, dict[str, str]],
    dict[Path, dict[str, DeclIR]],
    dict[Path, list[LocalDefIR]],
    dict[Path, str],
    dict[str, ProbeOutput],
]:
    """Extract BASE fingerprints, types, DeclIRs, LocalDefIRs, and raw sources for diff auditing."""
    tmp_to_orig: dict[Path, Path] = {}
    tmp_to_deleted: dict[Path, str] = {}
    sources_out: dict[Path, str] = {}
    created_tmps: list[Path] = []
    rmap = rename_map or {}
    try:
        for lf in changed_files:
            resolved_lf = lf.resolve()
            if resolved_lf in rmap:
                rel_posix = rmap[resolved_lf]
            else:
                try:
                    rel_posix = resolved_lf.relative_to(repo_dir.resolve()).as_posix()
                except ValueError:
                    continue
            blob = _read_git_blob(base_ref, rel_posix, repo_dir)
            if blob is None:
                continue
            with tempfile.NamedTemporaryFile(
                mode="w",
                suffix=".lean",
                prefix="lean_faith_base_",
                encoding="utf-8",
                delete=False,
            ) as fh:
                fh.write(blob)
                tmp_path = Path(fh.name).resolve()
            tmp_to_orig[tmp_path] = resolved_lf
            sources_out[resolved_lf] = blob
            created_tmps.append(tmp_path)

        for del_rel in deleted_rel_paths or []:
            blob = _read_git_blob(base_ref, del_rel, repo_dir)
            if blob is None:
                continue
            with tempfile.NamedTemporaryFile(
                mode="w",
                suffix=".lean",
                prefix="lean_faith_del_",
                encoding="utf-8",
                delete=False,
            ) as fh:
                fh.write(blob)
                tmp_path = Path(fh.name).resolve()
            tmp_to_deleted[tmp_path] = del_rel
            created_tmps.append(tmp_path)

        if not created_tmps:
            return {}, {}, {}, {}, {}, {}

        repo_lake_root = find_lake_root(repo_dir)
        base_ir = extract_files_batch(
            created_tmps,
            extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
            timeout_s=max(cfg.extract_timeout_s, 180.0),
            allow_meta_exec=project_cfg.allow_metaprogramming,
            lake_root=repo_lake_root,
        )
        fps_out: dict[Path, dict[str, str]] = {}
        types_out: dict[Path, dict[str, str]] = {}
        decls_out: dict[Path, dict[str, DeclIR]] = {}
        defs_out: dict[Path, list[LocalDefIR]] = {}
        deleted_probes: dict[str, ProbeOutput] = {}

        for tmp_p, orig_p in tmp_to_orig.items():
            po = base_ir.get(tmp_p)
            if po is None or not po.ok:
                if base_notes_out is not None:
                    err_txt = (po.error if po is not None else "no output") or "unknown error"
                    base_notes_out.append(
                        f"BASE snapshot elaboration failed for {orig_p.name} ({base_ref}): {err_txt[:160]}"
                    )
                continue
            fps: dict[str, str] = {}
            tys: dict[str, str] = {}
            decls_map: dict[str, DeclIR] = {}
            for decl in po.declarations:
                spec_text, _ = resolve_spec(
                    decl=decl,
                    file_path=orig_p,
                    explicit_spec_path=cfg.spec_path,
                    inline_spec_text=cfg.inline_spec,
                )
                fps[decl.declName] = compute_fingerprint(decl, spec_text=spec_text)
                tys[decl.declName] = decl.probeType or decl.prettyType
                decls_map[decl.declName] = decl
            fps_out[orig_p] = fps
            types_out[orig_p] = tys
            decls_out[orig_p] = decls_map
            defs_out[orig_p] = list(po.definitions)

        for tmp_p, del_rel in tmp_to_deleted.items():
            po = base_ir.get(tmp_p)
            if po is not None and po.ok:
                deleted_probes[del_rel] = po

        return fps_out, types_out, decls_out, defs_out, sources_out, deleted_probes
    finally:
        for tp in created_tmps:
            with contextlib.suppress(OSError):
                tp.unlink()


def audit_git_diff(base_ref: str, repo_dir: Path, cfg: AuditConfig) -> AuditReport:
    """Incrementally audit ONLY added/changed/deleted declarations since `base_ref` (+ BASE-vs-HEAD checks)."""
    from lean_faith import pipeline as _pl

    repo = repo_dir.resolve()
    combined = AuditReport(target=f"git-diff:{base_ref}")

    if cfg.config_path is not None:
        project_cfg = load_project_config(repo, explicit_config=cfg.config_path)
    elif cfg.ignore_repo_config or cfg.strict:
        project_cfg = ProjectConfig()
    else:
        base_toml = _read_git_blob(base_ref, "lean-faith.toml", repo)
        base_cfg = parse_project_config_text(base_toml) if base_toml else ProjectConfig()
        head_toml_path = repo / "lean-faith.toml"
        if head_toml_path.is_file():
            try:
                head_cfg = parse_project_config_text(
                    head_toml_path.read_text(encoding="utf-8"),
                    source_path=head_toml_path,
                )
                weakening = detect_config_weakening(base_cfg, head_cfg)
                if weakening:
                    combined.results.append(
                        DeclAuditResult(
                            decl_name="lean-faith.toml",
                            file_path=str(head_toml_path),
                            lifecycle_stage="post-proof",
                            fingerprint="config-weakened:lean-faith.toml",
                            pretty_type="lean-faith.toml",
                            probe_status="complete",
                            findings=[
                                Finding(
                                    rule_id="LSG017",
                                    layer="L1-static",
                                    severity=Severity.CRITICAL,
                                    sci_dimension=SCIDimension.HYGIENE,
                                    sci_category="H-ConfigWeakenedInPR",
                                    title="PR weakened `lean-faith.toml` audit configuration",
                                    detail=(
                                        "Head branch modified or added `lean-faith.toml` in a way that "
                                        "disables rules, downgrades severities, or excludes paths compared "
                                        "to the base branch. Base branch config is enforced instead."
                                    ),
                                    evidence="; ".join(weakening),
                                    machine_verified=True,
                                )
                            ],
                        )
                    )
            except Exception as exc:
                combined.errors.append(f"Failed to parse HEAD lean-faith.toml: {exc}")
        elif base_toml is not None:
            weakening = detect_config_weakening(base_cfg, ProjectConfig())
            combined.results.append(
                DeclAuditResult(
                    decl_name="lean-faith.toml",
                    file_path=str(head_toml_path),
                    lifecycle_stage="post-proof",
                    fingerprint="config-deleted:lean-faith.toml",
                    pretty_type="lean-faith.toml",
                    probe_status="complete",
                    findings=[
                        Finding(
                            rule_id="LSG017",
                            layer="L1-static",
                            severity=Severity.CRITICAL,
                            sci_dimension=SCIDimension.HYGIENE,
                            sci_category="H-ConfigDeletedInPR",
                            title="PR deleted `lean-faith.toml` audit configuration",
                            detail=(
                                "Head branch deleted `lean-faith.toml` that existed on the base branch. "
                                "Base branch config is enforced instead and deletion is flagged as CRITICAL."
                            ),
                            evidence="; ".join(weakening) if weakening else "deleted lean-faith.toml",
                            machine_verified=True,
                        )
                    ],
                )
            )
        project_cfg = base_cfg

    all_changed, all_deleted, rename_map = get_changed_lean_files_with_status(base_ref, repo)
    changed = [
        p for p in all_changed if not project_cfg.is_path_excluded(p, base_dir=repo)
    ]
    deleted_rels = [
        rel
        for rel in all_deleted
        if not project_cfg.is_path_excluded((repo / rel), base_dir=repo)
    ]
    if (all_changed or all_deleted) and not changed and not deleted_rels:
        combined.errors.append(
            "All changed/deleted .lean files in git diff were excluded by lean-faith.toml paths.exclude."
        )
        return combined
    if not changed and not deleted_rels:
        return combined

    base_notes: list[str] = []
    if changed and (os.cpu_count() or 1) > 1:
        with ThreadPoolExecutor(max_workers=2) as extract_pool:
            fut_head = extract_pool.submit(
                extract_files_batch,
                changed,
                decl_name=cfg.decl_name,
                extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
                timeout_s=max(cfg.extract_timeout_s, 180.0),
                allow_meta_exec=project_cfg.allow_metaprogramming,
            )
            fut_base = extract_pool.submit(
                _extract_base_snapshots,
                base_ref,
                changed,
                repo,
                cfg,
                project_cfg,
                deleted_rel_paths=deleted_rels,
                rename_map=rename_map,
                base_notes_out=base_notes,
            )
            head_ir = fut_head.result()
            (
                base_fps_by_file,
                base_types_by_file,
                base_decls_by_file,
                base_defs_by_file,
                base_sources_by_file,
                deleted_probes,
            ) = fut_base.result()
    else:
        head_ir = (
            extract_files_batch(
                changed,
                decl_name=cfg.decl_name,
                extra_stdlib=project_cfg.extra_stdlib_prefixes or None,
                timeout_s=max(cfg.extract_timeout_s, 180.0),
                allow_meta_exec=project_cfg.allow_metaprogramming,
            )
            if changed
            else {}
        )
        (
            base_fps_by_file,
            base_types_by_file,
            base_decls_by_file,
            base_defs_by_file,
            base_sources_by_file,
            deleted_probes,
        ) = _extract_base_snapshots(
            base_ref,
            changed,
            repo,
            cfg,
            project_cfg,
            deleted_rel_paths=deleted_rels,
            rename_map=rename_map,
            base_notes_out=base_notes,
        )
    if base_notes:
        combined.external_gate_notes.extend(base_notes)

    for del_rel, dprobe in sorted(deleted_probes.items()):
        if dprobe.leanVersion and not combined.lean_version:
            combined.lean_version = dprobe.leanVersion
        deleted_decl_names = {d.declName for d in dprobe.declarations}
        for bdecl in dprobe.declarations:
            combined.results.append(
                DeclAuditResult(
                    decl_name=bdecl.declName,
                    file_path=str((repo / del_rel).resolve()),
                    lifecycle_stage="post-proof",
                    fingerprint=f"deleted-file:{del_rel}:{bdecl.declName}",
                    pretty_type=bdecl.prettyType,
                    probe_status="complete",
                    findings=[
                        Finding(
                            rule_id="LSG208",
                            layer="L2-probe",
                            severity=Severity.CRITICAL,
                            sci_dimension=SCIDimension.SEMANTIC,
                            sci_category="S-TheoremDeletedInPR",
                            title=f"Theorem `{bdecl.declName}` removed by deleting `{del_rel}`",
                            detail=(
                                f"File `{del_rel}` containing `{bdecl.declName}` was deleted in this PR."
                            ),
                            evidence=f"Deleted file `{del_rel}`: {bdecl.declName} : {bdecl.prettyType}",
                            machine_verified=True,
                        )
                    ],
                )
            )
        for bdef in dprobe.definitions:
            if bdef.kind == "prop_axiom" and bdef.name in deleted_decl_names:
                continue
            combined.results.append(
                DeclAuditResult(
                    decl_name=bdef.name,
                    file_path=str((repo / del_rel).resolve()),
                    lifecycle_stage="post-proof",
                    fingerprint=f"deleted-file-def:{del_rel}:{bdef.name}",
                    pretty_type=bdef.prettyType,
                    probe_status="complete",
                    findings=[
                        Finding(
                            rule_id="LSG209",
                            layer="L2-probe",
                            severity=Severity.CRITICAL,
                            sci_dimension=SCIDimension.SEMANTIC,
                            sci_category="S-DefinitionDeletedInPR",
                            title=f"Definition `{bdef.name}` removed by deleting `{del_rel}`",
                            detail=(
                                f"File `{del_rel}` containing {bdef.kind} `{bdef.name}` was deleted in this PR."
                            ),
                            evidence=f"Deleted file `{del_rel}`: {bdef.kind} {bdef.name} : {bdef.prettyType}",
                            machine_verified=True,
                        )
                    ],
                )
            )

    if not changed:
        _pl._attach_external_gates(combined, repo, cfg)
        return combined

    cache = VerdictCache(cfg.cache_dir) if (cfg.run_llm and cfg.use_cache) else None
    block_cache: dict[Path, list[DeclBlock]] = {}
    block_cache_lock = threading.Lock()

    def _run_diff_file(lf: Path) -> tuple[str, list[DeclAuditResult], list[ExcludedConstIR], int, list[str]]:
        resolved_lf = lf.resolve()
        probe = head_ir[resolved_lf]
        res, sk, errs = _pl._audit_extracted_file(
            resolved_lf,
            probe,
            cfg,
            project_cfg,
            cache=cache,
            base_fingerprints=base_fps_by_file.get(resolved_lf),
            base_types=base_types_by_file.get(resolved_lf),
            base_decls=base_decls_by_file.get(resolved_lf),
            base_defs=base_defs_by_file.get(resolved_lf),
            base_source=base_sources_by_file.get(resolved_lf),
            is_diff_mode=True,
            block_cache=block_cache,
            block_cache_lock=block_cache_lock,
        )
        return probe.leanVersion, res, list(probe.excludedConstants), sk, errs

    workers = min(len(changed), max(1, min(6, os.cpu_count() or 1)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for lver, results, excluded, skipped, errors in pool.map(_run_diff_file, changed):
            if lver and not combined.lean_version:
                combined.lean_version = lver
            combined.results.extend(results)
            combined.excluded_constants.extend(excluded)
            combined.skipped_unchanged_decls += skipped
            combined.errors.extend(errors)
    _pl._attach_external_gates(combined, repo, cfg)
    return combined
