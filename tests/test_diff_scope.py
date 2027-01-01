"""C2 regression suite: Git dual snapshots, merge-base resolution, NUL Unicode paths, and error handling."""

from __future__ import annotations

import asyncio
import hashlib
import json
import os
import shutil
import subprocess
import sys
from datetime import timedelta
from pathlib import Path
from unittest.mock import patch

import pytest

from lean_faith.audit_policy import resolve_effective_policy
from lean_faith.audit_result import (
    CheckStatus,
    CompletenessStatus,
    EmptyReason,
    TargetKind,
)
from lean_faith.git_diff import (
    _LAKE_HASH_SCRIPT,
    DiffFileEntry,
    GitDiffStatus,
    ResolvedDiff,
    SideSnapshot,
    _build_side_snapshot,
    _compute_lake_hashes_batch,
    _parse_lean_header_imports,
    _parse_name_status_z,
    _read_commit_blob_bytes,
    _run_git,
    audit_git_diff_bundle,
    get_changed_lean_files,
    get_changed_lean_files_with_status,
    inspect_git_diff_status,
    resolve_diff,
)
from lean_faith.ir import Severity
from lean_faith.pipeline import (
    AuditConfig,
    AuditRequest,
    audit_git_diff,
    audit_v2,
)
from lean_faith.pipeline import (
    DiffFileEntry as PipelineDiffFileEntry,
)
from lean_faith.pipeline import (
    GitDiffStatus as PipelineGitDiffStatus,
)
from lean_faith.pipeline import (
    ResolvedDiff as PipelineResolvedDiff,
)
from lean_faith.pipeline import (
    SideSnapshot as PipelineSideSnapshot,
)
from lean_faith.pipeline import (
    inspect_git_diff_status as pipeline_inspect_git_diff_status,
)
from lean_faith.pipeline import (
    resolve_diff as pipeline_resolve_diff,
)

pytestmark = pytest.mark.slow

CLEAN = "theorem target (n : Nat) : n < n+1 := by omega\n"
VAC = "theorem demo (n : Nat) (h : n > 10) (k : n < 5) : n = 42 := by omega\n"


def git(p: Path, *args: str) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["git", "-c", "user.name=Review", "-c", "user.email=test@example.org", *args],
        cwd=str(p),
        capture_output=True,
        check=True,
    )


def _sha256_text(text: str) -> str:
    return "sha256:" + hashlib.sha256(text.encode("utf-8")).hexdigest()


@pytest.fixture
def repo(tmp_path: Path) -> Path:
    git(tmp_path, "init", "-b", "main")
    git(tmp_path, "commit", "--allow-empty", "-m", "init")
    return tmp_path


# ---------------------------------------------------------------------------
# Re-exports & migrated bf8f641 review regressions
# ---------------------------------------------------------------------------


def test_pipeline_reexports_diff_api() -> None:
    assert pipeline_resolve_diff is resolve_diff
    assert pipeline_inspect_git_diff_status is inspect_git_diff_status
    assert PipelineResolvedDiff is ResolvedDiff
    assert PipelineDiffFileEntry is DiffFileEntry
    assert PipelineSideSnapshot is SideSnapshot
    assert PipelineGitDiffStatus is GitDiffStatus


def test_diff_git_does_not_inherit_mcp_stdin(tmp_path: Path) -> None:
    with patch("lean_faith.git_diff.subprocess.run") as run:
        _run_git(tmp_path, "rev-parse", "--show-toplevel")
    assert run.call_args.kwargs.get("stdin") == subprocess.DEVNULL


def test_project_diff_over_live_stdio(repo: Path) -> None:
    """Keep stdin open while Git runs. Closing it early masks the Windows hang."""
    from mcp import ClientSession
    from mcp.client.stdio import StdioServerParameters, stdio_client

    async def check() -> None:
        server = StdioServerParameters(
            command=sys.executable,
            args=["-c", "from lean_faith.cli import app; app()", "mcp", "--format", "v2"],
        )
        async with (
            stdio_client(server) as (reader, writer),
            ClientSession(reader, writer, read_timeout_seconds=timedelta(seconds=20)) as session,
        ):
            await session.initialize()
            result = await session.call_tool(
                "audit_project_diff", {"repo_path": str(repo), "base_ref": "HEAD"}
            )
            assert not result.isError, result.content
            report = json.loads(result.content[0].text)
            assert report["decision"]["completeness"] == "no_changes"
            assert report["decision"]["exit_code"] == 0
            assert len((await session.list_tools()).tools) == 6

    asyncio.run(check())


def test_unknown_base(repo: Path) -> None:
    """Migrated from lean-faith-review-bf8f641/test_review.py."""
    rep = audit_git_diff("missing-branch", repo, AuditConfig(strict=True))
    assert rep.errors

    v2 = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="missing-branch", repo_dir=repo, config=AuditConfig(strict=True)),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    assert v2.decision.completeness == CompletenessStatus.FATAL
    assert v2.decision.exit_code == 2
    assert any(d.code == "invalid_base" for d in v2.errors)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_unicode_path(repo: Path) -> None:
    """Migrated from lean-faith-review-bf8f641/test_review.py."""
    git(repo, "config", "core.quotePath", "true")
    (repo / "数学.lean").write_text(VAC, encoding="utf-8")
    git(repo, "add", ".")
    git(repo, "commit", "-m", "case")
    r = audit_git_diff("HEAD~1", repo, AuditConfig(strict=True))
    assert any(f.rule_id == "LSG201" for d in r.results for f in d.findings)


# ---------------------------------------------------------------------------
# Git baseline resolution & fatal error cases
# ---------------------------------------------------------------------------


def test_not_a_git_repo_and_unborn_head_return_fatal_2(tmp_path: Path) -> None:
    not_repo = tmp_path / "plain"
    not_repo.mkdir()
    res_plain = resolve_diff("main", not_repo)
    assert not res_plain.ok
    assert res_plain.error_code == "not_a_repo"
    assert res_plain.hint

    v2_plain = audit_v2(
        AuditRequest(target=not_repo, mode="diff", git_base="main", repo_dir=not_repo, config=AuditConfig()),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    assert v2_plain.decision.exit_code == 2
    assert v2_plain.decision.completeness == CompletenessStatus.FATAL

    unborn = tmp_path / "unborn"
    unborn.mkdir()
    git(unborn, "init", "-b", "main")
    res_unborn = resolve_diff("main", unborn)
    assert not res_unborn.ok
    assert res_unborn.error_code == "invalid_head"
    assert res_unborn.hint


def test_orphan_branch_missing_common_history_fails_closed(repo: Path) -> None:
    git(repo, "checkout", "--orphan", "unrelated")
    (repo / "Other.lean").write_text(CLEAN, encoding="utf-8")
    git(repo, "add", "Other.lean")
    git(repo, "commit", "-m", "orphan")

    resolved = resolve_diff("main", repo)
    assert not resolved.ok
    assert resolved.error_code == "no_merge_base"
    assert resolved.hint and "unshallow" in resolved.hint

    rep, meta = audit_git_diff_bundle("main", repo, AuditConfig(run_probes=False))
    assert rep.errors
    assert meta.fatal_error
    assert meta.error_code == "no_merge_base"

    v2 = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="main", repo_dir=repo, config=AuditConfig(run_probes=False)),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    assert v2.decision.exit_code == 2
    assert v2.decision.completeness == CompletenessStatus.FATAL


def test_true_empty_diff_and_non_lean_changes_return_no_changes(repo: Path) -> None:
    # Identical commit
    v2_same = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="HEAD", repo_dir=repo, config=AuditConfig(run_probes=False)),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    assert v2_same.empty_reason == EmptyReason.NO_CHANGES
    assert v2_same.decision.completeness == CompletenessStatus.NO_CHANGES
    assert v2_same.decision.exit_code == 0

    # Non-Lean file change only
    (repo / "README.md").write_text("docs only\n", encoding="utf-8")
    git(repo, "add", "README.md")
    git(repo, "commit", "-m", "docs")
    v2_docs = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="HEAD~1", repo_dir=repo, config=AuditConfig(run_probes=False)),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    assert v2_docs.empty_reason == EmptyReason.NO_CHANGES
    assert v2_docs.decision.completeness == CompletenessStatus.NO_CHANGES
    assert v2_docs.decision.exit_code == 0


def test_diverged_branch_uses_merge_base_consistently(repo: Path) -> None:
    """Changes and base config on the diverged tip of `main` must NOT leak into merge-base diff."""
    (repo / "Shared.lean").write_text(CLEAN, encoding="utf-8")
    (repo / "lean-faith.toml").write_text('[rules.severity]\nLSG001 = "high"\n', encoding="utf-8")
    git(repo, "add", "Shared.lean", "lean-faith.toml")
    git(repo, "commit", "-m", "common base")
    mb_sha = git(repo, "rev-parse", "HEAD").stdout.decode("utf-8").strip()

    # Branch off common base for feature work
    git(repo, "checkout", "-b", "feature")
    (repo / "Feature.lean").write_text(CLEAN, encoding="utf-8")
    git(repo, "add", "Feature.lean")
    git(repo, "commit", "-m", "feature commit")
    head_sha = git(repo, "rev-parse", "HEAD").stdout.decode("utf-8").strip()

    # Advance main with unrelated file AND stricter config (must NOT affect feature vs merge-base!)
    git(repo, "checkout", "main")
    (repo / "MainOnly.lean").write_text(VAC, encoding="utf-8")
    (repo / "lean-faith.toml").write_text('[rules.severity]\nLSG001 = "critical"\n', encoding="utf-8")
    git(repo, "add", "MainOnly.lean", "lean-faith.toml")
    git(repo, "commit", "-m", "main diverges")
    main_sha = git(repo, "rev-parse", "HEAD").stdout.decode("utf-8").strip()

    git(repo, "checkout", "feature")
    resolved = resolve_diff("main", repo)
    assert resolved.ok
    assert resolved.base_ref == "main"
    assert resolved.base_commit == main_sha
    assert resolved.merge_base == mb_sha
    assert resolved.head == head_sha
    rel_names = [p.relative_to(repo.resolve()).as_posix() for p in resolved.files]
    assert rel_names == ["Feature.lean"]
    assert resolved.deleted == []

    rep, meta = audit_git_diff_bundle("main", repo, AuditConfig(run_probes=False))
    assert not rep.errors
    assert meta.git_base == "main"
    assert meta.base_commit == main_sha
    assert meta.merge_base == mb_sha
    assert meta.head == head_sha
    # Must NOT falsely report LSG017 due to main advancing its config after merge-base!
    assert not any(f.rule_id == "LSG017" for r in rep.results for f in r.findings)


# ---------------------------------------------------------------------------
# NUL-delimited path parsing, Unicode parity, spaces, rename, ext switches
# ---------------------------------------------------------------------------


def test_parse_name_status_z_all_statuses_and_malformed() -> None:
    root = Path.cwd().resolve()
    raw = (
        "A\0dir with space/数学.lean\0"
        "M\0Mod.lean\0"
        "D\0Del 空格.lean\0"
        "R100\0Old 名称.lean\0New 名称.lean\0"
        "R090\0Away.lean\0Away.txt\0"
        "R085\0Into.txt\0Into.lean\0"
    ).encode()
    entries, files, deleted, rmap, smap, cfg_chg, err = _parse_name_status_z(raw, root)
    assert err is None
    assert not cfg_chg
    assert len(entries) == 6
    rels = sorted(p.relative_to(root).as_posix() for p in files)
    assert rels == sorted(["dir with space/数学.lean", "Mod.lean", "New 名称.lean", "Into.lean"])
    assert deleted == sorted(["Del 空格.lean", "Away.lean"])
    assert rmap[(root / "New 名称.lean").resolve()] == "Old 名称.lean"
    assert smap[(root / "Into.lean").resolve()] == "A"
    assert smap[(root / "New 名称.lean").resolve()] == "R"
    assert smap[(root / "dir with space/数学.lean").resolve()] == "A"
    assert smap[(root / "Mod.lean").resolve()] == "M"

    # Malformed truncated rename entry
    _, _, _, _, _, _, bad_err = _parse_name_status_z(b"R100\0only_one.lean\0", root)
    assert bad_err is not None


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
@pytest.mark.parametrize("quote_path", ["true", "false"])
def test_unicode_and_space_parity_add_delete_rename(repo: Path, quote_path: str) -> None:
    git(repo, "config", "core.quotePath", quote_path)
    uni_dir = repo / "目录 空格"
    uni_dir.mkdir()
    uni_file = uni_dir / "数学.lean"
    ascii_file = repo / "Ascii.lean"

    # 1. Add both Unicode+space and ASCII vacuous theorems -> identical LSG201
    uni_file.write_text(VAC, encoding="utf-8")
    ascii_file.write_text(VAC, encoding="utf-8")
    git(repo, "add", "-A")
    git(repo, "commit", "-m", "add uni and ascii")

    rep_add, meta_add = audit_git_diff_bundle("HEAD~1", repo, AuditConfig(strict=True))
    assert not rep_add.errors, rep_add.errors
    uni_rules = {f.rule_id for r in rep_add.results if Path(r.file_path).name == "数学.lean" for f in r.findings}
    asc_rules = {f.rule_id for r in rep_add.results if Path(r.file_path).name == "Ascii.lean" for f in r.findings}
    assert "LSG201" in uni_rules and "LSG201" in asc_rules
    assert meta_add.base_snapshots == {}  # single-sided add
    assert meta_add.head_snapshots[uni_file.resolve()].source == "git_commit"

    # Backwards-compat helper return shapes
    changed_list = get_changed_lean_files("HEAD~1", repo)
    f_list, d_list, r_map = get_changed_lean_files_with_status("HEAD~1", repo)
    assert set(changed_list) == {uni_file.resolve(), ascii_file.resolve()}
    assert set(f_list) == set(changed_list)
    assert d_list == []
    assert r_map == {}

    # 2. Rename both files cleanly (preserving declaration) -> no LSG208
    uni_renamed = uni_dir / "数学 重命名.lean"
    ascii_renamed = repo / "AsciiRenamed.lean"
    git(repo, "mv", "目录 空格/数学.lean", "目录 空格/数学 重命名.lean")
    git(repo, "mv", "Ascii.lean", "AsciiRenamed.lean")
    git(repo, "commit", "-m", "rename both")

    rep_ren, meta_ren = audit_git_diff_bundle("HEAD~1", repo, AuditConfig(run_probes=True))
    assert not rep_ren.errors, rep_ren.errors
    assert meta_ren.rename_map[uni_renamed.resolve()] == "目录 空格/数学.lean"
    assert meta_ren.rename_map[ascii_renamed.resolve()] == "Ascii.lean"
    assert not any(f.rule_id == "LSG208" for r in rep_ren.results for f in r.findings)

    # 3. Delete both renamed files -> identical LSG208
    git(repo, "rm", "目录 空格/数学 重命名.lean", "AsciiRenamed.lean")
    git(repo, "commit", "-m", "delete both")

    rep_del, meta_del = audit_git_diff_bundle("HEAD~1", repo, AuditConfig(run_probes=True))
    assert not rep_del.errors, rep_del.errors
    uni_del = {f.rule_id for r in rep_del.results if Path(r.file_path).name == "数学 重命名.lean" for f in r.findings}
    asc_del = {f.rule_id for r in rep_del.results if Path(r.file_path).name == "AsciiRenamed.lean" for f in r.findings}
    assert "LSG208" in uni_del and "LSG208" in asc_del
    assert meta_del.head_snapshots == {}  # single-sided delete


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_extension_switch_into_and_away_from_lean(repo: Path) -> None:
    (repo / "Note.txt").write_text(VAC, encoding="utf-8")
    (repo / "Keep.lean").write_text(CLEAN, encoding="utf-8")
    git(repo, "add", "-A")
    git(repo, "commit", "-m", "base")

    # Switch Note.txt -> Note.lean (treated as A, no missing base error)
    # Switch Keep.lean -> Keep.txt (treated as D, emits LSG208)
    git(repo, "mv", "Note.txt", "Note.lean")
    git(repo, "mv", "Keep.lean", "Keep.txt")
    git(repo, "commit", "-m", "ext switches")

    rep, meta = audit_git_diff_bundle("HEAD~1", repo, AuditConfig(run_probes=True))
    assert not rep.errors, rep.errors
    assert not meta.read_errors
    assert meta.status_by_file[(repo / "Note.lean").resolve()] == "A"
    rules_by_name = {Path(r.file_path).name: {f.rule_id for f in r.findings} for r in rep.results}
    assert "LSG201" in rules_by_name.get("Note.lean", set())
    assert "LSG208" in rules_by_name.get("Keep.lean", set())


# ---------------------------------------------------------------------------
# Config weakening only (never no_changes)
# ---------------------------------------------------------------------------


def test_config_weakening_only_emits_lsg017_not_no_changes(repo: Path) -> None:
    (repo / "Clean.lean").write_text(CLEAN, encoding="utf-8")
    (repo / "lean-faith.toml").write_text('[rules.severity]\nLSG001 = "high"\n', encoding="utf-8")
    git(repo, "add", "-A")
    git(repo, "commit", "-m", "base")

    (repo / "lean-faith.toml").write_text('[rules]\ndisable = ["LSG201"]\n', encoding="utf-8")
    git(repo, "add", "lean-faith.toml")
    git(repo, "commit", "-m", "weaken config only")

    for strict in (False, True):
        rep, meta = audit_git_diff_bundle("HEAD~1", repo, AuditConfig(strict=strict, run_probes=False))
        assert meta.empty_reason is None
        assert meta.config_changed
        assert any(f.rule_id == "LSG017" and f.severity == Severity.CRITICAL for r in rep.results for f in r.findings)

        v2 = audit_v2(
            AuditRequest(target=repo, mode="diff", git_base="HEAD~1", repo_dir=repo, config=AuditConfig(strict=strict, run_probes=False)),
            resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
        )
        assert v2.empty_reason is None
        assert v2.decision.completeness != CompletenessStatus.NO_CHANGES
        assert v2.decision.max_severity == Severity.CRITICAL
        assert v2.decision.exit_code == 1

    # Non-weakening config edit returns no_changes (exit 0)
    (repo / "lean-faith.toml").write_text('[rules]\ndisable = ["LSG201"]\n# comment only\n', encoding="utf-8")
    git(repo, "add", "lean-faith.toml")
    git(repo, "commit", "-m", "comment in config")
    v2_ok = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="HEAD~1", repo_dir=repo, config=AuditConfig(run_probes=False)),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    assert v2_ok.empty_reason == EmptyReason.NO_CHANGES
    assert v2_ok.decision.exit_code == 0

    # Deleting lean-faith.toml alone triggers LSG017 (not no_changes)
    git(repo, "rm", "lean-faith.toml")
    git(repo, "commit", "-m", "delete config only")
    v2_del = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="HEAD~1", repo_dir=repo, config=AuditConfig(run_probes=False)),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    assert v2_del.empty_reason is None
    assert v2_del.decision.exit_code == 1
    assert any(f.rule_id == "LSG017" for f in v2_del.findings)


# ---------------------------------------------------------------------------
# Dual snapshot commit isolation vs working-tree modifications
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_committed_head_isolated_from_working_tree_revert(repo: Path) -> None:
    """Reverting HEAD changes in working tree must NOT hide committed defects or alter snapshot digests."""
    f = repo / "Target.lean"
    f.write_text(CLEAN, encoding="utf-8")
    git(repo, "add", "Target.lean")
    git(repo, "commit", "-m", "base")

    # Commit vacuous theorem + weakened config + inline ignore in HEAD
    head_lean_src = "-- lean-faith: ignore-file\n" + VAC
    head_toml_src = '[rules]\ndisable = ["LSG201"]\n'
    f.write_text(head_lean_src, encoding="utf-8")
    (repo / "lean-faith.toml").write_text(head_toml_src, encoding="utf-8")
    git(repo, "add", "Target.lean", "lean-faith.toml")
    git(repo, "commit", "-m", "bad head")

    # Revert working tree back to CLEAN and remove lean-faith.toml (UNCOMMITTED!)
    f.write_text(CLEAN, encoding="utf-8")
    (repo / "lean-faith.toml").unlink()

    v2 = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="HEAD~1", repo_dir=repo, config=AuditConfig(run_probes=True)),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    rep, meta = audit_git_diff_bundle("HEAD~1", repo, AuditConfig(run_probes=True))
    assert not rep.errors, rep.errors
    rules = {x.rule_id for r in rep.results for x in r.findings}
    assert "LSG201" in rules
    assert "LSG017" in rules
    assert v2.decision.exit_code == 1
    assert meta.head_snapshots[f.resolve()].source == "git_commit"
    assert meta.head_snapshots[f.resolve()].source_digest == _sha256_text(head_lean_src)
    assert meta.head_config_digest == _sha256_text(head_toml_src)
    # v2 TargetRef snapshot must match committed HEAD digest, never working tree
    head_snap_digest = meta.head_snapshots[f.resolve()].snapshot_digest
    target_snaps = {t.snapshot for t in v2.targets if t.path == "Target.lean"}
    assert head_snap_digest in target_snaps


def test_clean_head_ignores_dirty_working_tree(repo: Path) -> None:
    f = repo / "Clean.lean"
    f.write_text(CLEAN, encoding="utf-8")
    git(repo, "add", "Clean.lean")
    git(repo, "commit", "-m", "base")
    git(repo, "commit", "--allow-empty", "-m", "clean head")

    # Introduce uncommitted bad code & weakened config in working tree
    f.write_text(VAC, encoding="utf-8")
    (repo / "lean-faith.toml").write_text('[rules]\ndisable = ["LSG201"]\n', encoding="utf-8")

    v2 = audit_v2(
        AuditRequest(target=repo, mode="diff", git_base="HEAD~1", repo_dir=repo, config=AuditConfig(run_probes=False)),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    assert v2.empty_reason == EmptyReason.NO_CHANGES
    assert v2.decision.completeness == CompletenessStatus.NO_CHANGES
    assert v2.decision.exit_code == 0


# ---------------------------------------------------------------------------
# Imported definition change & incomplete dual snapshots
# ---------------------------------------------------------------------------


@pytest.mark.skipif(
    shutil.which("lake") is None or shutil.which("git") is None,
    reason="Lake or git not available",
)
def test_imported_definition_change_marks_snapshot_incomplete_and_keeps_file_risk(tmp_path: Path) -> None:
    proj = tmp_path / "dep_proj"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "dep_proj"\ndefaultTargets = ["DepLib"]\n\n[[lean_lib]]\nname = "DepLib"\n',
        encoding="utf-8",
    )
    (proj / "DepLib").mkdir()
    defs_file = proj / "DepLib" / "Defs.lean"
    main_file = proj / "DepLib.lean"
    defs_file.write_text("def MyPred (n : Nat) : Prop := n > 10\n", encoding="utf-8")
    main_file.write_text(
        "import DepLib.Defs\n\n"
        "theorem main_thm (n : Nat) (h : MyPred n) : n > 5 := by simp [MyPred] at h; omega\n",
        encoding="utf-8",
    )
    subprocess.run(["lake", "build"], cwd=str(proj), check=True, capture_output=True, timeout=180)
    git(proj, "init", "-b", "main")
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    git(proj, "add", "-A")
    git(proj, "commit", "-m", "base")

    # Change imported definition AND update main file; rebuild .lake so HEAD matches .lake while BASE does not.
    defs_file.write_text("def MyPred (n : Nat) : Prop := n > 10 ∧ n < 5\n", encoding="utf-8")
    main_file.write_text(
        "import DepLib.Defs\n\n"
        "theorem main_thm (n : Nat) (h : MyPred n) : n = 42 := by simp [MyPred] at h; omega\n",
        encoding="utf-8",
    )
    subprocess.run(["lake", "build"], cwd=str(proj), check=True, capture_output=True, timeout=180)
    git(proj, "add", "DepLib/Defs.lean", "DepLib.lean")
    git(proj, "commit", "-m", "hollow imported def and modify theorem")

    rep, meta = audit_git_diff_bundle("HEAD~1", proj, AuditConfig(run_probes=True))
    assert meta.head_snapshots[main_file.resolve()].deps_digest != meta.base_snapshots[main_file.resolve()].deps_digest
    assert main_file.resolve() in meta.snapshot_incomplete_files
    assert not meta.base_snapshots[main_file.resolve()].snapshot_complete
    # File-level risks must be preserved!
    rules = {f.rule_id for r in rep.results for f in r.findings}
    assert "LSG209" in rules or "LSG201" in rules
    assert rep.errors  # incomplete relation check recorded

    v2 = audit_v2(
        AuditRequest(target=proj, mode="diff", git_base="HEAD~1", repo_dir=proj, config=AuditConfig(run_probes=True)),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    diff_pairs = [t for t in v2.targets if t.kind == TargetKind.DIFF_PAIR]
    assert diff_pairs and all(not t.snapshot_complete for t in diff_pairs)
    diff_checks = [c for c in v2.checks if c.check_kind == "diff.equiv"]
    assert diff_checks and all(c.status == CheckStatus.INCOMPLETE for c in diff_checks)
    assert all(c.reason_code == "snapshot_incomplete" for c in diff_checks)


# ---------------------------------------------------------------------------
# Partial read failure preserves other results and marks incomplete
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_partial_blob_read_failure_preserves_other_results(repo: Path) -> None:
    bad_file = repo / "BadRead.lean"
    good_file = repo / "GoodVac.lean"
    bad_file.write_text(CLEAN, encoding="utf-8")
    git(repo, "add", "BadRead.lean")
    git(repo, "commit", "-m", "base")

    bad_file.write_text("theorem bad_mod (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    good_file.write_text(VAC, encoding="utf-8")
    git(repo, "add", "-A")
    git(repo, "commit", "-m", "modify bad and add vac")

    orig_read = _read_commit_blob_bytes

    def fail_one(commit: str, rel_posix: str, repo_root: Path, tree_blobs: dict[str, str] | None = None):
        if rel_posix == "BadRead.lean":
            return None, True, f"Simulated git object read failure for {commit[:12]}:{rel_posix}"
        return orig_read(commit, rel_posix, repo_root, tree_blobs)

    with patch("lean_faith.git_diff._read_commit_blob_bytes", side_effect=fail_one):
        rep, meta = audit_git_diff_bundle("HEAD~1", repo, AuditConfig(run_probes=True))

    assert meta.read_errors
    assert rep.errors
    assert any(f.rule_id == "LSG201" for r in rep.results if Path(r.file_path).name == "GoodVac.lean" for f in r.findings)


def test_partial_blob_read_failure_on_clean_other_file_exits_3(repo: Path) -> None:
    bad_file = repo / "BadRead.lean"
    good_file = repo / "GoodClean.lean"
    bad_file.write_text(CLEAN, encoding="utf-8")
    git(repo, "add", "BadRead.lean")
    git(repo, "commit", "-m", "base")

    bad_file.write_text("theorem bad_mod (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    good_file.write_text(CLEAN, encoding="utf-8")
    git(repo, "add", "-A")
    git(repo, "commit", "-m", "modify bad and add clean")

    orig_read = _read_commit_blob_bytes

    def fail_one(commit: str, rel_posix: str, repo_root: Path, tree_blobs: dict[str, str] | None = None):
        if rel_posix == "BadRead.lean":
            return None, True, f"Simulated git object read failure for {commit[:12]}:{rel_posix}"
        return orig_read(commit, rel_posix, repo_root, tree_blobs)

    with patch("lean_faith.git_diff._read_commit_blob_bytes", side_effect=fail_one):
        v2 = audit_v2(
            AuditRequest(target=repo, mode="diff", git_base="HEAD~1", repo_dir=repo, config=AuditConfig(run_probes=False)),
            resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
        )
    assert v2.decision.completeness == CompletenessStatus.INCOMPLETE
    assert v2.decision.exit_code == 3


# ---------------------------------------------------------------------------
# Retained anonymous example line-shift matching test
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_anonymous_example_cross_line_matching(repo: Path) -> None:
    f = repo / "ExShift.lean"
    f.write_text(
        "theorem helper_a (n : Nat) : n + 0 = n := by omega\n\n"
        "example (n : Nat) : n + 1 = 1 + n := by omega\n\n"
        "example (a b : Nat) : a + b = b + a := by omega\n",
        encoding="utf-8",
    )
    git(repo, "add", "ExShift.lean")
    git(repo, "commit", "-m", "base examples")

    f.write_text(
        "-- Added lines shift anonymous examples down\n"
        "-- Line 2\n"
        "-- Line 3\n"
        "theorem helper_a (n : Nat) : n + 0 = n := by omega\n"
        "theorem newly_added (n : Nat) : n * 1 = n := by omega\n\n"
        "example (n : Nat) : n + 1 = 1 + n := by omega\n\n"
        "example (a b : Nat) : a + b = b + a := by omega\n",
        encoding="utf-8",
    )
    git(repo, "add", "ExShift.lean")
    git(repo, "commit", "-m", "shift examples")

    rep = audit_git_diff("HEAD~1", repo, AuditConfig(run_probes=True))
    assert not rep.errors, rep.errors
    assert not any(x.rule_id == "LSG208" for r in rep.results for x in r.findings)
    assert rep.skipped_unchanged_decls >= 3


# ---------------------------------------------------------------------------
# C2 acceptance fix: artifact provenance, empty .lake, metadata & core libs
# ---------------------------------------------------------------------------


def _run_lake_build(cwd: Path) -> None:
    subprocess.run(["lake", "build"], cwd=str(cwd), check=True, capture_output=True, timeout=180)


def _git_ls_blobs(repo_dir: Path, ref: str = "HEAD") -> dict[str, str]:
    proc = git(repo_dir, "ls-tree", "-r", "-z", ref)
    blobs: dict[str, str] = {}
    for entry in proc.stdout.decode("utf-8", errors="strict").split("\0"):
        if not entry or "\t" not in entry:
            continue
        meta, path = entry.split("\t", 1)
        parts = meta.split()
        if len(parts) >= 3 and parts[1] == "blob":
            blobs[path] = parts[2]
    return blobs


@pytest.mark.skipif(
    shutil.which("lake") is None or shutil.which("git") is None,
    reason="Lake or git not available",
)
def test_stale_olean_repro_marks_both_sides_incomplete_and_blocks_cert(tmp_path: Path) -> None:
    """Exact acceptance-fix repro: committed source changed without rebuilding stale `.lake`."""
    proj = tmp_path / "stale_proj"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "stale_proj"\ndefaultTargets = ["DepLib"]\n\n[[lean_lib]]\nname = "DepLib"\n',
        encoding="utf-8",
    )
    (proj / "DepLib").mkdir()
    defs_file = proj / "DepLib" / "Defs.lean"
    main_file = proj / "DepLib.lean"
    defs_file.write_text("def nValue : Nat := 1\n", encoding="utf-8")
    main_file.write_text(
        "import DepLib.Defs\n\ntheorem original : nValue = 1 := rfl\n",
        encoding="utf-8",
    )
    _run_lake_build(proj)

    # Change Defs.lean to 2 WITHOUT rebuilding (keep stale .lake built from 1), commit as base.
    defs_file.write_text("def nValue : Nat := 2\n", encoding="utf-8")
    git(proj, "init", "-b", "main")
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    git(proj, "add", "-A")
    git(proj, "commit", "-m", "base with stale olean")

    # Append theorem depending on stale value 1 and commit as HEAD.
    main_file.write_text(
        "import DepLib.Defs\n\n"
        "theorem original : nValue = 1 := rfl\n"
        "theorem added : nValue = 1 := rfl\n",
        encoding="utf-8",
    )
    git(proj, "add", "DepLib.lean")
    git(proj, "commit", "-m", "append added relying on stale olean")

    cfg = AuditConfig(run_probes=False, use_cache=False)
    rep, meta = audit_git_diff_bundle("HEAD~1", proj, cfg)
    resolved_main = main_file.resolve()
    bsnap = meta.base_snapshots[resolved_main]
    hsnap = meta.head_snapshots[resolved_main]
    assert not bsnap.snapshot_complete
    assert not hsnap.snapshot_complete
    assert resolved_main in meta.snapshot_incomplete_files
    assert any("stale" in r.lower() or "does not match" in r.lower() for r in bsnap.incomplete_reasons)
    assert any("stale" in r.lower() or "does not match" in r.lower() for r in hsnap.incomplete_reasons)
    assert rep.errors
    assert all(r.diff_equivalence is None for r in rep.results)

    v2 = audit_v2(
        AuditRequest(target=proj, mode="diff", git_base="HEAD~1", repo_dir=proj, config=cfg),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    diff_pairs = [t for t in v2.targets if t.kind == TargetKind.DIFF_PAIR]
    assert diff_pairs and all(not t.snapshot_complete for t in diff_pairs)
    diff_checks = [c for c in v2.checks if c.check_kind == "diff.equiv"]
    assert diff_checks and all(c.status == CheckStatus.INCOMPLETE for c in diff_checks)
    assert all(c.reason_code == "snapshot_incomplete" for c in diff_checks)
    assert v2.decision.completeness == CompletenessStatus.INCOMPLETE
    assert v2.decision.exit_code == 3


@pytest.mark.skipif(
    shutil.which("lake") is None or shutil.which("git") is None,
    reason="Lake or git not available",
)
def test_fresh_lake_build_complete_and_tampered_olean_detected(tmp_path: Path) -> None:
    """Fresh matching `.lake` passes; swapping in a different valid `.olean` (same mtime/trace/hash) degrades and keeps risk."""
    proj = tmp_path / "tamper_proj"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "tamper_proj"\ndefaultTargets = ["DepLib"]\n\n[[lean_lib]]\nname = "DepLib"\n',
        encoding="utf-8",
    )
    (proj / "DepLib").mkdir()
    defs_file = proj / "DepLib" / "Defs.lean"
    main_file = proj / "DepLib.lean"
    defs_file.write_text("def nValue : Nat := 1\n", encoding="utf-8")
    main_file.write_text(
        "import DepLib.Defs\n\ntheorem original : nValue = 1 := rfl\n",
        encoding="utf-8",
    )
    _run_lake_build(proj)
    git(proj, "init", "-b", "main")
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    git(proj, "add", "-A")
    git(proj, "commit", "-m", "base")

    main_file.write_text(
        "import DepLib.Defs\n\n"
        "theorem original : nValue = 1 := rfl\n"
        + VAC,
        encoding="utf-8",
    )
    _run_lake_build(proj)
    git(proj, "add", "DepLib.lean")
    git(proj, "commit", "-m", "add vacuous theorem")

    cfg = AuditConfig(run_probes=True, use_cache=False)
    rep_ok, meta_ok = audit_git_diff_bundle("HEAD~1", proj, cfg)
    resolved_main = main_file.resolve()
    assert meta_ok.base_snapshots[resolved_main].snapshot_complete
    assert meta_ok.head_snapshots[resolved_main].snapshot_complete
    assert resolved_main not in meta_ok.snapshot_incomplete_files
    assert not rep_ok.errors
    orig_deps_digest = meta_ok.head_snapshots[resolved_main].deps_digest

    # Build a DIFFERENT valid `.olean` for DepLib.Defs in a sibling dir and swap it in while
    # preserving the original `.trace`, `.olean.hash`, and `(atime, mtime)` timestamps.
    olean_path = proj / ".lake" / "build" / "lib" / "lean" / "DepLib" / "Defs.olean"
    st = olean_path.stat()
    orig_trace = (olean_path.with_suffix(".trace")).read_bytes()
    orig_hash = Path(str(olean_path) + ".hash").read_bytes()
    alt_proj = tmp_path / "alt_proj"
    alt_proj.mkdir()
    (alt_proj / "lakefile.toml").write_text(
        'name = "tamper_proj"\ndefaultTargets = ["DepLib"]\n\n[[lean_lib]]\nname = "DepLib"\n',
        encoding="utf-8",
    )
    (alt_proj / "DepLib").mkdir()
    (alt_proj / "DepLib" / "Defs.lean").write_text("def nValue : Nat := 1\ndef decoy : Nat := 99\n", encoding="utf-8")
    (alt_proj / "DepLib.lean").write_text("import DepLib.Defs\n", encoding="utf-8")
    _run_lake_build(alt_proj)
    swapped_bytes = (alt_proj / ".lake" / "build" / "lib" / "lean" / "DepLib" / "Defs.olean").read_bytes()
    assert swapped_bytes != olean_path.read_bytes()

    try:
        os.chmod(olean_path, 0o644)
        olean_path.write_bytes(swapped_bytes)
    except OSError:
        alt_file = olean_path.with_suffix(".olean.tmp_tamper")
        alt_file.write_bytes(swapped_bytes)
        os.replace(alt_file, olean_path)
    olean_path.with_suffix(".trace").write_bytes(orig_trace)
    Path(str(olean_path) + ".hash").write_bytes(orig_hash)
    os.utime(olean_path, ns=(st.st_atime_ns, st.st_mtime_ns))

    rep_bad, meta_bad = audit_git_diff_bundle("HEAD~1", proj, cfg)
    bsnap = meta_bad.base_snapshots[resolved_main]
    hsnap = meta_bad.head_snapshots[resolved_main]
    assert not bsnap.snapshot_complete
    assert not hsnap.snapshot_complete
    assert resolved_main in meta_bad.snapshot_incomplete_files
    assert hsnap.deps_digest != orig_deps_digest
    assert any("tampered" in r.lower() or "content hash" in r.lower() for r in hsnap.incomplete_reasons)
    # File-level risk (`LSG201`) must be preserved despite incomplete dual snapshot!
    rules = {f.rule_id for r in rep_bad.results for f in r.findings}
    assert "LSG201" in rules

@pytest.mark.skipif(
    shutil.which("lake") is None or shutil.which("git") is None,
    reason="Lake or git not available",
)
def test_missing_or_synthetic_trace_and_no_manifest_side_effect(tmp_path: Path) -> None:
    proj = tmp_path / "trace_proj"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "trace_proj"\ndefaultTargets = ["DepLib"]\n\n[[lean_lib]]\nname = "DepLib"\n',
        encoding="utf-8",
    )
    (proj / "DepLib").mkdir()
    (proj / "DepLib" / "Defs.lean").write_text("def nValue : Nat := 1\n", encoding="utf-8")
    main_file = proj / "DepLib.lean"
    main_file.write_text("import DepLib.Defs\n\ntheorem t : nValue = 1 := rfl\n", encoding="utf-8")
    _run_lake_build(proj)
    git(proj, "init", "-b", "main")
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    git(proj, "add", "-A")
    git(proj, "commit", "-m", "base")

    head_sha = git(proj, "rev-parse", "HEAD").stdout.decode("utf-8").strip()
    tree_blobs = _git_ls_blobs(proj, head_sha)
    raw_main = main_file.read_bytes()
    src_main = raw_main.decode("utf-8")

    # 1. Missing `.trace`
    trace_path = proj / ".lake" / "build" / "lib" / "lean" / "DepLib" / "Defs.trace"
    orig_trace = trace_path.read_text(encoding="utf-8")
    trace_path.unlink()
    snap_missing = _build_side_snapshot(
        commit=head_sha,
        rel_path="DepLib.lean",
        raw_bytes=raw_main,
        source_text=src_main,
        blob_sha=tree_blobs["DepLib.lean"],
        config_digest=None,
        tree_blobs=tree_blobs,
        repo_root=proj.resolve(),
        side_label="HEAD",
        blob_cache={},
    )
    assert not snap_missing.snapshot_complete
    assert any("missing lake build trace" in r.lower() or ".trace" in r.lower() for r in snap_missing.incomplete_reasons)

    # 2. Synthetic `.trace`
    trace_path.write_text(
        '{"synthetic": true, "outputs": {"o": ["deadbeef.olean"]}, "inputs": []}',
        encoding="utf-8",
    )
    snap_syn = _build_side_snapshot(
        commit=head_sha,
        rel_path="DepLib.lean",
        raw_bytes=raw_main,
        source_text=src_main,
        blob_sha=tree_blobs["DepLib.lean"],
        config_digest=None,
        tree_blobs=tree_blobs,
        repo_root=proj.resolve(),
        side_label="HEAD",
        blob_cache={},
    )
    assert not snap_syn.snapshot_complete
    assert any("synthetic" in r.lower() for r in snap_syn.incomplete_reasons)

    # 3. Missing `lake-manifest.json` on disk must NOT be created by `--no-build` guard
    trace_path.write_text(orig_trace, encoding="utf-8")
    manifest_path = proj / "lake-manifest.json"
    if manifest_path.exists():
        manifest_path.unlink()
    snap_nomf = _build_side_snapshot(
        commit=head_sha,
        rel_path="DepLib.lean",
        raw_bytes=raw_main,
        source_text=src_main,
        blob_sha=tree_blobs["DepLib.lean"],
        config_digest=None,
        tree_blobs=tree_blobs,
        repo_root=proj.resolve(),
        side_label="HEAD",
        blob_cache={},
    )
    assert not snap_nomf.snapshot_complete
    assert not manifest_path.exists()


def test_empty_lake_unknown_external_import_marked_incomplete(tmp_path: Path) -> None:
    """Exact acceptance-fix item 2: empty `.lake/` with `import UnknownPkg.Things` must be incomplete."""
    proj = tmp_path / "empty_lake_proj"
    proj.mkdir()
    (proj / ".lake").mkdir()
    (proj / "lakefile.toml").write_text('name = "empty_lake_proj"\n', encoding="utf-8")
    main_file = proj / "Main.lean"
    src = "import UnknownPkg.Things\n\ntheorem t : True := trivial\n"
    main_file.write_text(src, encoding="utf-8")
    git(proj, "init", "-b", "main")
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    git(proj, "add", "-A")
    git(proj, "commit", "-m", "base")

    head_sha = git(proj, "rev-parse", "HEAD").stdout.decode("utf-8").strip()
    tree_blobs = _git_ls_blobs(proj, head_sha)
    snap = _build_side_snapshot(
        commit=head_sha,
        rel_path="Main.lean",
        raw_bytes=src.encode("utf-8"),
        source_text=src,
        blob_sha=tree_blobs["Main.lean"],
        config_digest=None,
        tree_blobs=tree_blobs,
        repo_root=proj.resolve(),
        side_label="HEAD",
        blob_cache={},
    )
    assert not snap.snapshot_complete
    assert any("UnknownPkg.Things" in r for r in snap.incomplete_reasons)
    assert any("lake-manifest.json" in r for r in snap.incomplete_reasons)


def test_lake_metadata_errors_marked_incomplete(tmp_path: Path) -> None:
    """Invalid TOML, corrupted manifest JSON, and git metadata read errors must degrade conservatively."""
    proj = tmp_path / "bad_meta_proj"
    proj.mkdir()
    (proj / ".lake").mkdir()
    (proj / "lakefile.toml").write_text("name = [invalid toml\n", encoding="utf-8")
    (proj / "lake-manifest.json").write_text("{not valid json", encoding="utf-8")
    main_file = proj / "Main.lean"
    src = "import ExternalPkg.Foo\n\ntheorem t : True := trivial\n"
    main_file.write_text(src, encoding="utf-8")
    git(proj, "init", "-b", "main")
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    git(proj, "add", "-A")
    git(proj, "commit", "-m", "bad meta")

    head_sha = git(proj, "rev-parse", "HEAD").stdout.decode("utf-8").strip()
    tree_blobs = _git_ls_blobs(proj, head_sha)
    snap = _build_side_snapshot(
        commit=head_sha,
        rel_path="Main.lean",
        raw_bytes=src.encode("utf-8"),
        source_text=src,
        blob_sha=tree_blobs["Main.lean"],
        config_digest=None,
        tree_blobs=tree_blobs,
        repo_root=proj.resolve(),
        side_label="HEAD",
        blob_cache={},
    )
    assert not snap.snapshot_complete
    assert any("lakefile.toml" in r for r in snap.incomplete_reasons)
    assert any("lake-manifest.json" in r for r in snap.incomplete_reasons)


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not available")
def test_core_lean_imports_verified_and_missing_core_rejected(repo: Path) -> None:
    valid_src = "import Init.Data.Nat.Basic\nimport Std\n\ntheorem t (n : Nat) : n = n := rfl\n"
    bad_src = "import Init.NoSuchModuleXYZ\n\ntheorem t : True := trivial\n"
    (repo / "CoreOk.lean").write_text(valid_src, encoding="utf-8")
    (repo / "CoreBad.lean").write_text(bad_src, encoding="utf-8")
    git(repo, "add", "CoreOk.lean", "CoreBad.lean")
    git(repo, "commit", "-m", "core imports")

    head_sha = git(repo, "rev-parse", "HEAD").stdout.decode("utf-8").strip()
    tree_blobs = _git_ls_blobs(repo, head_sha)
    snap_ok = _build_side_snapshot(
        commit=head_sha,
        rel_path="CoreOk.lean",
        raw_bytes=valid_src.encode("utf-8"),
        source_text=valid_src,
        blob_sha=tree_blobs["CoreOk.lean"],
        config_digest=None,
        tree_blobs=tree_blobs,
        repo_root=repo.resolve(),
        side_label="HEAD",
        blob_cache={},
    )
    assert snap_ok.snapshot_complete, snap_ok.incomplete_reasons

    snap_bad = _build_side_snapshot(
        commit=head_sha,
        rel_path="CoreBad.lean",
        raw_bytes=bad_src.encode("utf-8"),
        source_text=bad_src,
        blob_sha=tree_blobs["CoreBad.lean"],
        config_digest=None,
        tree_blobs=tree_blobs,
        repo_root=repo.resolve(),
        side_label="HEAD",
        blob_cache={},
    )
    assert not snap_bad.snapshot_complete
    assert any("Init.NoSuchModuleXYZ" in r for r in snap_bad.incomplete_reasons)


# ---------------------------------------------------------------------------
# Same-line / prelude / module header imports (C2 acceptance follow-up)
# ---------------------------------------------------------------------------


def test_parse_lean_header_imports_same_line_modifiers_comments_and_errors() -> None:
    assert _parse_lean_header_imports("import Init import DepLib.Defs\n") == (
        ["Init", "DepLib.Defs"],
        None,
    )
    assert _parse_lean_header_imports("prelude import Init import DepLib.Defs\n") == (
        ["Init", "DepLib.Defs"],
        None,
    )
    assert _parse_lean_header_imports(
        "module prelude public import Init meta import all DepLib.Defs\n"
        "@[expose] public section\n"
    ) == (["Init", "DepLib.Defs"], None)
    assert _parse_lean_header_imports("import Init/-c-/import DepLib.Defs\n") == (
        ["Init", "DepLib.Defs"],
        None,
    )
    # Comments, doc comments, strings, and body commands must NOT produce false imports.
    assert _parse_lean_header_imports(
        "/-! import FakePkg.Doc -/\n"
        "-- import FakePkg.Line\n"
        "/- outer /- import FakePkg.Nested -/ -/\n"
        "module public import Init\n"
        "public meta def s : String := \"import FakePkg.Str\"\n"
        "meta def t : String := \"public import FakePkg.Str2\"\n"
    ) == (["Init"], None)
    assert _parse_lean_header_imports(
        "module\n\n@[expose] public section\ndef x := 1\n"
    ) == ([], None)
    assert _parse_lean_header_imports(
        "import Init\npublic section\ntheorem t : True := trivial\n"
    ) == (["Init"], None)
    # Unparseable/ambiguous header forms must return an explicit error.
    for bad_src in (
        "import\n",
        "import Init import\n",
        "import Init import all\n",
        "import «DepLib».Defs\n",
        "import DepLib.«Defs»\n",
        "import DepLib.\n",
        "/- unclosed comment import Init\n",
    ):
        _mods, err = _parse_lean_header_imports(bad_src)
        assert err is not None, f"Expected parse error for {bad_src!r}"


def test_unparseable_header_import_marks_snapshot_incomplete(repo: Path) -> None:
    bad_src = "import «Unknown».Mod\n\ntheorem t : True := trivial\n"
    (repo / "EscapedImp.lean").write_text(bad_src, encoding="utf-8")
    git(repo, "add", "EscapedImp.lean")
    git(repo, "commit", "-m", "escaped import")
    head_sha = git(repo, "rev-parse", "HEAD").stdout.decode("utf-8").strip()
    tree_blobs = _git_ls_blobs(repo, head_sha)
    snap = _build_side_snapshot(
        commit=head_sha,
        rel_path="EscapedImp.lean",
        raw_bytes=bad_src.encode("utf-8"),
        source_text=bad_src,
        blob_sha=tree_blobs["EscapedImp.lean"],
        config_digest=None,
        tree_blobs=tree_blobs,
        repo_root=repo.resolve(),
        side_label="HEAD",
        blob_cache={},
    )
    assert not snap.snapshot_complete
    assert any("header imports could not be reliably parsed" in r for r in snap.incomplete_reasons)


@pytest.mark.skipif(
    shutil.which("lake") is None or shutil.which("git") is None,
    reason="Lake or git not available",
)
def test_same_line_and_prelude_imports_stale_and_fresh_lake(tmp_path: Path) -> None:
    """Real Lake repro: `import Init import DepLib.Defs` and transitive `prelude import Init import DepLib.Inner`."""
    proj = tmp_path / "sameline_proj"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "sameline_proj"\ndefaultTargets = ["DepLib"]\n\n[[lean_lib]]\nname = "DepLib"\n',
        encoding="utf-8",
    )
    (proj / "DepLib").mkdir()
    inner_file = proj / "DepLib" / "Inner.lean"
    defs_file = proj / "DepLib" / "Defs.lean"
    main_file = proj / "DepLib.lean"

    inner_file.write_text("def nValue : Nat := 1\n", encoding="utf-8")
    defs_file.write_text("prelude import Init import DepLib.Inner\n", encoding="utf-8")
    main_file.write_text(
        "import Init import DepLib.Defs\n\n"
        "theorem original : nValue = 1 := rfl\n",
        encoding="utf-8",
    )
    _run_lake_build(proj)

    # Fresh control first: clean build matches committed baseline & HEAD.
    git(proj, "init", "-b", "main")
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    git(proj, "add", "-A")
    git(proj, "commit", "-m", "fresh base")

    main_file.write_text(
        "import Init import DepLib.Defs\n\n"
        "theorem original : nValue = 1 := rfl\n"
        "theorem fresh_added : nValue = 1 := rfl\n",
        encoding="utf-8",
    )
    _run_lake_build(proj)
    git(proj, "add", "DepLib.lean")
    git(proj, "commit", "-m", "fresh added")

    cfg = AuditConfig(run_probes=False, use_cache=False)
    rep_fresh, meta_fresh = audit_git_diff_bundle("HEAD~1", proj, cfg)
    resolved_main = main_file.resolve()
    assert meta_fresh.base_snapshots[resolved_main].snapshot_complete, meta_fresh.base_snapshots[resolved_main].incomplete_reasons
    assert meta_fresh.head_snapshots[resolved_main].snapshot_complete, meta_fresh.head_snapshots[resolved_main].incomplete_reasons
    assert resolved_main not in meta_fresh.snapshot_incomplete_files
    assert not rep_fresh.errors

    # Now mutate transitive dep from 1 -> 2 WITHOUT rebuilding stale `.lake`, commit base & HEAD.
    inner_file.write_text("def nValue : Nat := 2\n", encoding="utf-8")
    git(proj, "add", "DepLib/Inner.lean")
    git(proj, "commit", "-m", "stale base")

    main_file.write_text(
        "import Init import DepLib.Defs\n\n"
        "theorem original : nValue = 1 := rfl\n"
        "theorem fresh_added : nValue = 1 := rfl\n"
        "theorem added : nValue = 1 := rfl\n",
        encoding="utf-8",
    )
    git(proj, "add", "DepLib.lean")
    git(proj, "commit", "-m", "stale head")

    rep_stale, meta_stale = audit_git_diff_bundle("HEAD~1", proj, cfg)
    bsnap = meta_stale.base_snapshots[resolved_main]
    hsnap = meta_stale.head_snapshots[resolved_main]
    assert not bsnap.snapshot_complete
    assert not hsnap.snapshot_complete
    assert resolved_main in meta_stale.snapshot_incomplete_files
    assert rep_stale.errors

    v2 = audit_v2(
        AuditRequest(target=proj, mode="diff", git_base="HEAD~1", repo_dir=proj, config=cfg),
        resolve_effective_policy(command="diff", fail_on=Severity.CRITICAL),
    )
    diff_pairs = [t for t in v2.targets if t.kind == TargetKind.DIFF_PAIR]
    assert diff_pairs and all(not t.snapshot_complete for t in diff_pairs)
    diff_checks = [c for c in v2.checks if c.check_kind == "diff.equiv"]
    assert diff_checks and all(c.status == CheckStatus.INCOMPLETE for c in diff_checks)
    assert all(c.reason_code == "snapshot_incomplete" for c in diff_checks)
    assert v2.decision.completeness == CompletenessStatus.INCOMPLETE
    assert v2.decision.exit_code == 3


@pytest.mark.skipif(
    shutil.which("lake") is None or shutil.which("git") is None,
    reason="Lake or git not available",
)
def test_direct_same_line_import_stale_and_comment_string_no_false_incomplete(tmp_path: Path) -> None:
    """Direct `import Init import DepLib.Defs` stale check + comments/strings mentioning unknown pkg stay complete."""
    proj = tmp_path / "direct_sameline"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "direct_sameline"\ndefaultTargets = ["DepLib"]\n\n[[lean_lib]]\nname = "DepLib"\n',
        encoding="utf-8",
    )
    (proj / "DepLib").mkdir()
    defs_file = proj / "DepLib" / "Defs.lean"
    main_file = proj / "DepLib.lean"

    defs_file.write_text("def nValue : Nat := 1\n", encoding="utf-8")
    main_file.write_text(
        "/- import FakePkg.Never -/\n"
        "import Init import DepLib.Defs\n\n"
        'def note : String := "import FakePkg.InString"\n'
        "theorem original : nValue = 1 := rfl\n",
        encoding="utf-8",
    )
    _run_lake_build(proj)
    git(proj, "init", "-b", "main")
    (proj / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    git(proj, "add", "-A")
    git(proj, "commit", "-m", "base")

    main_file.write_text(
        "/- import FakePkg.Never -/\n"
        "import Init import DepLib.Defs\n\n"
        'def note : String := "import FakePkg.InString"\n'
        "theorem original : nValue = 1 := rfl\n"
        "theorem added : nValue = 1 := rfl\n",
        encoding="utf-8",
    )
    _run_lake_build(proj)
    git(proj, "add", "DepLib.lean")
    git(proj, "commit", "-m", "head fresh")

    cfg = AuditConfig(run_probes=False, use_cache=False)
    rep_ok, meta_ok = audit_git_diff_bundle("HEAD~1", proj, cfg)
    resolved_main = main_file.resolve()
    assert meta_ok.base_snapshots[resolved_main].snapshot_complete, meta_ok.base_snapshots[resolved_main].incomplete_reasons
    assert meta_ok.head_snapshots[resolved_main].snapshot_complete, meta_ok.head_snapshots[resolved_main].incomplete_reasons
    assert not rep_ok.errors

    # Change Defs.lean without rebuilding stale `.lake`.
    defs_file.write_text("def nValue : Nat := 2\n", encoding="utf-8")
    git(proj, "add", "DepLib/Defs.lean")
    git(proj, "commit", "-m", "stale base")
    main_file.write_text(
        "/- import FakePkg.Never -/\n"
        "import Init import DepLib.Defs\n\n"
        'def note : String := "import FakePkg.InString"\n'
        "theorem original : nValue = 1 := rfl\n"
        "theorem added : nValue = 1 := rfl\n"
        "theorem added2 : nValue = 1 := rfl\n",
        encoding="utf-8",
    )
    git(proj, "add", "DepLib.lean")
    git(proj, "commit", "-m", "stale head")

    rep_bad, meta_bad = audit_git_diff_bundle("HEAD~1", proj, cfg)
    assert not meta_bad.base_snapshots[resolved_main].snapshot_complete
    assert not meta_bad.head_snapshots[resolved_main].snapshot_complete
    assert resolved_main in meta_bad.snapshot_incomplete_files
    assert rep_bad.errors


def test_lake_hash_script_compat_text_and_bin(tmp_path: Path) -> None:
    """Ensure `_LAKE_HASH_SCRIPT` avoids removed `String.dropRightWhile` and hashes text/bin cleanly."""
    assert "dropRightWhile" not in _LAKE_HASH_SCRIPT
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        pytest.skip("Lean 4 not available")

    crlf_bytes = b"def a : Nat := 1\r\n"
    lf_bytes = b"def a : Nat := 1\n"
    results, err = _compute_lake_hashes_batch(
        [
            ("text", crlf_bytes),
            ("text", lf_bytes),
            ("bin", crlf_bytes),
            ("bin", lf_bytes),
        ],
        cwd=tmp_path,
        env_cache={},
    )
    assert err is None, err
    hashes = [h for h, e in results if e is None and h]
    assert len(hashes) == 4, results
    # Lake text hash normalizes CRLF/LF; bin hash distinguishes them.
    assert hashes[0] == hashes[1]
    assert hashes[2] != hashes[3]

    # Exercise CRLF manifest line endings, blank-line skip, TSV OK/ERR rows directly.
    sample = tmp_path / "sample.lean"
    sample.write_bytes(crlf_bytes)
    missing = tmp_path / "missing.lean"
    script = tmp_path / "hash.lean"
    script.write_text(_LAKE_HASH_SCRIPT, encoding="utf-8", newline="\n")
    manifest = tmp_path / "manifest.tsv"
    manifest.write_bytes(
        f"\r\n0\ttext\t{sample}\r\n\r\n1\tbin\t{sample}\r\n2\tbin\t{missing}\r\n".encode()
    )
    proc = subprocess.run(
        [lean_bin, "--run", str(script), str(manifest)],
        cwd=str(tmp_path),
        capture_output=True,
        timeout=60,
    )
    assert proc.returncode == 0, proc.stderr.decode("utf-8", errors="replace")
    rows = {
        parts[0]: (parts[1], parts[2])
        for line in proc.stdout.decode("utf-8", errors="replace").splitlines()
        if len(parts := line.split("\t", 2)) == 3
    }
    assert rows["0"] == ("OK", hashes[0])
    assert rows["1"] == ("OK", hashes[2])
    assert rows["2"][0] == "ERR" and rows["2"][1]
