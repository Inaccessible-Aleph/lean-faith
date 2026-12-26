"""Project configuration (`lean-faith.toml`) and inline `-- lean-faith: ignore` suppressions."""

from __future__ import annotations

import contextlib
import fnmatch
import re
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

from lean_faith.ir import Severity
from lean_faith.junk_registry import JunkValueRule, parse_junk_rule_dict

_INLINE_IGNORE_RE = re.compile(
    r"--\s*lean-faith:\s*ignore(?P<scope>-file|-all)?(?P<rules>[^;\r\n]*)",
    re.IGNORECASE,
)
_DECL_HEADER_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|axiom)\s+(?P<name>[A-Za-z0-9_'.]+)\b"
)
_RULE_TOKEN_RE = re.compile(r"\bLSG\d{3}\b", re.IGNORECASE)


@dataclass
class ProjectConfig:
    disabled_rules: set[str] = field(default_factory=set)
    severity_overrides: dict[str, Severity] = field(default_factory=dict)
    extra_stdlib_prefixes: list[str] = field(default_factory=list)
    exclude_globs: list[str] = field(default_factory=list)
    enable_plausible: bool = True
    probe_timeout_s: float = 15.0
    probe_chunk_size: int = 20
    probe_total_timeout_s: float = 180.0
    custom_junk_rules: list[JunkValueRule] = field(default_factory=list)
    source_path: Path | None = None

    def is_path_excluded(self, file_path: Path, base_dir: Path | None = None) -> bool:
        if not self.exclude_globs:
            return False
        candidates = [file_path.as_posix(), file_path.name]
        if base_dir is not None:
            with contextlib.suppress(ValueError):
                candidates.append(file_path.resolve().relative_to(base_dir.resolve()).as_posix())
        for glob in self.exclude_globs:
            for cand in candidates:
                if fnmatch.fnmatch(cand, glob):
                    return True
        return False


def find_config_file(start_path: Path) -> Path | None:
    """Walk upward from `start_path` to find `lean-faith.toml`."""
    cur = start_path.resolve()
    if cur.is_file():
        cur = cur.parent
    for candidate in [cur, *cur.parents]:
        cfg = candidate / "lean-faith.toml"
        if cfg.is_file():
            return cfg
    return None


def load_project_config(start_path: Path, explicit_config: Path | None = None) -> ProjectConfig:
    """Load `lean-faith.toml` if present, otherwise return sensible defaults."""
    cfg_path = explicit_config if (explicit_config and explicit_config.is_file()) else find_config_file(start_path)
    if cfg_path is None:
        return ProjectConfig()

    raw = tomllib.loads(cfg_path.read_text(encoding="utf-8"))
    rules_tbl = raw.get("rules", {}) or {}
    paths_tbl = raw.get("paths", {}) or {}
    probes_tbl = raw.get("probes", {}) or {}

    disabled = {str(r).upper() for r in (rules_tbl.get("disable") or [])}
    sev_overrides: dict[str, Severity] = {}
    for rule_id, sev_str in (rules_tbl.get("severity") or {}).items():
        try:
            sev_overrides[str(rule_id).upper()] = Severity(str(sev_str).lower())
        except ValueError:
            continue

    extra_std = [str(p).strip() for p in (rules_tbl.get("extra_stdlib_prefixes") or []) if str(p).strip()]
    excludes = [str(g).strip() for g in (paths_tbl.get("exclude") or []) if str(g).strip()]
    enable_plausible = bool(probes_tbl.get("enable_plausible", True))
    probe_timeout = float(probes_tbl.get("timeout_seconds", 15.0))
    probe_chunk_size = max(1, int(probes_tbl.get("chunk_size", 20)))
    probe_total_timeout = float(probes_tbl.get("total_timeout_seconds", 180.0))

    custom_junk: list[JunkValueRule] = []
    for entry in raw.get("junk_values") or []:
        if isinstance(entry, dict):
            parsed = parse_junk_rule_dict(entry)
            if parsed is not None:
                custom_junk.append(parsed)

    return ProjectConfig(
        disabled_rules=disabled,
        severity_overrides=sev_overrides,
        extra_stdlib_prefixes=extra_std,
        exclude_globs=excludes,
        enable_plausible=enable_plausible,
        probe_timeout_s=probe_timeout,
        probe_chunk_size=probe_chunk_size,
        probe_total_timeout_s=probe_total_timeout,
        custom_junk_rules=custom_junk,
        source_path=cfg_path,
    )


@dataclass
class FileSuppressions:
    file_rules: set[str] = field(default_factory=set)
    file_all: bool = False
    decl_rules: dict[str, set[str]] = field(default_factory=dict)
    decl_all: set[str] = field(default_factory=set)

    def is_suppressed(self, decl_name: str, rule_id: str) -> bool:
        rid = rule_id.upper()
        if self.file_all or rid in self.file_rules:
            return True
        short = decl_name.split(".")[-1]
        for key in (decl_name, short):
            if key in self.decl_all:
                return True
            if rid in self.decl_rules.get(key, set()):
                return True
        return False


def _parse_directive(line: str) -> tuple[str | None, set[str]]:
    """Return `(scope, rule_ids)` if line contains a `-- lean-faith: ignore...` directive."""
    m = _INLINE_IGNORE_RE.search(line)
    if not m:
        return None, set()
    scope = (m.group("scope") or "").lower()
    # Strip trailing `reason=...` before extracting rule IDs
    rules_part = re.sub(r'reason\s*=\s*("[^"]*"|\'[^\']*\'|\S+)', "", m.group("rules") or "")
    rule_ids = {tok.upper() for tok in _RULE_TOKEN_RE.findall(rules_part)}
    return scope, rule_ids


def parse_inline_suppressions(source_text: str) -> FileSuppressions:
    """Parse file-level and declaration-level `-- lean-faith: ignore` directives.

    Supported forms:
      - `-- lean-faith: ignore-file LSG001, LSG002 reason="..."`
      - `-- lean-faith: ignore-all reason="..."` (above a theorem or on the same line)
      - `-- lean-faith: ignore LSG001 reason="..."` (within 3 lines above or on declaration line)
    """
    sup = FileSuppressions()
    lines = source_text.splitlines()
    pending_rules: set[str] = set()
    pending_all = False
    gap_lines = 0

    for line in lines:
        stripped = line.strip()
        scope, rule_ids = _parse_directive(line)
        decl_match = _DECL_HEADER_RE.match(line)

        if scope == "-file":
            if rule_ids:
                sup.file_rules.update(rule_ids)
            else:
                sup.file_all = True
            continue

        if decl_match:
            dname = decl_match.group("name")
            combined_rules = set(pending_rules)
            combined_all = pending_all
            if scope is not None:
                if scope == "-all" or not rule_ids:
                    combined_all = True
                else:
                    combined_rules.update(rule_ids)
            if combined_all:
                sup.decl_all.add(dname)
            elif combined_rules:
                sup.decl_rules.setdefault(dname, set()).update(combined_rules)
            pending_rules.clear()
            pending_all = False
            gap_lines = 0
            continue

        if scope is not None:
            if scope == "-all" or not rule_ids:
                pending_all = True
            else:
                pending_rules.update(rule_ids)
            gap_lines = 0
            continue

        # Allow docstrings, attributes, or up to 2 blank/comment lines between directive and theorem
        if not stripped or stripped.startswith("--") or stripped.startswith("/--") or stripped.startswith("@[") or stripped.endswith("-/"):
            gap_lines += 1
            if gap_lines > 6:
                pending_rules.clear()
                pending_all = False
        else:
            pending_rules.clear()
            pending_all = False
            gap_lines = 0

    return sup
