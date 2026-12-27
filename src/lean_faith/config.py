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
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|opaque|axiom)\s+(?P<name>[^\s:(\[{⦃]+)"
)
_NS_OPEN_RE = re.compile(r"^\s*namespace\s+([^\s]+)")
_NS_END_RE = re.compile(r"^\s*end(?:\s+([^\s]+))?\s*$")
_RULE_TOKEN_RE = re.compile(r"\bLSG\d{3}\b", re.IGNORECASE)


@dataclass
class ProjectConfig:
    disabled_rules: set[str] = field(default_factory=set)
    severity_overrides: dict[str, Severity] = field(default_factory=dict)
    extra_stdlib_prefixes: list[str] = field(default_factory=list)
    exclude_globs: list[str] = field(default_factory=list)
    enable_plausible: bool = True
    probe_timeout_s: float = 15.0
    probe_chunk_size: int = 50
    probe_total_timeout_s: float = 180.0
    custom_junk_rules: list[JunkValueRule] = field(default_factory=list)
    allow_metaprogramming: bool = False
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


def parse_project_config_text(toml_text: str, source_path: Path | None = None) -> ProjectConfig:
    """Parse `lean-faith.toml` content into a `ProjectConfig`."""
    raw = tomllib.loads(toml_text)
    rules_tbl = raw.get("rules", {}) or {}
    paths_tbl = raw.get("paths", {}) or {}
    probes_tbl = raw.get("probes", {}) or {}
    security_tbl = raw.get("security", {}) or {}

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
    probe_chunk_size = max(1, int(probes_tbl.get("chunk_size", 50)))
    probe_total_timeout = float(probes_tbl.get("total_timeout_seconds", 180.0))

    custom_junk: list[JunkValueRule] = []
    for entry in raw.get("junk_values") or []:
        if isinstance(entry, dict):
            parsed = parse_junk_rule_dict(entry)
            if parsed is not None:
                custom_junk.append(parsed)

    allow_meta = bool(security_tbl.get("allow_metaprogramming", False))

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
        allow_metaprogramming=allow_meta,
        source_path=source_path,
    )


def detect_config_weakening(base_cfg: ProjectConfig, head_cfg: ProjectConfig) -> list[str]:
    """Return human-readable descriptions of any audit-weakening edits in `head_cfg` vs `base_cfg`."""
    reasons: list[str] = []
    new_disabled = sorted(head_cfg.disabled_rules - base_cfg.disabled_rules)
    if new_disabled:
        reasons.append(f"newly disabled rules: {', '.join(new_disabled)}")

    new_excludes = [g for g in head_cfg.exclude_globs if g not in base_cfg.exclude_globs]
    if new_excludes:
        reasons.append(f"newly added path excludes: {', '.join(new_excludes)}")

    downgraded: list[str] = []
    for rid, head_sev in sorted(head_cfg.severity_overrides.items()):
        base_sev = base_cfg.severity_overrides.get(rid)
        if base_sev is None:
            if head_sev in (Severity.INFO, Severity.WARN):
                downgraded.append(f"{rid} -> {head_sev.value}")
        elif head_sev.rank() < base_sev.rank():
            downgraded.append(f"{rid}: {base_sev.value} -> {head_sev.value}")
    for rid, base_sev in sorted(base_cfg.severity_overrides.items()):
        if rid not in head_cfg.severity_overrides and base_sev in (Severity.HIGH, Severity.CRITICAL):
            downgraded.append(f"removed {rid} = {base_sev.value}")
    if downgraded:
        reasons.append(f"severity downgrades: {', '.join(downgraded)}")

    if base_cfg.custom_junk_rules and len(head_cfg.custom_junk_rules) < len(base_cfg.custom_junk_rules):
        reasons.append("removed custom junk_values rules")

    if base_cfg.enable_plausible and not head_cfg.enable_plausible:
        reasons.append("disabled probes.enable_plausible")

    if not base_cfg.allow_metaprogramming and head_cfg.allow_metaprogramming:
        reasons.append("enabled security.allow_metaprogramming")

    return reasons


def load_project_config(
    start_path: Path,
    explicit_config: Path | None = None,
    ignore_repo_config: bool = False,
) -> ProjectConfig:
    """Load `lean-faith.toml` if present, otherwise return sensible defaults.

    When `ignore_repo_config=True` (e.g. `--strict` / `--no-repo-config` in CI), auto-discovered
    `lean-faith.toml` files inside the audited repository are ignored; only an explicitly passed
    `--config` file is honored.
    """
    if explicit_config is not None:
        if explicit_config.is_file():
            return parse_project_config_text(
                explicit_config.read_text(encoding="utf-8"),
                source_path=explicit_config,
            )
        return ProjectConfig()
    if ignore_repo_config:
        return ProjectConfig()
    cfg_path = find_config_file(start_path)
    if cfg_path is None:
        return ProjectConfig()
    return parse_project_config_text(cfg_path.read_text(encoding="utf-8"), source_path=cfg_path)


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
        if decl_name in self.decl_all or rid in self.decl_rules.get(decl_name, set()):
            return True
        # Only fall back to bare short name when `decl_name` itself has no namespace,
        # OR when an unqualified suppression was recorded at root level (never cross-namespace!)
        if "." not in decl_name:
            return False
        short = decl_name.split(".")[-1]
        # Allow short match ONLY if no qualified key for the same short name exists
        has_qualified = any(k.endswith("." + short) for k in self.decl_all) or any(
            k.endswith("." + short) for k in self.decl_rules
        )
        return not has_qualified and (short in self.decl_all or rid in self.decl_rules.get(short, set()))


def detect_inline_suppression_weakening(
    base_sup: FileSuppressions,
    head_sup: FileSuppressions,
) -> list[str]:
    """Return human-readable descriptions of any inline `-- lean-faith: ignore*` directives added in HEAD."""
    reasons: list[str] = []
    if head_sup.file_all and not base_sup.file_all:
        reasons.append("added `-- lean-faith: ignore-file` (all rules)")
    new_file_rules = sorted(head_sup.file_rules - base_sup.file_rules)
    if new_file_rules and not base_sup.file_all:
        reasons.append(f"added file-level ignore for: {', '.join(new_file_rules)}")
    new_decl_all = sorted(head_sup.decl_all - base_sup.decl_all)
    if new_decl_all and not base_sup.file_all:
        reasons.append(f"added declaration-level ignore-all on: {', '.join(new_decl_all)}")
    for dname, h_rules in sorted(head_sup.decl_rules.items()):
        if base_sup.file_all or dname in base_sup.decl_all:
            continue
        b_rules = base_sup.decl_rules.get(dname, set()) | base_sup.file_rules
        added = sorted(h_rules - b_rules)
        if added:
            reasons.append(f"added inline ignore on `{dname}` for: {', '.join(added)}")
    return reasons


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


def _split_lean_lines_lexer_aware(source_text: str) -> list[tuple[str, str, bool]]:
    """Lex Lean 4 source into `(code_part, line_comment_part, in_block_comment_only)` per line.

    Properly tracks multi-line string literals (`"..."` with escapes), char literals (`'...'`),
    nested block comments (`/- ... -/`), and genuine `-- ...` line comments so that strings like
    `def s := "-- lean-faith: ignore-file"` or block comments can NEVER spoof suppression directives.
    """
    n = len(source_text)
    i = 0
    block_depth = 0
    in_string = False
    in_char = False
    in_line_comment = False

    lines_out: list[tuple[str, str, bool]] = []
    cur_code: list[str] = []
    cur_comment: list[str] = []
    line_had_code = False
    line_had_block = False

    def _flush() -> None:
        nonlocal cur_code, cur_comment, line_had_code, line_had_block
        code_s = "".join(cur_code)
        comment_s = "".join(cur_comment)
        block_only = line_had_block and not code_s.strip() and not comment_s.strip()
        lines_out.append((code_s, comment_s, block_only))
        cur_code = []
        cur_comment = []
        line_had_code = False
        line_had_block = False

    while i < n:
        ch = source_text[i]
        nxt = source_text[i + 1] if i + 1 < n else ""

        if ch == "\r":
            i += 1
            continue
        if ch == "\n":
            in_line_comment = False
            _flush()
            i += 1
            continue

        if in_line_comment:
            cur_comment.append(ch)
            i += 1
            continue

        if block_depth > 0:
            line_had_block = True
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                if source_text[i + 1] == "\n":
                    _flush()
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if in_char:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == "'":
                in_char = False
            i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            cur_comment.append("--")
            i += 2
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            line_had_block = True
            i += 2
            continue

        if ch == '"':
            in_string = True
            cur_code.append('""')
            line_had_code = True
            i += 1
            continue

        if ch == "'" and nxt and (
            (nxt == "\\" and i + 3 < n and source_text[i + 3] == "'")
            or (nxt != "'" and i + 2 < n and source_text[i + 2] == "'")
        ):
            in_char = True
            cur_code.append("''")
            line_had_code = True
            i += 1
            continue

        cur_code.append(ch)
        if not ch.isspace():
            line_had_code = True
        i += 1

    if cur_code or cur_comment or line_had_block or not lines_out:
        _flush()
    return lines_out


def parse_inline_suppressions(source_text: str) -> FileSuppressions:
    """Parse file-level and declaration-level `-- lean-faith: ignore` directives.

    Lexer-aware: directives are ONLY recognized inside genuine Lean `--` line comments
    (never inside string literals, char literals, or block comments `/- ... -/`).

    Supported forms:
      - `-- lean-faith: ignore-file LSG001, LSG002 reason="..."`
      - `-- lean-faith: ignore-all reason="..."` (above a theorem or on the same line)
      - `-- lean-faith: ignore LSG001 reason="..."` (above a theorem, even across multi-line docstrings)
    """
    sup = FileSuppressions()
    ns_stack: list[str] = []
    pending_rules: set[str] = set()
    pending_all = False
    gap_lines = 0

    for code_part, comment_part, is_block_only in _split_lean_lines_lexer_aware(source_text):
        if is_block_only:
            continue

        stripped_code = code_part.strip()

        m_ns = _NS_OPEN_RE.match(code_part)
        if m_ns:
            ns_stack.extend(m_ns.group(1).split("."))
            pending_rules.clear()
            pending_all = False
            gap_lines = 0
            continue

        m_end = _NS_END_RE.match(code_part)
        if m_end:
            end_name = m_end.group(1) or ""
            if end_name:
                parts = end_name.split(".")
                if ns_stack and ns_stack[-len(parts) :] == parts:
                    del ns_stack[-len(parts) :]
            elif ns_stack:
                ns_stack.pop()
            pending_rules.clear()
            pending_all = False
            gap_lines = 0
            continue

        scope, rule_ids = _parse_directive(comment_part) if comment_part else (None, set())
        decl_match = _DECL_HEADER_RE.match(code_part)

        if scope == "-file":
            if rule_ids:
                sup.file_rules.update(rule_ids)
            else:
                sup.file_all = True
            continue

        if decl_match:
            raw_dname = decl_match.group("name")
            full_dname = ".".join([*ns_stack, raw_dname]) if ns_stack else raw_dname
            combined_rules = set(pending_rules)
            combined_all = pending_all
            if scope is not None:
                if scope == "-all" or not rule_ids:
                    combined_all = True
                else:
                    combined_rules.update(rule_ids)
            if combined_all:
                sup.decl_all.add(full_dname)
            elif combined_rules:
                sup.decl_rules.setdefault(full_dname, set()).update(combined_rules)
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

        # Allow attributes or up to 6 blank/comment lines between directive and theorem
        if not stripped_code or stripped_code.startswith("@["):
            gap_lines += 1
            if gap_lines > 6:
                pending_rules.clear()
                pending_all = False
        else:
            pending_rules.clear()
            pending_all = False
            gap_lines = 0

    return sup
