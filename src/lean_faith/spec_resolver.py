r"""Resolve informal mathematical specifications & Blueprint node metadata for Lean 4 declarations.

Resolution priority chain:
  1. Inline spec text (programmatic / MCP / benchmark)
  2. Explicit `--spec <file>` (matching LaTeX `\lean{decl}`, Markdown section, or whole file)
  3. Live `verso-blueprint` query (`lake exe vbp query metadata`, cached per Lake project root)
  4. Static project `blueprint/` files (`*.json` html-cache, `*.tex` `\lean{...}`, `*.md`)
  5. Declaration `/-- ... -/` docstring extracted from the Lean Environment
  6. None (triggers blind-translation-only mode in Layer 3)
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from collections.abc import Sequence
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Any

from lean_faith.ir import DeclIR
from lean_faith.lean_runner import find_lake_root
from lean_faith.target_resolution import is_qualified_name, match_decl_name_strict


@dataclass(frozen=True)
class BlueprintNode:
    node_id: str
    title: str
    informal_text: str
    lean_decls: tuple[str, ...]
    uses: tuple[str, ...] = ()
    source: str = "blueprint"

    def matches_decl(
        self,
        decl_name: str,
        *,
        scope_decls: Sequence[str] | None = None,
    ) -> bool:
        for r in self.lean_decls:
            ref = r.strip()
            if not ref:
                continue
            if is_qualified_name(ref):
                if ref == decl_name:
                    return True
                continue
            if scope_decls is not None:
                matched, _, _ = match_decl_name_strict(ref, scope_decls)
                if matched == decl_name:
                    return True
            elif ref == decl_name or decl_name.rsplit(".", 1)[-1] == ref:
                return True
        return False


def parse_verso_blueprint_nodes(content: str, source: str = "vbp") -> list[BlueprintNode]:
    """Parse `lake exe vbp query metadata` or `blueprint-html-cache.json` into `BlueprintNode`s."""
    try:
        data = json.loads(content)
    except json.JSONDecodeError:
        return []

    raw_nodes: list[dict[str, Any]] = []
    if isinstance(data, list):
        raw_nodes = [x for x in data if isinstance(x, dict)]
    elif isinstance(data, dict):
        for key in ("nodes", "entries", "declarations", "items", "statements", "metadata"):
            val = data.get(key)
            if isinstance(val, list):
                raw_nodes.extend(x for x in val if isinstance(x, dict))
            elif isinstance(val, dict):
                for k, v in val.items():
                    if isinstance(v, dict):
                        raw_nodes.append({"id": k, "lean": v.get("lean", k), **v})
                    elif isinstance(v, str):
                        raw_nodes.append({"id": k, "lean": k, "text": v})

    parsed: list[BlueprintNode] = []
    for idx, node in enumerate(raw_nodes):
        lean_refs = (
            node.get("lean")
            or node.get("lean_decls")
            or node.get("decls")
            or node.get("declaration")
            or node.get("name")
            or ""
        )
        refs_list = (
            [str(r).strip() for r in lean_refs if str(r).strip()]
            if isinstance(lean_refs, list)
            else [s.strip() for s in str(lean_refs).split(",") if s.strip()]
        )
        prose = (
            node.get("text")
            or node.get("statement")
            or node.get("informal")
            or node.get("latex")
            or node.get("html")
            or ""
        )
        cleaned = re.sub(r"<[^>]+>", " ", str(prose))
        cleaned = re.sub(r"\s+", " ", cleaned).strip()
        uses_raw = node.get("uses") or node.get("dependencies") or []
        uses_list = (
            [str(u).strip() for u in uses_raw if str(u).strip()]
            if isinstance(uses_raw, list)
            else [s.strip() for s in str(uses_raw).split(",") if s.strip()]
        )
        node_id = str(node.get("id") or node.get("label") or (refs_list[0] if refs_list else f"node_{idx}"))
        title = str(node.get("title") or node.get("kind") or node_id)
        if refs_list or cleaned:
            parsed.append(
                BlueprintNode(
                    node_id=node_id,
                    title=title,
                    informal_text=cleaned,
                    lean_decls=tuple(refs_list),
                    uses=tuple(uses_list),
                    source=source,
                )
            )
    return parsed


def _parse_latex_blueprint_nodes(content: str, source: str) -> list[BlueprintNode]:
    env_pat = re.compile(
        r"\\begin\{(theorem|lemma|proposition|corollary|claim|definition)\}(.*?)\\end\{\1\}",
        re.DOTALL | re.IGNORECASE,
    )
    nodes: list[BlueprintNode] = []
    for idx, m in enumerate(env_pat.finditer(content)):
        kind = m.group(1)
        block = m.group(2)
        lean_matches = re.findall(r"\\lean\{([^}]*)\}", block)
        if not lean_matches:
            continue
        decls = tuple(
            s.strip()
            for grp in lean_matches
            for s in grp.split(",")
            if s.strip()
        )
        label_m = re.search(r"\\label\{([^}]*)\}", block)
        uses_matches = re.findall(r"\\uses\{([^}]*)\}", block)
        uses = tuple(
            s.strip()
            for grp in uses_matches
            for s in grp.split(",")
            if s.strip()
        )
        cleaned = re.sub(r"\\(lean|leanok|uses|label)\{[^}]*\}", "", block).strip()
        node_id = label_m.group(1).strip() if label_m else (decls[0] if decls else f"{kind}_{idx}")
        nodes.append(
            BlueprintNode(
                node_id=node_id,
                title=kind,
                informal_text=cleaned,
                lean_decls=decls,
                uses=uses,
                source=source,
            )
        )
    return nodes


def _has_vbp_configured(lake_root: Path) -> bool:
    """Fast check whether a Lake project actually configures `verso-blueprint` / `vbp`."""
    for fname in ("lakefile.toml", "lakefile.lean", "lake-manifest.json"):
        p = lake_root / fname
        if p.is_file():
            try:
                low = p.read_text(encoding="utf-8", errors="replace").lower()
                if "verso-blueprint" in low or "versoblueprint" in low or 'name = "vbp"' in low:
                    return True
            except OSError:
                continue
    return False


@lru_cache(maxsize=8)
def query_vbp_metadata(lake_root_str: str, timeout_s: float = 20.0) -> tuple[BlueprintNode, ...]:
    """Query `lake exe vbp query metadata` once per Lake project root (zero cost if unused)."""
    lake_root = Path(lake_root_str)
    if shutil.which("lake") is None or not _has_vbp_configured(lake_root):
        return ()
    try:
        proc = subprocess.run(
            ["lake", "exe", "vbp", "query", "metadata"],
            cwd=str(lake_root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
    except Exception:
        return ()
    if proc.returncode != 0 or not proc.stdout.strip():
        return ()
    # Locate JSON payload cleanly even if Lake printed build info on preceding lines
    raw = proc.stdout.strip()
    start_brace = min((i for i in (raw.find("{"), raw.find("[")) if i != -1), default=-1)
    if start_brace == -1:
        return ()
    return tuple(parse_verso_blueprint_nodes(raw[start_brace:], source="verso-blueprint:vbp"))


def collect_project_blueprint_nodes(start_path: Path) -> list[BlueprintNode]:
    """Collect all Blueprint nodes from `lake exe vbp query metadata` and static `blueprint/` files."""
    nodes: list[BlueprintNode] = []
    seen_ids: set[str] = set()

    lake_root = find_lake_root(start_path)
    if lake_root is not None:
        for n in query_vbp_metadata(str(lake_root)):
            if n.node_id not in seen_ids:
                seen_ids.add(n.node_id)
                nodes.append(n)

    cur = start_path.resolve()
    if cur.is_file():
        cur = cur.parent
    bp_dirs: list[Path] = []
    for candidate in [cur, *cur.parents]:
        bp = candidate / "blueprint"
        if bp.is_dir():
            bp_dirs.append(bp)
            break
        if (candidate / "lakefile.toml").exists() or (candidate / "lakefile.lean").exists():
            break

    for bp_dir in bp_dirs:
        for ext in ("*.json", "*.tex"):
            for bp_file in sorted(bp_dir.rglob(ext)):
                try:
                    text = bp_file.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                src = f"blueprint:{bp_file.name}"
                batch = (
                    parse_verso_blueprint_nodes(text, source=src)
                    if bp_file.suffix == ".json"
                    else _parse_latex_blueprint_nodes(text, source=src)
                )
                for n in batch:
                    if n.node_id not in seen_ids:
                        seen_ids.add(n.node_id)
                        nodes.append(n)
    return nodes


def _match_verso_blueprint_json(
    content: str,
    decl_name: str,
    *,
    scope_decls: Sequence[str] | None = None,
) -> str | None:
    for node in parse_verso_blueprint_nodes(content):
        if node.matches_decl(decl_name, scope_decls=scope_decls) and node.informal_text:
            return node.informal_text
    return None


def _match_markdown_section(
    content: str,
    decl_name: str,
    *,
    scope_decls: Sequence[str] | None = None,
) -> str | None:
    if is_qualified_name(decl_name):
        short = decl_name.rsplit(".", 1)[-1]
        if scope_decls is not None:
            matched, _, _ = match_decl_name_strict(short, scope_decls)
            candidates = [decl_name, short] if matched == decl_name else [decl_name]
        else:
            candidates = [decl_name, short]
    else:
        if scope_decls is not None:
            matched, _, _ = match_decl_name_strict(decl_name, scope_decls)
            if matched != decl_name:
                return None
        candidates = [decl_name]
    lines = content.splitlines()
    for idx, line in enumerate(lines):
        m = re.match(r"^(#{1,6})\s+(.*)$", line.strip())
        if not m:
            continue
        level = len(m.group(1))
        heading = m.group(2).strip("` ")
        if any(
            c == heading or re.search(rf"(?<![\w'.]){re.escape(c)}(?![\w'.])", heading)
            for c in candidates
        ):
            body_lines: list[str] = []
            for j in range(idx + 1, len(lines)):
                m2 = re.match(r"^(#{1,6})\s+", lines[j].strip())
                if m2 and len(m2.group(1)) <= level:
                    break
                body_lines.append(lines[j])
            extracted = "\n".join(body_lines).strip()
            if extracted:
                return extracted
    return None


def _match_latex_blueprint_block(
    content: str,
    decl_name: str,
    *,
    scope_decls: Sequence[str] | None = None,
) -> str | None:
    for node in _parse_latex_blueprint_nodes(content, source="latex"):
        if node.matches_decl(decl_name, scope_decls=scope_decls) and node.informal_text:
            return node.informal_text
    return None


def _search_project_blueprints(
    file_path: Path,
    decl_name: str,
    *,
    scope_decls: Sequence[str] | None = None,
) -> tuple[str, str, str | None] | None:
    """Return `(spec_text, spec_source, blueprint_node_id)` from vbp or project `blueprint/`."""
    # 1. Live `lake exe vbp query metadata` + static JSON/LaTeX nodes
    for node in collect_project_blueprint_nodes(file_path):
        if node.matches_decl(decl_name, scope_decls=scope_decls) and node.informal_text:
            return node.informal_text, node.source, node.node_id

    # 2. Markdown fallback inside `blueprint/*.md`
    cur = file_path.resolve().parent
    for candidate in [cur, *cur.parents]:
        bp = candidate / "blueprint"
        if bp.is_dir():
            for bp_file in sorted(bp.rglob("*.md")):
                try:
                    text = bp_file.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                found = _match_markdown_section(text, decl_name, scope_decls=scope_decls)
                if found:
                    return found, f"blueprint:{bp_file.name}", None
            break
        if (candidate / "lakefile.toml").exists() or (candidate / "lakefile.lean").exists():
            break
    return None


_DECL_MD_HEADING_RE = re.compile(
    r"(?m)^\s{0,3}#{1,6}\s+`?([A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)+|[a-z][\w']*)`?\s*$"
)


def _has_decl_markdown_headings(
    text: str,
    *,
    scope_decls: Sequence[str] | None = None,
    decl_name: str | None = None,
) -> bool:
    """Return True if markdown contains headings naming specific declarations."""
    known_names: set[str] = set()
    for candidate in (*(scope_decls or ()), *((decl_name,) if decl_name else ())):
        cleaned = candidate.strip()
        if cleaned:
            known_names.add(cleaned)
            known_names.add(cleaned.rsplit(".", 1)[-1])
    for m in _DECL_MD_HEADING_RE.finditer(text):
        token = m.group(1)
        if (
            "." in token
            or "_" in token
            or any(ch.isupper() for ch in token[1:])
            or token in known_names
        ):
            return True
    return False


def resolve_spec_with_blueprint(
    decl: DeclIR,
    file_path: Path,
    explicit_spec_path: Path | None = None,
    inline_spec_text: str | None = None,
    *,
    scope_decls: Sequence[str] | None = None,
) -> tuple[str | None, str | None, str | None]:
    """Return `(spec_text, spec_source, blueprint_node_id)` for `decl`."""
    if inline_spec_text and inline_spec_text.strip():
        return inline_spec_text.strip(), "inline", None

    if explicit_spec_path is not None and explicit_spec_path.exists():
        content = explicit_spec_path.read_text(encoding="utf-8", errors="replace").strip()
        if content:
            latex_nodes = _parse_latex_blueprint_nodes(
                content, source=f"spec:{explicit_spec_path.name}#latex"
            )
            if latex_nodes:
                for node in latex_nodes:
                    if node.matches_decl(decl.declName, scope_decls=scope_decls) and node.informal_text:
                        return node.informal_text, node.source, node.node_id
                return None, None, None
            if explicit_spec_path.suffix.lower() == ".json":
                json_nodes = parse_verso_blueprint_nodes(
                    content, source=f"spec:{explicit_spec_path.name}#json"
                )
                if json_nodes:
                    for node in json_nodes:
                        if node.matches_decl(decl.declName, scope_decls=scope_decls) and node.informal_text:
                            return node.informal_text, node.source, node.node_id
                    return None, None, None
            by_md = _match_markdown_section(content, decl.declName, scope_decls=scope_decls)
            if by_md:
                return by_md, f"spec:{explicit_spec_path.name}#section", None
            if _has_decl_markdown_headings(
                content,
                scope_decls=scope_decls,
                decl_name=decl.declName,
            ):
                return None, None, None
            return content, f"spec:{explicit_spec_path.name}", None

    bp_hit = _search_project_blueprints(file_path, decl.declName, scope_decls=scope_decls)
    if bp_hit is not None:
        return bp_hit

    if decl.docstring and decl.docstring.strip():
        return decl.docstring.strip(), "docstring", None

    return None, None, None


def resolve_spec(
    decl: DeclIR,
    file_path: Path,
    explicit_spec_path: Path | None = None,
    inline_spec_text: str | None = None,
    *,
    scope_decls: Sequence[str] | None = None,
) -> tuple[str | None, str | None]:
    """Backwards-compatible wrapper returning `(spec_text, spec_source)`."""
    text, src, _ = resolve_spec_with_blueprint(
        decl=decl,
        file_path=file_path,
        explicit_spec_path=explicit_spec_path,
        inline_spec_text=inline_spec_text,
        scope_decls=scope_decls,
    )
    return text, src
