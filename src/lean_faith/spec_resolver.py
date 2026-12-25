r"""Resolve informal mathematical specifications for Lean 4 declarations.

Resolution priority chain:
  1. Explicit `--spec <file>` (matching section heading or `\lean{decl}`, else whole file)
  2. Blueprint `.tex` / `.md` block containing `\lean{decl_name}`
  3. Declaration `/-- ... -/` docstring extracted from the Lean Environment
  4. None (triggers blind-translation-only mode in Layer 3)
"""

from __future__ import annotations

import json
import re
from pathlib import Path

from lean_faith.ir import DeclIR


def _match_verso_blueprint_json(content: str, decl_name: str) -> str | None:
    """Match informal theorem prose inside `verso-blueprint` manifest/html-cache JSON dumps."""
    short = decl_name.split(".")[-1]
    try:
        data = json.loads(content)
    except json.JSONDecodeError:
        return None

    nodes: list[dict] = []
    if isinstance(data, list):
        nodes = [x for x in data if isinstance(x, dict)]
    elif isinstance(data, dict):
        for key in ("nodes", "entries", "declarations", "items", "statements"):
            val = data.get(key)
            if isinstance(val, list):
                nodes.extend(x for x in val if isinstance(x, dict))
            elif isinstance(val, dict):
                for k, v in val.items():
                    if isinstance(v, dict):
                        nodes.append({"lean": k, **v})
                    elif isinstance(v, str):
                        nodes.append({"lean": k, "text": v})

    for node in nodes:
        lean_refs = node.get("lean") or node.get("decls") or node.get("declaration") or node.get("name") or ""
        refs_list = lean_refs if isinstance(lean_refs, list) else [str(lean_refs)]
        if any(r in (decl_name, short) or str(r).endswith("." + short) for r in refs_list):
            prose = (
                node.get("text")
                or node.get("statement")
                or node.get("informal")
                or node.get("html")
                or ""
            )
            cleaned = re.sub(r"<[^>]+>", " ", str(prose))
            cleaned = re.sub(r"\s+", " ", cleaned).strip()
            if cleaned:
                return cleaned
    return None


def _match_markdown_section(content: str, decl_name: str) -> str | None:
    short = decl_name.split(".")[-1]
    candidates = [decl_name, short]
    lines = content.splitlines()
    for idx, line in enumerate(lines):
        m = re.match(r"^(#{1,6})\s+(.*)$", line.strip())
        if not m:
            continue
        level = len(m.group(1))
        heading = m.group(2).strip("` ")
        if any(c == heading or re.search(rf"\b{re.escape(c)}\b", heading) for c in candidates):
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


def _match_latex_blueprint_block(content: str, decl_name: str) -> str | None:
    short = decl_name.split(".")[-1]
    env_pat = re.compile(
        r"\\begin\{(theorem|lemma|proposition|corollary|claim|definition)\}(.*?)\\end\{\1\}",
        re.DOTALL | re.IGNORECASE,
    )
    for m in env_pat.finditer(content):
        block = m.group(2)
        if re.search(rf"\\lean\{{[^}}]*\b({re.escape(decl_name)}|{re.escape(short)})\b[^}}]*\}}", block):
            cleaned = re.sub(r"\\(lean|leanok|uses|label)\{[^}]*\}", "", block).strip()
            if cleaned:
                return cleaned
    return None


def _search_project_blueprints(file_path: Path, decl_name: str) -> tuple[str, str] | None:
    cur = file_path.resolve().parent
    roots_checked: list[Path] = []
    for candidate in [cur, *cur.parents]:
        bp = candidate / "blueprint"
        if bp.is_dir():
            roots_checked.append(bp)
            break
        if (candidate / "lakefile.toml").exists() or (candidate / "lakefile.lean").exists():
            break

    for bp_dir in roots_checked:
        for ext in ("*.json", "*.tex", "*.md"):
            for bp_file in bp_dir.rglob(ext):
                try:
                    text = bp_file.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                if bp_file.suffix == ".json":
                    found = _match_verso_blueprint_json(text, decl_name)
                elif bp_file.suffix == ".tex":
                    found = _match_latex_blueprint_block(text, decl_name)
                else:
                    found = _match_markdown_section(text, decl_name)
                if found:
                    return found, f"blueprint:{bp_file.name}"
    return None


def resolve_spec(
    decl: DeclIR,
    file_path: Path,
    explicit_spec_path: Path | None = None,
    inline_spec_text: str | None = None,
) -> tuple[str | None, str | None]:
    """Return `(spec_text, spec_source)` for `decl` using the fallback chain."""
    if inline_spec_text and inline_spec_text.strip():
        return inline_spec_text.strip(), "inline"

    if explicit_spec_path is not None and explicit_spec_path.exists():
        content = explicit_spec_path.read_text(encoding="utf-8", errors="replace").strip()
        if content:
            by_latex = _match_latex_blueprint_block(content, decl.declName)
            if by_latex:
                return by_latex, f"spec:{explicit_spec_path.name}#latex"
            by_md = _match_markdown_section(content, decl.declName)
            if by_md:
                return by_md, f"spec:{explicit_spec_path.name}#section"
            return content, f"spec:{explicit_spec_path.name}"

    bp_hit = _search_project_blueprints(file_path, decl.declName)
    if bp_hit is not None:
        return bp_hit

    if decl.docstring and decl.docstring.strip():
        return decl.docstring.strip(), "docstring"

    return None, None
