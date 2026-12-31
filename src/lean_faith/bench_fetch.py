"""Benchmark dataset fetching and context slicing helpers for FormalRx-Test & LeanReviewBench."""

from __future__ import annotations

import json
import random
import re
from pathlib import Path
from typing import Any

from rich.console import Console

from lean_faith.ir import compact_lean_for_llm


def _http_get_with_retry(url: str, timeout: float = 30.0, retries: int = 4, client: Any = None):
    import time

    import httpx

    last_exc: Exception | None = None
    for attempt in range(retries):
        try:
            if client is not None:
                return client.get(url, timeout=timeout)
            with httpx.Client(timeout=timeout, follow_redirects=True) as local_client:
                return local_client.get(url)
        except Exception as exc:
            last_exc = exc
            if attempt + 1 < retries:
                time.sleep(1.5 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


def _fetch_formalrx_sample(limit: int, seed: int = 42) -> list[dict[str, Any]]:
    """Fetch a stratified 50/50 aligned/misformalized sample across multiple FormalRx-Test slices."""
    try:
        import httpx  # noqa: F401
    except ImportError as exc:
        raise RuntimeError(
            "Install bench extra (`uv sync --extra bench`) to fetch remote datasets."
        ) from exc

    rows: list[dict[str, Any]] = []
    for offset in (0, 100, 200):
        url = (
            "https://datasets-server.huggingface.co/rows"
            f"?dataset=LARK-Lab/FormalRx-Test&config=default&split=test&offset={offset}&length=100"
        )
        try:
            resp = _http_get_with_retry(url, timeout=30.0)
            resp.raise_for_status()
            batch = [item["row"] for item in resp.json().get("rows", [])]
            rows.extend(batch)
            if len(rows) >= max(100, limit * 4):
                break
        except Exception:
            if rows:
                break
            raise

    aligned: list[dict[str, Any]] = []
    misaligned: list[dict[str, Any]] = []
    for idx, r in enumerate(rows):
        informal = (
            r.get("informal_statement")
            or r.get("nl_statement")
            or r.get("problem")
            or r.get("informal")
            or ""
        )
        formal_stmt = (
            r.get("formal_statement")
            or r.get("lean_code")
            or r.get("lean_statement")
            or r.get("formal")
            or ""
        )
        header = str(r.get("header") or "").strip()
        formal = f"{header}\n\n{formal_stmt}".strip() if header else str(formal_stmt)

        diag = r.get("diagnosis") if isinstance(r.get("diagnosis"), dict) else {}
        diag_aligned = str(diag.get("aligned") or "").strip().lower()
        err_cat = str(
            diag.get("error_type") or r.get("error_type") or r.get("sci_category") or ""
        ).strip()

        if diag_aligned in ("aligned", "misaligned"):
            is_aligned = diag_aligned == "aligned"
        else:
            raw_label = r.get("is_aligned", r.get("aligned", r.get("label", None)))
            if isinstance(raw_label, bool):
                is_aligned = raw_label
            elif isinstance(raw_label, (int, float)):
                is_aligned = bool(raw_label)
            elif isinstance(raw_label, str):
                is_aligned = raw_label.lower() in ("true", "aligned", "correct", "1", "yes")
            else:
                is_aligned = err_cat.lower() in ("", "none", "aligned", "correct")

        if not informal or not formal_stmt:
            continue
        case_id = str(r.get("idx") or f"formalrx_{idx}")
        item = {
            "id": case_id,
            "source": "LARK-Lab/FormalRx-Test",
            "dataset": "formalrx",
            "project_group": f"formalrx:{case_id}",
            "label": "aligned" if is_aligned else "misformalized",
            "informal_spec": str(informal),
            "formal_code": formal,
            "sci_gold": err_cat or ("aligned" if is_aligned else "misaligned"),
        }
        (aligned if is_aligned else misaligned).append(item)

    rng = random.Random(seed)
    rng.shuffle(aligned)
    rng.shuffle(misaligned)
    half = limit // 2
    return aligned[:half] + misaligned[: limit - half]


def _camel_to_snake(name: str) -> str:
    s1 = re.sub(r"(.)([A-Z][a-z]+)", r"\1_\2", name)
    return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", s1).lower()


def _slice_informal_spec(informal_text: str, root_decl: str, max_chars: int = 8000) -> str:
    """Slice oversized LaTeX/blueprint manuscripts down to the target theorem/definition context."""
    text = informal_text.strip()
    if len(text) <= max_chars:
        return text

    short = root_decl.split(".")[-1] if root_decl else ""
    snake = _camel_to_snake(short) if short else ""
    kebab = snake.replace("_", "-") if snake else ""
    search_terms = [t for t in (root_decl, short, snake, kebab) if t]

    if search_terms:
        env_pat = re.compile(
            r"\\begin\{(theorem|lemma|proposition|corollary|claim|definition)\}.*?\\end\{\1\}",
            re.DOTALL | re.IGNORECASE,
        )
        matched_blocks: list[str] = []
        for m in env_pat.finditer(text):
            blk = m.group(0)
            blk_low = blk.lower()
            if any(term.lower() in blk_low for term in search_terms):
                matched_blocks.append(blk)
        if matched_blocks:
            joined = "\n\n".join(matched_blocks)
            return joined[:max_chars]

    tokens = [t for t in re.split(r"[^A-Za-z0-9]+", snake or short) if len(t) >= 4]
    for tok in [*search_terms, *tokens]:
        if not tok:
            continue
        idx = text.lower().find(tok.lower())
        if idx != -1:
            start = max(0, idx - max_chars // 3)
            end = min(len(text), start + max_chars)
            return text[start:end]

    return text[:max_chars]


def _slice_formal_around_decl(formal_code: str, root_decl: str, max_chars: int = 12000) -> str:
    """Preserve the target declaration + local defs instead of blindly cutting off the file tail."""
    text = formal_code.strip()
    if len(text) <= max_chars:
        return text
    short = root_decl.split(".")[-1] if root_decl else ""
    if short:
        idx = text.rfind(short)
        if idx != -1:
            tail_start = max(0, idx - max_chars // 2)
            tail = text[tail_start : tail_start + max_chars]
            return f"-- [head trimmed; centered on `{root_decl}`]\n" + tail
    head_len = max_chars // 3
    tail_len = max_chars - head_len
    return text[:head_len] + "\n-- [middle trimmed]\n" + text[-tail_len:]


def _fetch_leanreviewbench_local(repo_dir: Path, limit: int, seed: int = 42) -> list[dict[str, Any]]:
    """Load a balanced 50/50 aligned/misaligned sample from a local LeanReviewBench clone."""
    import csv

    datasets_dir = repo_dir / "datasets"
    if not datasets_dir.is_dir():
        return []

    candidates_aligned: list[tuple[Path, str, str]] = []
    candidates_misaligned: list[tuple[Path, str, str]] = []

    for idx_csv in sorted(datasets_dir.glob("*/index.csv")):
        ds_dir = idx_csv.parent
        with idx_csv.open(encoding="utf-8", errors="replace") as fh:
            for row in csv.DictReader(fh):
                case_id = (row.get("id") or "").strip()
                root_decl = (row.get("root") or "").strip()
                status = (row.get("status") or "").strip().lower()
                if not case_id or status not in ("aligned", "ready", "misaligned"):
                    continue
                proj_dir = ds_dir / "projects" / case_id
                if not proj_dir.is_dir():
                    continue
                if status in ("aligned", "ready"):
                    candidates_aligned.append((proj_dir, case_id, root_decl))
                else:
                    candidates_misaligned.append((proj_dir, case_id, root_decl))

    rng = random.Random(seed)
    rng.shuffle(candidates_aligned)
    rng.shuffle(candidates_misaligned)

    half = limit // 2
    selected = [(*c, "aligned") for c in candidates_aligned[: half + 8]] + [
        (*c, "misformalized") for c in candidates_misaligned[: (limit - half) + 8]
    ]

    aligned_items: list[dict[str, Any]] = []
    misaligned_items: list[dict[str, Any]] = []
    for proj_dir, case_id, root_decl, label in selected:
        if label == "aligned" and len(aligned_items) >= half:
            continue
        if label == "misformalized" and len(misaligned_items) >= (limit - half):
            continue
        inf_file = proj_dir / "informal.jsonl"
        if not inf_file.is_file():
            continue
        informal_chunks: list[str] = []
        for line in inf_file.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip():
                try:
                    obj = json.loads(line)
                    if obj.get("text"):
                        informal_chunks.append(str(obj["text"]))
                except json.JSONDecodeError:
                    continue
        informal_text = _slice_informal_spec("\n\n".join(informal_chunks).strip(), root_decl)
        if not informal_text:
            continue

        formal_dir = proj_dir / "formal"
        from lean_faith.dep_slicer import extract_project_dep_closure

        closure_code = (
            extract_project_dep_closure(formal_dir, proj_dir, root_decl, max_chars=14000, max_depth=10)
            if root_decl
            else None
        )
        if closure_code:
            formal_code = closure_code
        else:
            lean_files = sorted(formal_dir.rglob("*.lean")) if formal_dir.is_dir() else []
            root_terms = [t.strip() for t in root_decl.split(";") if t.strip()]
            short_terms = [t.split(".")[-1] for t in root_terms]
            all_target_terms = tuple(t for t in (*root_terms, *short_terms) if t)

            def _contains_target(p: Path, terms: tuple[str, ...] = all_target_terms) -> bool:
                txt = p.read_text(encoding="utf-8", errors="replace")
                return any(term in txt for term in terms)

            ordered = sorted(
                lean_files,
                key=lambda p: (not _contains_target(p), p.name != "Main.lean", len(str(p))),
            )
            formal_parts: list[str] = []
            total_chars = 0
            max_chars = 12000
            for lf in ordered[:6]:
                if total_chars >= max_chars:
                    break
                raw_body = lf.read_text(encoding="utf-8", errors="replace").strip()
                if not raw_body:
                    continue
                body = compact_lean_for_llm(raw_body, strip_docstrings=False)
                rel_name = lf.relative_to(proj_dir).as_posix()
                remaining = max_chars - total_chars
                if len(body) > remaining:
                    primary_term = root_terms[0] if root_terms else root_decl
                    body = _slice_formal_around_decl(body, primary_term, max_chars=remaining)
                formal_parts.append(f"-- {rel_name}\n{body}")
                total_chars += len(body)
            formal_code = "\n\n".join(formal_parts).strip()
            if root_decl:
                formal_code = f"-- TARGET DECLARATION UNDER REVIEW: {root_decl}\n\n{formal_code}"
        if not formal_code:
            continue

        rel_proj = proj_dir.relative_to(repo_dir).as_posix()
        ds_name = proj_dir.parent.parent.name
        entry = {
            "id": f"lrb_{case_id}",
            "source": f"MechMath/LeanReviewBench/{rel_proj}",
            "dataset": ds_name,
            "project_group": ds_name,
            "decl_root": root_decl,
            "label": label,
            "informal_spec": informal_text,
            "formal_code": formal_code,
            "formal_dir": str(formal_dir) if formal_dir.is_dir() else "",
            "sci_gold": "aligned" if label == "aligned" else "misaligned",
        }
        (aligned_items if label == "aligned" else misaligned_items).append(entry)

    return aligned_items + misaligned_items


def _fetch_leanreviewbench_sample(limit: int, seed: int = 42) -> list[dict[str, Any]]:
    """Fetch a stratified sample from `MechMath/LeanReviewBench` (uses local cache clone if present)."""
    local_clone = Path(".lean-faith-cache/LeanReviewBench")
    if local_clone.is_dir():
        items = _fetch_leanreviewbench_local(local_clone, limit=limit, seed=seed)
        if items:
            return items

    import csv
    import io

    try:
        import httpx  # noqa: F401
    except ImportError as exc:
        raise RuntimeError(
            "Install bench extra (`uv sync --extra bench`) to fetch remote datasets."
        ) from exc

    tree_url = "https://api.github.com/repos/MechMath/LeanReviewBench/git/trees/main?recursive=1"
    resp = _http_get_with_retry(tree_url, timeout=30.0)
    resp.raise_for_status()
    tree = resp.json().get("tree", [])
    blob_paths = [node["path"] for node in tree if node.get("type") == "blob"]

    index_files = sorted(
        p for p in blob_paths if p.startswith("datasets/") and p.endswith("/index.csv")
    )
    raw_base = "https://raw.githubusercontent.com/MechMath/LeanReviewBench/main/"

    candidates_aligned: list[tuple[str, str, str]] = []
    candidates_misaligned: list[tuple[str, str, str]] = []

    for idx_path in index_files:
        ds_dir = idx_path.rsplit("/", 1)[0]
        r = _http_get_with_retry(raw_base + idx_path, timeout=20.0)
        if r.status_code != 200:
            continue
        reader = csv.DictReader(io.StringIO(r.text))
        for row in reader:
            case_id = (row.get("id") or "").strip()
            root_decl = (row.get("root") or "").strip()
            status = (row.get("status") or "").strip().lower()
            if not case_id or status not in ("aligned", "ready", "misaligned"):
                continue
            proj_prefix = f"{ds_dir}/projects/{case_id}"
            if status in ("aligned", "ready"):
                candidates_aligned.append((proj_prefix, case_id, root_decl))
            else:
                candidates_misaligned.append((proj_prefix, case_id, root_decl))

    rng = random.Random(seed)
    rng.shuffle(candidates_aligned)
    rng.shuffle(candidates_misaligned)

    half = limit // 2
    selected = [
        (*c, "aligned") for c in candidates_aligned[: half + 8]
    ] + [
        (*c, "misformalized") for c in candidates_misaligned[: (limit - half) + 8]
    ]

    aligned_items: list[dict[str, Any]] = []
    misaligned_items: list[dict[str, Any]] = []
    for proj_prefix, case_id, root_decl, label in selected:
        if label == "aligned" and len(aligned_items) >= half:
            continue
        if label == "misformalized" and len(misaligned_items) >= (limit - half):
            continue
        if len(aligned_items) >= half and len(misaligned_items) >= (limit - half):
            break
        inf_r = _http_get_with_retry(f"{raw_base}{proj_prefix}/informal.jsonl", timeout=20.0)
        if inf_r.status_code != 200:
            continue
        informal_chunks: list[str] = []
        for line in inf_r.text.splitlines():
            if line.strip():
                try:
                    obj = json.loads(line)
                    if obj.get("text"):
                        informal_chunks.append(str(obj["text"]))
                except json.JSONDecodeError:
                    continue
        informal_text = _slice_informal_spec("\n\n".join(informal_chunks).strip(), root_decl)
        if not informal_text:
            continue

        lean_paths = sorted(
            p for p in blob_paths if p.startswith(f"{proj_prefix}/formal/") and p.endswith(".lean")
        )
        formal_parts: list[str] = []
        total_chars = 0
        max_chars = 12000
        ordered_paths = sorted(lean_paths, key=lambda p: (not p.endswith("Main.lean"), len(p)))
        for lp in ordered_paths[:5]:
            if total_chars >= max_chars:
                break
            fr = _http_get_with_retry(raw_base + lp, timeout=20.0)
            if fr.status_code == 200 and fr.text.strip():
                rel_name = lp.replace(f"{proj_prefix}/", "")
                remaining = max_chars - total_chars
                body = fr.text.strip()
                if len(body) > remaining:
                    body = _slice_formal_around_decl(body, root_decl, max_chars=remaining)
                formal_parts.append(f"-- {rel_name}\n{body}")
                total_chars += len(body)
        formal_code = "\n\n".join(formal_parts).strip()
        if root_decl:
            formal_code = f"-- TARGET DECLARATION UNDER REVIEW: {root_decl}\n\n{formal_code}"
        if not formal_code:
            continue

        ds_parts = proj_prefix.split("/")
        ds_name = ds_parts[1] if len(ds_parts) > 1 else "leanreviewbench"
        entry = {
            "id": f"lrb_{case_id}",
            "source": f"MechMath/LeanReviewBench/{proj_prefix}",
            "dataset": ds_name,
            "project_group": ds_name,
            "decl_root": root_decl,
            "label": label,
            "informal_spec": informal_text,
            "formal_code": formal_code,
            "sci_gold": "aligned" if label == "aligned" else "misaligned",
        }
        (aligned_items if label == "aligned" else misaligned_items).append(entry)

    return aligned_items + misaligned_items


def prepare_mixed_sample(
    out_path: Path,
    total_limit: int = 30,
    seed: int = 42,
    console: Console | None = None,
) -> list[dict[str, Any]]:
    """Build a stratified 50/50 mixed sample from LeanReviewBench + FormalRx-Test."""
    console = console or Console()
    half = total_limit // 2
    items: list[dict[str, Any]] = []

    try:
        lrb = _fetch_leanreviewbench_sample(half, seed=seed)
        console.print(f"[green]Fetched {len(lrb)} items from MechMath/LeanReviewBench[/green]")
        items.extend(lrb)
    except Exception as exc:
        console.print(f"[yellow]Warning: Could not fetch LeanReviewBench ({exc})[/yellow]")

    try:
        frx = _fetch_formalrx_sample(total_limit - len(items), seed=seed)
        console.print(f"[green]Fetched {len(frx)} items from LARK-Lab/FormalRx-Test[/green]")
        items.extend(frx)
    except Exception as exc:
        console.print(f"[yellow]Warning: Could not fetch FormalRx-Test ({exc})[/yellow]")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(items, indent=2, ensure_ascii=False), encoding="utf-8")
    console.print(f"[bold]Saved {len(items)} mixed benchmark items to {out_path}[/bold]")
    return items


def describe_sample_source(
    sample_path: Path,
    items: list[dict[str, Any]],
    *,
    effective_limit: int | None = None,
    was_refreshed: bool = False,
    limit_explicit: bool = False,
) -> dict[str, Any]:
    """Describe sample provenance and subsample boundaries without leaking temp paths."""
    from lean_faith.audit_result import canonical_digest

    sanitized_items = []
    for it in items:
        sanitized_items.append(
            {
                "id": str(it.get("id") or ""),
                "source": str(it.get("source") or "").replace("\\", "/"),
                "dataset": str(it.get("dataset") or ""),
                "project_group": str(it.get("project_group") or ""),
                "decl_root": str(it.get("decl_root") or it.get("decl") or ""),
                "label": str(it.get("label") or ""),
                "sci_gold": str(it.get("sci_gold") or ""),
                "error_category": str(it.get("error_category") or ""),
            }
        )
    sanitized_items.sort(key=lambda r: (r["project_group"], r["id"], r["decl_root"]))
    snapshot_digest = canonical_digest(sanitized_items, namespace="bench_sample_source")

    is_default_cache = sample_path.name == "mixed_sample.json"
    is_subsample = bool(
        effective_limit is not None and len(items) < effective_limit
    ) or (not was_refreshed and is_default_cache)

    note: str | None = None
    if was_refreshed:
        source_kind = "prepared_sample"
        if effective_limit is not None and len(items) < effective_limit:
            note = (
                f"prepared sample contains {len(items)} item(s) (< requested limit {effective_limit}); "
                "treat as partial subsample, not full corpus"
            )
    elif is_subsample:
        source_kind = "cached_subsample"
        if effective_limit is not None and len(items) < effective_limit:
            note = (
                f"loaded existing cached sample with {len(items)} item(s) "
                f"(limit={effective_limit}, explicit={limit_explicit}); "
                "recorded as subsample, not full corpus"
            )
        else:
            note = (
                f"reused existing cached sample ({len(items)} item(s)); "
                "source boundary reflects cached snapshot rather than full corpus"
            )
    else:
        source_kind = "sample_file"

    return {
        "dataset_kind": "mixed",
        "source_kind": source_kind,
        "sample_filename": sample_path.name,
        "entry_count": len(items),
        "is_subsample": is_subsample,
        "snapshot_digest": snapshot_digest,
        "note": note,
    }
