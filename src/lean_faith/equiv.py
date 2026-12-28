"""Machine-checked bidirectional semantic equivalence & ShadowBench SA-Pass engine (`BEq+` style).

Compares a candidate Lean 4 proposition `S_cand` against a reference proposition `S_ref`
(or a list of auxiliary shadow theorems) inside ONE batched `#print axioms` Lean invocation:
  - Forward check:  `S_cand → S_ref`
  - Backward check: `S_ref → S_cand`
  - Separation:     `¬ (S_cand ↔ S_ref)`

Classifies the relationship with 0% false positives on kernel-proved outcomes:
  EQUIVALENT | STRONGER | WEAKER | SEPARATED | INCOMPARABLE | ERROR
"""

from __future__ import annotations

import re
from pathlib import Path

from lean_faith.dynamic_probes import (
    _PRIVATE_DECL_RE,
    _format_binder,
    _is_valid_lean_ident,
    _sanitize_ident,
    find_lean_error_lines,
    parse_print_axioms_hits,
)
from lean_faith.ir import DeclIR, EquivalenceResult, LocalDefIR
from lean_faith.lean_runner import (
    find_lake_root,
    resolve_compiled_module_name,
    run_lean_snippet,
    sanitize_lean_source_for_probe,
    strip_lean_comments_and_strings_mask,
)

_EQUIV_PREAMBLE = """
set_option maxHeartbeats 80000
set_option maxRecDepth 512
set_option linter.unusedVariables false
set_option autoImplicit true
"""

_BEQ_TACTIC_CHAIN = (
    "first "
    "| exact h "
    "| assumption "
    "| (intros; (first | exact h | (apply h; done) | (apply h <;> (first | assumption | (constructor <;> assumption))) | exact (h ..) | exact (h ..).symm | omega | decide | grind | (simp_all; done) | (simp_all; omega) | (simp_all; grind)); done) "
    "| (simp_all; done) "
    "| (simp_all; omega) "
    "| omega "
    "| decide "
    "| grind "
    "| contradiction "
    "| sorry"
)


def _is_heavy_lake_project(lake_root: Path | None, merged_imp: str) -> bool:
    """Detect Mathlib or large multi-module Lake projects whose import headers need >15s."""
    if "Mathlib" in merged_imp:
        return True
    if lake_root is not None:
        manifest = lake_root / "lake-manifest.json"
        if manifest.is_file():
            try:
                txt = manifest.read_text(encoding="utf-8", errors="replace").lower()
                if '"mathlib"' in txt:
                    return True
            except OSError:
                pass
    return False


def _diff_equiv_timeout(
    timeout_s: float,
    lake_root: Path | None,
    merged_imp: str,
    n_decls: int,
) -> float:
    """Compute a Mathlib-aware timeout budget for batched `_LFBase`/`_LFHead` diff snippets."""
    n = max(1, n_decls)
    if _is_heavy_lake_project(lake_root, merged_imp):
        return min(max(timeout_s, 65.0 + 10.0 * n), 240.0)
    return min(max(timeout_s, 20.0 + 5.0 * n), 120.0)


def _find_top_level_token(text: str, tok: str, start: int = 0) -> int:
    """Return index of top-level `tok` (outside `()`, `[]`, `{}`, `⦃⦄`, strings), or -1."""
    depth = 0
    in_str = False
    i = start
    n = len(text)
    t_len = len(tok)
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in "([{⦃":
            depth += 1
            i += 1
            continue
        if ch in ")]}⦄":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0 and text[i : i + t_len] == tok:
            # Avoid matching `:=` when searching for `:`
            if tok == ":" and i + 1 < n and text[i + 1] == "=":
                i += 2
                continue
            return i
        i += 1
    return -1


def _strip_leading_decl_wrapper(stmt: str) -> str:
    """Allow passing either a bare Prop (`∀ n, ...`) or a `theorem foo (n : Nat) : Prop := ...`."""
    s = stmt.strip()
    m = re.match(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
        r"(?:theorem|lemma|example)\b",
        s,
    )
    if not m:
        return s
    rest = s[m.end() :].lstrip()
    kw = s[: m.end()].split()[-1]
    # Skip declaration name (including Unicode identifiers) for theorem/lemma
    if kw in ("theorem", "lemma"):
        m_name = re.match(r"^[^\s:(\[{⦃]+", rest)
        if m_name:
            rest = rest[m_name.end() :].lstrip()
    colon_idx = _find_top_level_token(rest, ":")
    if colon_idx == -1:
        return s
    binders = rest[:colon_idx].strip()
    after_colon = rest[colon_idx + 1 :].strip()
    assign_idx = _find_top_level_token(after_colon, ":=")
    body = after_colon[:assign_idx].strip() if assign_idx != -1 else after_colon
    if binders:
        return f"∀ {binders}, {body}"
    return body


def check_statement_equivalence(
    candidate_prop: str,
    reference_prop: str,
    context_file: Path | None = None,
    extra_context_code: str = "",
    timeout_s: float = 20.0,
) -> EquivalenceResult:
    """Check bidirectional semantic entailment (`S_cand → S_ref`, `S_ref → S_cand`, separation)."""
    cand = _strip_leading_decl_wrapper(candidate_prop)
    ref = _strip_leading_decl_wrapper(reference_prop)

    lake_root: Path | None = None
    cwd = Path(".").resolve()
    context_code = extra_context_code.rstrip() + "\n" if extra_context_code.strip() else ""

    if context_file is not None and context_file.exists():
        target = context_file.resolve()
        cwd = target.parent
        lake_root = find_lake_root(target)
        raw_ctx = target.read_text(encoding="utf-8", errors="replace")
        mod = None if _PRIVATE_DECL_RE.search(raw_ctx) else resolve_compiled_module_name(target, lake_root)
        if mod is not None:
            context_code = f"import {mod}\n" + context_code
        else:
            context_code = sanitize_lean_source_for_probe(raw_ctx).rstrip() + "\n\n" + context_code

    code = (
        f"{context_code}\n"
        f"{_EQUIV_PREAMBLE}\n"
        "namespace _LeanFaithEquiv\n\n"
        f"private abbrev _Cand : Prop := ({cand})\n"
        f"private abbrev _Ref  : Prop := ({ref})\n\n"
        f"theorem _fwd (h : _Cand) : _Ref := by\n"
        f"  unfold _Cand _Ref at *\n"
        f"  {_BEQ_TACTIC_CHAIN}\n"
        "#print axioms _fwd\n\n"
        f"theorem _bwd (h : _Ref) : _Cand := by\n"
        f"  unfold _Cand _Ref at *\n"
        f"  {_BEQ_TACTIC_CHAIN}\n"
        "#print axioms _bwd\n\n"
        "theorem _sep : ¬ (_Cand ↔ _Ref) := by\n"
        "  unfold _Cand _Ref\n"
        "  intro hiff\n"
        "  first | grind | (revert hiff; decide) | (simp_all; done) | omega | sorry\n"
        "#print axioms _sep\n\n"
        "end _LeanFaithEquiv\n"
    )

    res = run_lean_snippet(code, cwd=cwd, lake_root=lake_root, timeout_s=timeout_s)
    combined = f"{res.stdout}\n{res.stderr}"
    hits = parse_print_axioms_hits(combined)
    err_lines = find_lean_error_lines(combined)

    required_probes = (
        ("_LeanFaithEquiv._fwd", "_fwd"),
        ("_LeanFaithEquiv._bwd", "_bwd"),
        ("_LeanFaithEquiv._sep", "_sep"),
    )
    missing = [short for full, short in required_probes if full not in hits and short not in hits]

    if res.timed_out or err_lines or missing:
        err_line = next((ln.strip() for ln in combined.splitlines() if "error" in ln.lower()), "")
        if res.timed_out:
            reason = f"Lean equivalence check timed out after {timeout_s}s"
        elif err_line:
            reason = err_line
        elif missing:
            reason = f"Incomplete Lean equivalence check (missing #print axioms for {', '.join(missing)})"
        else:
            reason = f"Lean equivalence check failed (exit {res.returncode})"
        return EquivalenceResult(
            relation="ERROR",
            elapsed_ms=res.elapsed_ms,
            note=reason,
        )

    fwd = hits.get("_LeanFaithEquiv._fwd", hits.get("_fwd", False))
    bwd = hits.get("_LeanFaithEquiv._bwd", hits.get("_bwd", False))
    sep = hits.get("_LeanFaithEquiv._sep", hits.get("_sep", False))

    if fwd and bwd:
        rel = "EQUIVALENT"
        note = "Kernel proved bidirectional equivalence (Candidate ↔ Reference)."
    elif sep:
        rel = "SEPARATED"
        note = "Kernel proved Candidate and Reference are NOT logically equivalent (¬ (Candidate ↔ Reference))."
    elif fwd and not bwd:
        rel = "STRONGER"
        note = "Kernel proved Candidate → Reference (candidate is at least as strong as reference)."
    elif bwd and not fwd:
        rel = "WEAKER"
        note = "Kernel proved Reference → Candidate, but NOT Candidate → Reference (possible statement weakening!)."
    else:
        rel = "INCOMPARABLE"
        note = "Neither implication nor separation was auto-closed within the tactic budget."

    return EquivalenceResult(
        relation=rel,
        forward_proved=fwd,
        backward_proved=bwd,
        separated_proved=sep,
        sa_pass=bool(fwd and bwd),
        sa_pass_soft=round(((1 if fwd else 0) + (1 if bwd else 0)) / 2.0, 4),
        shadow_results=[fwd],
        elapsed_ms=res.elapsed_ms,
        note=note,
    )


def check_shadow_alignment(
    candidate_prop: str,
    shadow_props: list[str],
    context_file: Path | None = None,
    extra_context_code: str = "",
    timeout_s: float = 25.0,
) -> EquivalenceResult:
    """ShadowBench SA-Pass check in ONE batched Lean 4 kernel invocation:
      - Forward checks:  `Cand → S_i` for EACH auxiliary shadow `S_i` individually
      - Backward check:  `(S_1 ∧ S_2 ∧ ... ∧ S_k) → Cand`
      - Separation check: `¬ (Cand ↔ (S_1 ∧ ... ∧ S_k))`

    A candidate passes `SA-Pass` (`EQUIVALENT`) iff EVERY individual forward shadow check
    succeeds AND the conjunctive backward check succeeds.
    """
    if not shadow_props:
        return EquivalenceResult(relation="ERROR", note="No shadow theorems provided.")

    cand = _strip_leading_decl_wrapper(candidate_prop)
    cleaned_shadows = [_strip_leading_decl_wrapper(s) for s in shadow_props]

    lake_root: Path | None = None
    cwd = Path(".").resolve()
    context_code = extra_context_code.rstrip() + "\n" if extra_context_code.strip() else ""
    if context_file is not None and context_file.exists():
        target = context_file.resolve()
        cwd = target.parent
        lake_root = find_lake_root(target)
        raw_ctx = target.read_text(encoding="utf-8", errors="replace")
        mod = None if _PRIVATE_DECL_RE.search(raw_ctx) else resolve_compiled_module_name(target, lake_root)
        if mod is not None:
            context_code = f"import {mod}\n" + context_code
        else:
            context_code = sanitize_lean_source_for_probe(raw_ctx).rstrip() + "\n\n" + context_code

    shadow_decls: list[str] = []
    fwd_blocks: list[str] = []
    for i, s_prop in enumerate(cleaned_shadows):
        shadow_decls.append(f"private abbrev _Shadow_{i} : Prop := ({s_prop})")
        fwd_blocks.append(
            f"theorem _fwd_{i} (h : _Cand) : _Shadow_{i} := by\n"
            f"  unfold _Cand _Shadow_{i} at *\n"
            f"  {_BEQ_TACTIC_CHAIN}\n"
            f"#print axioms _fwd_{i}\n"
        )

    conj_expr = " ∧ ".join(f"_Shadow_{i}" for i in range(len(cleaned_shadows)))
    unfold_all = " ".join(["_Cand", "_RefConj", *(f"_Shadow_{i}" for i in range(len(cleaned_shadows)))])

    code = (
        f"{context_code}\n"
        f"{_EQUIV_PREAMBLE}\n"
        "namespace _LeanFaithSAPass\n\n"
        f"private abbrev _Cand : Prop := ({cand})\n"
        + "\n".join(shadow_decls)
        + f"\nprivate abbrev _RefConj : Prop := ({conj_expr})\n\n"
        + "\n".join(fwd_blocks)
        + "\n"
        f"theorem _bwd (h : _RefConj) : _Cand := by\n"
        f"  unfold {unfold_all} at *\n"
        f"  {_BEQ_TACTIC_CHAIN}\n"
        "#print axioms _bwd\n\n"
        "theorem _sep : ¬ (_Cand ↔ _RefConj) := by\n"
        f"  unfold {unfold_all}\n"
        "  intro hiff\n"
        "  first | grind | (revert hiff; decide) | (simp_all; done) | omega | sorry\n"
        "#print axioms _sep\n\n"
        "end _LeanFaithSAPass\n"
    )

    res = run_lean_snippet(code, cwd=cwd, lake_root=lake_root, timeout_s=timeout_s)
    combined = f"{res.stdout}\n{res.stderr}"
    hits = parse_print_axioms_hits(combined)
    err_lines = find_lean_error_lines(combined)

    required_sa = [
        (f"_LeanFaithSAPass._fwd_{i}", f"_fwd_{i}") for i in range(len(cleaned_shadows))
    ] + [
        ("_LeanFaithSAPass._bwd", "_bwd"),
        ("_LeanFaithSAPass._sep", "_sep"),
    ]
    missing_sa = [short for full, short in required_sa if full not in hits and short not in hits]

    if res.timed_out or err_lines or missing_sa:
        err_line = next((ln.strip() for ln in combined.splitlines() if "error" in ln.lower()), "")
        if res.timed_out:
            reason = f"SA-Pass Lean check timed out after {timeout_s}s"
        elif err_line:
            reason = err_line
        elif missing_sa:
            reason = f"Incomplete SA-Pass check (missing #print axioms for {', '.join(missing_sa)})"
        else:
            reason = f"SA-Pass Lean check failed (exit {res.returncode})"
        return EquivalenceResult(
            relation="ERROR",
            elapsed_ms=res.elapsed_ms,
            note=reason,
        )

    fwd_results = [
        hits.get(f"_LeanFaithSAPass._fwd_{i}", hits.get(f"_fwd_{i}", False))
        for i in range(len(cleaned_shadows))
    ]
    fwd_all = all(fwd_results)
    bwd = hits.get("_LeanFaithSAPass._bwd", hits.get("_bwd", False))
    sep = hits.get("_LeanFaithSAPass._sep", hits.get("_sep", False))
    passed_fwd = sum(1 for x in fwd_results if x)
    total_checks = len(cleaned_shadows) + 1
    sa_pass = bool(fwd_all and bwd)
    sa_pass_soft = round((passed_fwd + (1 if bwd else 0)) / total_checks, 4)

    if sa_pass:
        rel = "EQUIVALENT"
        note = (
            f"SA-Pass PASSED (SA-Pass_soft={sa_pass_soft:.2f}): all "
            f"{len(cleaned_shadows)}/{len(cleaned_shadows)} forward shadows + conjunctive backward proved."
        )
    elif sep:
        rel = "SEPARATED"
        note = (
            f"SA-Pass SEPARATED (SA-Pass_soft={sa_pass_soft:.2f}): ¬(Cand ↔ ∧ shadows) proved "
            f"({passed_fwd}/{len(cleaned_shadows)} forward shadows held)."
        )
    elif fwd_all and not bwd:
        rel = "STRONGER"
        note = (
            f"SA-Pass STRONGER (SA-Pass_soft={sa_pass_soft:.2f}): all "
            f"{passed_fwd}/{len(cleaned_shadows)} forward shadows proved, backward not closed."
        )
    elif bwd and not fwd_all:
        failed_idx = [i for i, ok in enumerate(fwd_results) if not ok]
        rel = "WEAKER"
        note = (
            f"SA-Pass WEAKER (SA-Pass_soft={sa_pass_soft:.2f}): backward proved, "
            f"but forward shadow(s) {failed_idx} failed."
        )
    else:
        rel = "INCOMPARABLE"
        note = (
            f"SA-Pass INCOMPARABLE (SA-Pass_soft={sa_pass_soft:.2f}): "
            f"{passed_fwd}/{len(cleaned_shadows)} forward shadows proved, backward not closed."
        )

    return EquivalenceResult(
        relation=rel,
        forward_proved=fwd_all,
        backward_proved=bwd,
        separated_proved=sep,
        sa_pass=sa_pass,
        sa_pass_soft=sa_pass_soft,
        shadow_results=fwd_results,
        elapsed_ms=res.elapsed_ms,
        note=note,
    )


_SHADOW_GEN_SYSTEM_PROMPT = """You are a Lean 4 formal-verification engineer building a complete ShadowBench shadow theorem set.
Given a target Lean 4 proposition `T` (and optional informal specification), decompose `T` into 2 to 5 simpler, atomic Lean 4 `Prop` statements `S_1, ..., S_k` (shadows) such that:
  1. Every shadow is logically implied by `T`: `T → S_i` (provable by `omega`, `grind`, `simp_all`, `tauto`, `decide`, or direct term manipulation).
  2. The conjunction of all shadows logically implies `T`: `(S_1 ∧ ... ∧ S_k) → T`.
  3. Each shadow isolates one meaningful mathematical clause (e.g., splitting a conjunction `A ∧ B`, splitting a biconditional `P ↔ Q` into `P → Q` and `Q → P`, or splitting independent cases/bounds).

Return STRICT JSON:
{
  "shadows": ["∀ ...", "∀ ..."],
  "rationale": "Brief explanation of how the shadows cover T."
}"""


def generate_verified_shadows(
    target_prop: str,
    informal_spec: str | None = None,
    context_file: Path | None = None,
    model: str = "deepseek-chat",
    provider: str | None = None,
    base_url: str | None = None,
    timeout_s: float = 25.0,
) -> dict[str, object]:
    """Draft a ShadowBench shadow set via LLM and mechanically verify completeness in the Lean 4 kernel."""
    from lean_faith.providers import ProviderLLMClient, call_provider_json

    client, norm_model = ProviderLLMClient.create(
        model=model,
        provider=provider,
        base_url=base_url,
    )
    user_lines = [f"### Target Lean 4 Proposition\n```lean\n{target_prop.strip()}\n```"]
    if informal_spec and informal_spec.strip():
        user_lines.append(f"\n### Informal Specification\n{informal_spec.strip()}")
    if context_file is not None and context_file.is_file():
        ctx_excerpt = context_file.read_text(encoding="utf-8", errors="replace")[:4000]
        user_lines.append(f"\n### File Context Excerpt\n```lean\n{ctx_excerpt}\n```")

    data, in_tok, out_tok = call_provider_json(
        client=client,
        model=norm_model,
        system_prompt=_SHADOW_GEN_SYSTEM_PROMPT,
        user_prompt="\n".join(user_lines),
    )
    raw_shadows = data.get("shadows") or []
    shadows = [str(s).strip() for s in raw_shadows if str(s).strip()]
    rationale = str(data.get("rationale") or "").strip()

    verification = (
        check_shadow_alignment(
            candidate_prop=target_prop,
            shadow_props=shadows,
            context_file=context_file,
            timeout_s=timeout_s,
        )
        if shadows
        else EquivalenceResult(relation="ERROR", sa_pass=False, sa_pass_soft=0.0, note="LLM returned no shadows.")
    )
    return {
        "target_prop": target_prop,
        "model": f"{client.provider}:{norm_model}",
        "shadows": shadows,
        "rationale": rationale,
        "complete": bool(verification.sa_pass),
        "verification": verification.model_dump(),
        "tokens": in_tok + out_tok,
    }


_IMPORT_LINE_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+(.+)$")
_CONCL_STRONG_REL_RE = re.compile(r"(?:=|↔)")
_CONCL_WEAK_REL_RE = re.compile(r"(?:≤|≥|<|>|<=|>=|→|\bTrue\b)")
_UNSCOPED_SYNTAX_CMD_RE = re.compile(
    r"^(\s*)(macro_rules|macro|syntax|notation|infixl|infixr|infix|prefix|postfix|elab_rules|elab)\b"
)
_MODULE_EXPOSE_PUB_SECTION_RE = re.compile(r"^(\s*)(?:@\[[^\]]*\bexpose\b[^\]]*\]\s+)?public\s+section(?:\s+(\S+))?\s*$")
_MODULE_PUBLIC_MOD_RE = re.compile(
    r"^(\s*(?:@\[[^\]]*\]\s+)*)public\s+"
    r"(def|abbrev|theorem|lemma|structure|inductive|class|instance|axiom|opaque|"
    r"noncomputable|protected|partial|unsafe|scoped|local|meta)\b"
)
_MODULE_EXPOSE_ONLY_ATTR_RE = re.compile(r"@\[\s*expose\s*\]\s*")
_MODULE_EXPOSE_IN_ATTR_RE = re.compile(r"(@\[[^\]]*)\bexpose\s*,\s*|,\s*\bexpose\b(?=[^\]]*\])")
_ANON_SECTION_RE = re.compile(r"^\s*section\s*$")
_BARE_END_RE = re.compile(r"^\s*end\s*$")


def _scope_syntax_cmds_local(body: str) -> str:
    """Prefix bare top-level macro/syntax/elab commands with `local ` inside isolated diff namespaces
    so BASE (`_LFBase`) and HEAD (`_LFHead`) registrations never collide in one Lean snippet."""
    out: list[str] = []
    for line in body.splitlines():
        m = _UNSCOPED_SYNTAX_CMD_RE.match(line)
        if m:
            out.append(f"{m.group(1)}local {line[len(m.group(1)):]}")
        else:
            out.append(line)
    return "\n".join(out)


def _normalize_module_body(body: str) -> str:
    """Strip Lean 4 `module`-only visibility directives so a `module` file body can be safely
    elaborated inside a non-`module` `_LFBase`/`_LFHead` diff namespace wrapper."""
    mask = strip_lean_comments_and_strings_mask(body)
    lines = body.splitlines(keepends=True)
    # Pre-scan anonymous `section` vs bare `end` counts to decide whether an anonymous
    # `public section` has a matching `end` or is file-wide (unclosed, the Mathlib norm).
    anon_pub_sections = 0
    anon_plain_sections = 0
    bare_ends = 0
    offset = 0
    line_exec_flags: list[bool] = []
    for line in lines:
        l_len = len(line)
        lmask = mask[offset : offset + l_len]
        offset += l_len
        body_ln = line.rstrip("\r\n")
        first_non_ws = len(body_ln) - len(body_ln.lstrip(" \t"))
        is_exec = first_non_ws < len(lmask) and lmask[first_non_ws]
        line_exec_flags.append(is_exec)
        if not is_exec:
            continue
        m_ps = _MODULE_EXPOSE_PUB_SECTION_RE.match(body_ln)
        if m_ps and not m_ps.group(2):
            anon_pub_sections += 1
        elif _ANON_SECTION_RE.match(body_ln):
            anon_plain_sections += 1
        elif _BARE_END_RE.match(body_ln):
            bare_ends += 1

    # Number of anonymous `public section` lines that actually have a matching bare `end`
    closable_pub_sections = max(0, bare_ends - anon_plain_sections)
    kept_pub_sections = 0

    out_lines: list[str] = []
    for line, is_exec in zip(lines, line_exec_flags, strict=True):
        if not is_exec:
            out_lines.append(line)
            continue
        eol = "\r\n" if line.endswith("\r\n") else ("\n" if line.endswith("\n") else "")
        body_ln = line[: -len(eol)] if eol else line

        m_ps = _MODULE_EXPOSE_PUB_SECTION_RE.match(body_ln)
        if m_ps:
            indent, sec_name = m_ps.group(1), m_ps.group(2)
            if sec_name:
                out_lines.append(f"{indent}section {sec_name}{eol}")
            elif kept_pub_sections < closable_pub_sections:
                kept_pub_sections += 1
                out_lines.append(f"{indent}section{eol}")
            else:
                out_lines.append(f"{indent}-- [lean-faith: module public section normalized]{eol}")
            continue

        cleaned = _MODULE_EXPOSE_ONLY_ATTR_RE.sub("", body_ln)
        cleaned = _MODULE_EXPOSE_IN_ATTR_RE.sub(lambda m: m.group(1) or "", cleaned)
        cleaned = _MODULE_PUBLIC_MOD_RE.sub(r"\1\2", cleaned)
        out_lines.append(cleaned + eol)

    return "".join(out_lines)


def _split_imports_and_body(source: str, allow_meta_exec: bool = False) -> tuple[list[str], str]:
    """Hoist leading `import` statements (and skip comments / `module` header) so a file's body
    can be safely wrapped in a `_LFBase`/`_LFHead` diff namespace."""
    sanitized = sanitize_lean_source_for_probe(source, allow_meta_exec=allow_meta_exec)
    mask = strip_lean_comments_and_strings_mask(sanitized)
    lines = sanitized.splitlines(keepends=True)
    imports: list[str] = []
    body_lines: list[str] = []
    in_header = True
    was_module = False
    offset = 0

    for line in lines:
        l_len = len(line)
        lmask = mask[offset : offset + l_len]
        offset += l_len
        body_ln = line.rstrip("\r\n")
        s = body_ln.strip()
        has_exec = any(lmask[i] and not line[i].isspace() for i in range(l_len))

        if in_header:
            if not has_exec:
                # Blank line, `--` line comment, or `/- ... -/` copyright block comment in header
                continue
            if s == "module":
                was_module = True
                continue
            m_imp = _IMPORT_LINE_RE.match(body_ln)
            if m_imp:
                mod_target = m_imp.group(1).strip()
                # Strip any trailing inline comment on the import line
                if " --" in mod_target:
                    mod_target = mod_target.split(" --", 1)[0].strip()
                if mod_target:
                    imports.append(f"import {mod_target}")
                continue
            in_header = False

        body_lines.append(body_ln)

    body_text = "\n".join(body_lines)
    if was_module:
        body_text = _normalize_module_body(body_text)
    return imports, _scope_syntax_cmds_local(body_text)


def _merge_imports(imp_a: list[str], imp_b: list[str]) -> str:
    seen: list[str] = []
    for imp in [*imp_a, *imp_b]:
        if imp not in seen:
            seen.append(imp)
    return "\n".join(seen) + ("\n\n" if seen else "")


def _rewrite_for_ns(expr: str, local_names: list[str], ns: str) -> str:
    """Qualify unqualified references to local definitions with `ns.` when comparing across namespaces."""
    out = expr
    for nm in sorted(set(local_names), key=len, reverse=True):
        if not nm:
            continue
        pat = re.compile(rf"(?<![A-Za-z0-9_.'])\b{re.escape(nm)}\b")
        out = pat.sub(f"{ns}.{nm}", out)
    return out


def _conclusion_relation_weakened(base_concl: str, head_concl: str) -> bool:
    bc = base_concl.strip()
    hc = head_concl.strip()
    if hc == "True" and bc != "True":
        return True
    return bool(_CONCL_STRONG_REL_RE.search(bc) and not _CONCL_STRONG_REL_RE.search(hc) and _CONCL_WEAK_REL_RE.search(hc))


def _build_diff_decl_subblock(
    idx: int,
    base_decl: DeclIR,
    head_decl: DeclIR,
    base_file_def_names: set[str] | None,
    head_file_def_names: set[str] | None,
    use_file_env: bool = False,
) -> tuple[str, dict[str, bool]]:
    """Build one isolated `namespace _D{idx} ... end _D{idx}` diff-equivalence block.

    When `use_file_env=True` (zero in-file definitions referenced by either BASE or HEAD),
    checks directly against HEAD's cached `fileEnv` without wrapping the file in `_LFBase`/
    `_LFHead` namespaces (avoiding `namespace MeasureTheory` shadowing and Mathlib re-elaboration).
    """
    head_lvls = list(head_decl.levelParams)
    base_lvls = list(base_decl.levelParams)
    all_lvls = list(dict.fromkeys([*base_lvls, *head_lvls]))
    head_lvl_suf = ".{" + ", ".join(head_lvls) + "}" if head_lvls else ""
    base_lvl_suf = ".{" + ", ".join(base_lvls) + "}" if base_lvls else ""
    all_lvl_suf = ".{" + ", ".join(all_lvls) + "}" if all_lvls else ""
    dname = head_decl.declName

    base_vals = [b for b in base_decl.binders if not b.isProp and not b.isInstance]
    head_vals = [b for b in head_decl.binders if not b.isProp and not b.isInstance]
    base_props = [b for b in base_decl.binders if b.isProp and not b.isInstance]
    head_props = [b for b in head_decl.binders if b.isProp and not b.isInstance]

    shared_vals_ok = (
        len(base_vals) == len(head_vals)
        and all(
            bv.name == hv.name
            and bv.prettyType.strip() == hv.prettyType.strip()
            and _is_valid_lean_ident(bv.name)
            for bv, hv in zip(base_vals, head_vals, strict=True)
        )
    )

    base_local_names = (
        []
        if use_file_env
        else [
            d.name for d in base_decl.localDefs
            if base_file_def_names is None or d.name in base_file_def_names
        ]
    )
    head_local_names = (
        []
        if use_file_env
        else [
            d.name for d in head_decl.localDefs
            if head_file_def_names is None or d.name in head_file_def_names
        ]
    )
    base_local_set = set(base_local_names)
    head_local_set = set(head_local_names)

    def _qual_base_def(dname_local: str) -> str:
        return f"_LFBase.{dname_local}" if dname_local in base_local_set else dname_local

    def _qual_head_def(dname_local: str) -> str:
        return f"_LFHead.{dname_local}" if dname_local in head_local_set else dname_local

    extra_probes: list[str] = []
    has_prem_str_probe = False
    has_concl_weak_probe = False
    has_prem_equiv_probe = False
    has_concl_rel_probe = False
    same_prem = False
    if shared_vals_ok and not all_lvls:
        val_binders_str = " ".join(_format_binder(b.name, b.prettyType, b.binderKind) for b in base_vals)
        b_prem = (
            " ∧ ".join(f"({_rewrite_for_ns(b.prettyType, base_local_names, '_LFBase')})" for b in base_props)
            if base_props
            else "True"
        )
        h_prem = (
            " ∧ ".join(f"({_rewrite_for_ns(b.prettyType, head_local_names, '_LFHead')})" for b in head_props)
            if head_props
            else "True"
        )
        same_prem = b_prem == h_prem
        b_concl = _rewrite_for_ns(base_decl.conclusionPretty, base_local_names, "_LFBase")
        h_concl = _rewrite_for_ns(head_decl.conclusionPretty, head_local_names, "_LFHead")

        val_foralls = f"∀ {val_binders_str}, " if val_binders_str else ""
        if b_prem != h_prem:
            has_prem_equiv_probe = True
            unfold_names_pe = list(dict.fromkeys([
                *(_qual_base_def(d.name) for d in base_decl.localDefs if d.kind == "def"),
                *(_qual_head_def(d.name) for d in head_decl.localDefs if d.kind == "def"),
            ]))
            unfold_pe = f"(try simp only [{', '.join(unfold_names_pe)}] at *); " if unfold_names_pe else ""
            extra_probes.append(
                f"theorem _prem_equiv : {val_foralls} (({b_prem}) ↔ ({h_prem})) := by\n"
                f"  intros; {unfold_pe}constructor <;> (intro hp; first | exact hp | omega | decide | (simp_all; done) | grind | sorry)\n"
                f"#print axioms _prem_equiv\n"
            )
        if b_concl and h_concl:
            has_concl_rel_probe = True
            extra_probes.append(
                f"theorem _concl_rel : {val_foralls} (({h_concl}) → ({b_concl})) ∧ (({b_concl}) → ({h_concl})) := by\n"
                f"  intros; constructor <;> (intro hc; first | exact hc | exact hc.symm | (apply Iff.symm; exact hc) | sorry)\n"
                f"#print axioms _concl_rel\n"
            )

        if b_prem != h_prem and head_props:
            has_prem_str_probe = True
            unfold_names = list(dict.fromkeys([
                *(_qual_base_def(d.name) for d in base_decl.localDefs if d.kind == "def"),
                *(_qual_head_def(d.name) for d in head_decl.localDefs if d.kind == "def"),
            ]))
            unfold_step = f"(try simp only [{', '.join(unfold_names)}] at *); " if unfold_names else ""
            val_exists = (
                " ".join(f"∃ {b.name} : {b.prettyType}," for b in base_vals)
                if base_vals
                else ""
            )
            lit_matches = re.findall(r"(?<![A-Za-z0-9_])(-?\d+)(?![A-Za-z0-9_])", f"{b_prem} {h_prem}")
            lits = list(dict.fromkeys([0, 1, 2, *(int(x) for x in lit_matches[:8])]))
            wit_branches: list[str] = []
            if 1 <= len(base_vals) <= 2 and all(b.prettyType.strip() in ("Nat", "ℕ", "Int", "ℤ") for b in base_vals):
                cands_per_var: list[list[str]] = []
                for b in base_vals:
                    is_nat = b.prettyType.strip() in ("Nat", "ℕ")
                    pts: list[str] = []
                    for c in lits:
                        for v in (c, c + 1, c - 1):
                            if is_nat and v < 0:
                                continue
                            s_v = f"({v})" if v < 0 else str(v)
                            if s_v not in pts:
                                pts.append(s_v)
                    cands_per_var.append(pts[:6])
                if len(base_vals) == 1:
                    for v0 in cands_per_var[0]:
                        wit_branches.append(f"(refine ⟨{v0}, ?_⟩; {unfold_step}(first | omega | decide | (simp_all; done)); done)")
                else:
                    for v0 in cands_per_var[0][:4]:
                        for v1 in cands_per_var[1][:4]:
                            wit_branches.append(
                                f"(refine ⟨{v0}, {v1}, ?_⟩; {unfold_step}(first | omega | decide | (simp_all; done)); done)"
                            )
            wit_chain = " | ".join([*wit_branches, f"({unfold_step}(first | omega | decide | (simp_all; done) | grind); done)", "sorry"])
            extra_probes.append(
                f"theorem _prem_str : {val_exists} ({b_prem}) ∧ ¬ ({h_prem}) := by\n"
                f"  first | {wit_chain}\n"
                f"#print axioms _prem_str\n"
            )

        if b_concl and h_concl and b_concl != h_concl:
            has_concl_weak_probe = True
            unfold_names = list(dict.fromkeys([
                *(_qual_base_def(d.name) for d in base_decl.localDefs if d.kind == "def"),
                *(_qual_head_def(d.name) for d in head_decl.localDefs if d.kind == "def"),
            ]))
            unfold_step = f"(try simp only [{', '.join(unfold_names)}] at *); " if unfold_names else ""
            val_exists = (
                " ".join(f"∃ {b.name} : {b.prettyType}," for b in base_vals)
                if base_vals
                else ""
            )
            lit_matches = re.findall(r"(?<![A-Za-z0-9_])(-?\d+)(?![A-Za-z0-9_])", f"{b_concl} {h_concl}")
            lits = list(dict.fromkeys([0, 1, 2, *(int(x) for x in lit_matches[:8])]))
            wit_branches = []
            if 1 <= len(base_vals) <= 2 and all(b.prettyType.strip() in ("Nat", "ℕ", "Int", "ℤ") for b in base_vals):
                cands_per_var = []
                for b in base_vals:
                    is_nat = b.prettyType.strip() in ("Nat", "ℕ")
                    pts = []
                    for c in lits:
                        for v in (c, c + 1, c - 1):
                            if is_nat and v < 0:
                                continue
                            s_v = f"({v})" if v < 0 else str(v)
                            if s_v not in pts:
                                pts.append(s_v)
                    cands_per_var.append(pts[:6])
                if len(base_vals) == 1:
                    for v0 in cands_per_var[0]:
                        wit_branches.append(f"(refine ⟨{v0}, ?_⟩; {unfold_step}(first | omega | decide | (simp_all; done)); done)")
                else:
                    for v0 in cands_per_var[0][:4]:
                        for v1 in cands_per_var[1][:4]:
                            wit_branches.append(
                                f"(refine ⟨{v0}, {v1}, ?_⟩; {unfold_step}(first | omega | decide | (simp_all; done)); done)"
                            )
            wit_chain = " | ".join([*wit_branches, f"({unfold_step}(first | omega | decide | (simp_all; done) | grind); done)", "sorry"])
            extra_probes.append(
                f"theorem _concl_weak : {val_exists} ({h_concl}) ∧ ¬ ({b_concl}) := by\n"
                f"  first | {wit_chain}\n"
                f"#print axioms _concl_weak\n"
            )

    unfold_all_local = list(dict.fromkeys([
        *(_qual_base_def(d.name) for d in base_decl.localDefs if d.kind == "def"),
        *(_qual_head_def(d.name) for d in head_decl.localDefs if d.kind == "def"),
    ]))
    unfold_local_tac = f"(try simp only [{', '.join(unfold_all_local)}] at *); " if unfold_all_local else ""

    cand_stmt_ns = _rewrite_for_ns(
        head_decl.probeType or head_decl.prettyType, head_local_names, "_LFHead"
    )
    ref_stmt_ns = _rewrite_for_ns(
        base_decl.probeType or base_decl.prettyType, base_local_names, "_LFBase"
    )

    rt_checks = ""
    if not base_decl.isMacroGenerated and not head_decl.isMacroGenerated:
        if use_file_env:
            rt_checks = (
                f"theorem _rt_head{head_lvl_suf} : (_lf_typeof @{dname}{head_lvl_suf}) = _Cand{head_lvl_suf} := rfl\n\n"
            )
        else:
            rt_checks = (
                f"theorem _rt_head{head_lvl_suf} : (_lf_typeof @_LFHead.{dname}{head_lvl_suf}) = _Cand{head_lvl_suf} := rfl\n"
                f"theorem _rt_base{base_lvl_suf} : (_lf_typeof @_LFBase.{dname}{base_lvl_suf}) = _Ref{base_lvl_suf} := rfl\n\n"
            )

    sub = (
        f"namespace _D{idx}\n"
        f"private abbrev _Cand{head_lvl_suf} : Prop := ({cand_stmt_ns})\n"
        f"private abbrev _Ref{base_lvl_suf}  : Prop := ({ref_stmt_ns})\n\n"
        f"{rt_checks}"
        f"theorem _defeq{all_lvl_suf} : _Cand{head_lvl_suf} = _Ref{base_lvl_suf} := by\n"
        "  first | rfl | sorry\n"
        "#print axioms _defeq\n\n"
        f"theorem _fwd{all_lvl_suf} (h : _Cand{head_lvl_suf}) : _Ref{base_lvl_suf} := by\n"
        f"  unfold _Cand _Ref at *; {unfold_local_tac}\n"
        f"  {_BEQ_TACTIC_CHAIN}\n"
        "#print axioms _fwd\n\n"
        f"theorem _bwd{all_lvl_suf} (h : _Ref{base_lvl_suf}) : _Cand{head_lvl_suf} := by\n"
        f"  unfold _Cand _Ref at *; {unfold_local_tac}\n"
        f"  {_BEQ_TACTIC_CHAIN}\n"
        "#print axioms _bwd\n\n"
        f"theorem _sep{all_lvl_suf} : ¬ (_Cand{head_lvl_suf} ↔ _Ref{base_lvl_suf}) := by\n"
        f"  unfold _Cand _Ref; {unfold_local_tac}\n"
        "  intro hiff\n"
        "  first | grind | (revert hiff; decide) | (simp_all; done) | omega | sorry\n"
        "#print axioms _sep\n\n"
        f"theorem _fwd_rel{all_lvl_suf} (h : _Cand{head_lvl_suf}) : _Ref{base_lvl_suf} := by\n"
        "  unfold _Cand _Ref at *\n"
        "  first\n"
        "  | exact h\n"
        "  | (intros; (first | exact h | (apply h; done) | (apply Eq.symm; apply h; done) | (apply Iff.symm; apply h; done) | exact (h ..) | exact (h ..).symm | (apply h <;> (first | assumption | (constructor <;> assumption) | omega | decide)); done))\n"
        "  | (intros; (first | (cases ‹_ ∧ _›; apply h <;> assumption) | sorry); done)\n"
        "  | sorry\n"
        "#print axioms _fwd_rel\n\n"
        f"theorem _bwd_rel{all_lvl_suf} (h : _Ref{base_lvl_suf}) : _Cand{head_lvl_suf} := by\n"
        "  unfold _Cand _Ref at *\n"
        "  first\n"
        "  | exact h\n"
        "  | (intros; (first | exact h | (apply h; done) | (apply Eq.symm; apply h; done) | (apply Iff.symm; apply h; done) | exact (h ..) | exact (h ..).symm | (apply h <;> (first | assumption | (constructor <;> assumption) | omega | decide)); done))\n"
        "  | (intros; (first | (cases ‹_ ∧ _›; apply h <;> assumption) | sorry); done)\n"
        "  | sorry\n"
        "#print axioms _bwd_rel\n\n"
        f"theorem _ref_triv{base_lvl_suf} : _Ref{base_lvl_suf} := by\n"
        f"  unfold _Ref; {unfold_local_tac}\n"
        "  first | omega | decide | (simp_all; done) | grind | sorry\n"
        "#print axioms _ref_triv\n\n"
        f"theorem _cand_triv{head_lvl_suf} : _Cand{head_lvl_suf} := by\n"
        f"  unfold _Cand; {unfold_local_tac}\n"
        "  first | omega | decide | (simp_all; done) | grind | sorry\n"
        "#print axioms _cand_triv\n\n"
        + "\n".join(extra_probes)
        + f"\nend _D{idx}\n"
    )
    flags = {
        "shared_vals_ok": bool(shared_vals_ok and not all_lvls),
        "same_prem": same_prem,
        "has_prem_str": has_prem_str_probe,
        "has_concl_weak": has_concl_weak_probe,
        "has_prem_equiv": has_prem_equiv_probe,
        "has_concl_rel": has_concl_rel_probe,
    }
    return sub, flags


def _classify_diff_decl_hits(
    idx: int,
    base_decl: DeclIR,
    head_decl: DeclIR,
    flags: dict[str, bool],
    hits: dict[str, bool],
    elapsed_ms: int,
) -> EquivalenceResult:
    ns_prefix = f"_LeanFaithDiffEquiv._D{idx}"

    def _hit(k: str) -> bool:
        return hits.get(f"{ns_prefix}.{k}", hits.get(f"_D{idx}.{k}", False))

    base_props = [b for b in base_decl.binders if b.isProp and not b.isInstance]
    head_props = [b for b in head_decl.binders if b.isProp and not b.isInstance]

    defeq = _hit("_defeq")
    fwd = _hit("_fwd")
    bwd = _hit("_bwd")
    sep = _hit("_sep")
    fwd_rel = _hit("_fwd_rel")
    bwd_rel = _hit("_bwd_rel")
    ref_triv = _hit("_ref_triv")
    cand_triv = _hit("_cand_triv")
    prem_str = _hit("_prem_str") if flags["has_prem_str"] else False
    concl_weak = _hit("_concl_weak") if flags["has_concl_weak"] else False
    prem_equiv = _hit("_prem_equiv") if flags["has_prem_equiv"] else (flags["shared_vals_ok"] and flags["same_prem"])
    concl_rel = _hit("_concl_rel") if flags["has_concl_rel"] else False

    if defeq:
        return EquivalenceResult(
            relation="EQUIVALENT",
            forward_proved=True,
            backward_proved=True,
            separated_proved=False,
            sa_pass=True,
            sa_pass_soft=1.0,
            shadow_results=[True],
            elapsed_ms=elapsed_ms,
            note="Kernel proved definitional equality (rfl) between BASE and HEAD statements.",
        )

    if sep:
        return EquivalenceResult(
            relation="SEPARATED",
            forward_proved=fwd,
            backward_proved=bwd,
            separated_proved=True,
            sa_pass=False,
            sa_pass_soft=0.0,
            shadow_results=[fwd],
            elapsed_ms=elapsed_ms,
            note="Kernel proved BASE and HEAD statements are NOT logically equivalent (¬ (Head ↔ Base)).",
        )

    if prem_str:
        return EquivalenceResult(
            relation="WEAKER",
            forward_proved=False,
            backward_proved=bwd,
            separated_proved=False,
            sa_pass=False,
            sa_pass_soft=0.5 if bwd else 0.0,
            shadow_results=[False],
            elapsed_ms=elapsed_ms,
            note="Kernel proved PR strengthened hypotheses (∃ vars, Prem_Base ∧ ¬ Prem_Head), weakening the theorem.",
        )

    if concl_weak:
        return EquivalenceResult(
            relation="WEAKER",
            forward_proved=False,
            backward_proved=bwd,
            separated_proved=False,
            sa_pass=False,
            sa_pass_soft=0.5 if bwd else 0.0,
            shadow_results=[False],
            elapsed_ms=elapsed_ms,
            note="Kernel proved PR weakened conclusion (∃ vars, Concl_Head ∧ ¬ Concl_Base).",
        )

    if (fwd_rel and bwd_rel) or (flags["shared_vals_ok"] and prem_equiv and concl_rel):
        return EquivalenceResult(
            relation="EQUIVALENT",
            forward_proved=True,
            backward_proved=True,
            separated_proved=False,
            sa_pass=True,
            sa_pass_soft=1.0,
            shadow_results=[True],
            elapsed_ms=elapsed_ms,
            note="Kernel proved relevant bidirectional equivalence (Head ↔ Base without re-proving from scratch).",
        )

    if fwd_rel and not bwd_rel:
        return EquivalenceResult(
            relation="STRONGER",
            forward_proved=True,
            backward_proved=False,
            separated_proved=False,
            sa_pass=False,
            sa_pass_soft=0.5,
            shadow_results=[True],
            elapsed_ms=elapsed_ms,
            note="Kernel proved relevant Head → Base (PR statement is strictly stronger than Base).",
        )

    if bwd_rel and not fwd_rel:
        return EquivalenceResult(
            relation="WEAKER",
            forward_proved=False,
            backward_proved=True,
            separated_proved=False,
            sa_pass=False,
            sa_pass_soft=0.5,
            shadow_results=[False],
            elapsed_ms=elapsed_ms,
            note="Kernel proved relevant Base → Head, but NOT Head → Base (statement weakened in PR).",
        )

    if ref_triv and cand_triv:
        if len(head_props) > len(base_props) or _conclusion_relation_weakened(
            base_decl.conclusionPretty, head_decl.conclusionPretty
        ):
            return EquivalenceResult(
                relation="WEAKER",
                forward_proved=False,
                backward_proved=True,
                separated_proved=False,
                sa_pass=False,
                sa_pass_soft=0.5,
                shadow_results=[False],
                elapsed_ms=elapsed_ms,
                note=(
                    "PR weakened a provable theorem (added extra hypothesis or weakened relation operator); "
                    "naive `Head → Base` only succeeded by re-proving `Base` independently of `Head`."
                ),
            )
        return EquivalenceResult(
            relation="SEPARATED",
            forward_proved=False,
            backward_proved=False,
            separated_proved=True,
            sa_pass=False,
            sa_pass_soft=0.0,
            shadow_results=[False],
            elapsed_ms=elapsed_ms,
            note=(
                "PR replaced a provable theorem with a structurally unrelated provable statement "
                "(`True ↔ True` collapse blocked: neither direction could be derived from the other "
                "without ignoring the hypothesis)."
            ),
        )

    if cand_triv and not ref_triv and not fwd:
        return EquivalenceResult(
            relation="WEAKER",
            forward_proved=False,
            backward_proved=True,
            separated_proved=False,
            sa_pass=False,
            sa_pass_soft=0.5,
            shadow_results=[False],
            elapsed_ms=elapsed_ms,
            note="PR replaced an unproved/stronger theorem with an unrelated trivially provable statement.",
        )

    effective_fwd = fwd_rel if ref_triv else fwd
    effective_bwd = bwd_rel if cand_triv else bwd

    if effective_bwd and not effective_fwd:
        return EquivalenceResult(
            relation="WEAKER",
            forward_proved=False,
            backward_proved=True,
            separated_proved=False,
            sa_pass=False,
            sa_pass_soft=0.5,
            shadow_results=[False],
            elapsed_ms=elapsed_ms,
            note="Kernel proved Base → Head, but NOT Head → Base (statement weakened in PR).",
        )

    if effective_fwd and effective_bwd:
        return EquivalenceResult(
            relation="EQUIVALENT",
            forward_proved=True,
            backward_proved=True,
            separated_proved=False,
            sa_pass=True,
            sa_pass_soft=1.0,
            shadow_results=[True],
            elapsed_ms=elapsed_ms,
            note="Kernel proved bidirectional equivalence (Head ↔ Base).",
        )

    if effective_fwd and not effective_bwd:
        return EquivalenceResult(
            relation="STRONGER",
            forward_proved=True,
            backward_proved=False,
            separated_proved=False,
            sa_pass=False,
            sa_pass_soft=0.5,
            shadow_results=[True],
            elapsed_ms=elapsed_ms,
            note="Kernel proved Head → Base (PR statement is at least as strong as Base).",
        )

    return EquivalenceResult(
        relation="INCOMPARABLE",
        forward_proved=False,
        backward_proved=False,
        separated_proved=False,
        sa_pass=False,
        sa_pass_soft=0.0,
        shadow_results=[False],
        elapsed_ms=elapsed_ms,
        note="Modified theorem statement is not definitionally equal to Base and equivalence could not be proved.",
    )


def check_diff_statement_preservation_batch(
    pairs: list[tuple[DeclIR, DeclIR]],
    base_source: str,
    head_source: str,
    file_path: Path,
    timeout_s: float = 20.0,
    allow_meta_exec: bool = False,
    base_file_def_names: set[str] | None = None,
    head_file_def_names: set[str] | None = None,
) -> dict[str, EquivalenceResult]:
    """Per-file batched BASE-vs-HEAD semantic preservation check.

    Elaborates `merged_imp + namespace _LFBase + namespace _LFHead` ONCE per file (instead of
    once per modified declaration), isolating each declaration in its own `_D{i}` sub-namespace
    with per-declaration line-span error isolation and Mathlib-aware timeout scaling.
    """
    if not pairs:
        return {}
    target = file_path.resolve()
    cwd = target.parent
    lake_root = find_lake_root(target)

    out: dict[str, EquivalenceResult] = {}
    env_pairs: list[tuple[DeclIR, DeclIR]] = []
    ns_pairs: list[tuple[DeclIR, DeclIR]] = []
    for base_decl, head_decl in pairs:
        if base_decl.kind == "example" or head_decl.kind == "example":
            out[head_decl.declName] = check_statement_equivalence(
                candidate_prop=head_decl.probeType or head_decl.prettyType,
                reference_prop=base_decl.probeType or base_decl.prettyType,
                context_file=target,
                timeout_s=timeout_s,
            )
            continue
        refs_infile_base = base_file_def_names is None or any(
            d.name in base_file_def_names for d in base_decl.localDefs
        )
        refs_infile_head = head_file_def_names is None or any(
            d.name in head_file_def_names for d in head_decl.localDefs
        )
        if (
            not refs_infile_base
            and not refs_infile_head
            and base_decl.probeTypeVerified
            and head_decl.probeTypeVerified
        ):
            env_pairs.append((base_decl, head_decl))
        else:
            ns_pairs.append((base_decl, head_decl))

    def _run_batch(
        batch_pairs: list[tuple[DeclIR, DeclIR]],
        header: str,
        eff_merged_imp: str,
        use_file_env: bool,
    ) -> dict[str, EquivalenceResult]:
        header_end_line = header.count("\n")
        cur_line = header_end_line + 1
        parts = [header]
        spans: dict[int, tuple[int, int]] = {}
        flags_by_idx: dict[int, dict[str, bool]] = {}
        for i, (bd, hd) in enumerate(batch_pairs):
            sub, flg = _build_diff_decl_subblock(
                idx=i,
                base_decl=bd,
                head_decl=hd,
                base_file_def_names=base_file_def_names,
                head_file_def_names=head_file_def_names,
                use_file_env=use_file_env,
            )
            n_lines = sub.count("\n")
            spans[i] = (cur_line, cur_line + max(n_lines - 1, 0))
            flags_by_idx[i] = flg
            parts.append(sub + "\n")
            cur_line += n_lines + 1
        parts.append("end _LeanFaithDiffEquiv\n")
        code = "".join(parts)

        eff_timeout = _diff_equiv_timeout(timeout_s, lake_root, eff_merged_imp, len(batch_pairs))
        res = run_lean_snippet(
            code,
            cwd=cwd,
            lake_root=lake_root,
            timeout_s=eff_timeout,
            probe_file=target if use_file_env else None,
            allow_meta_exec=allow_meta_exec,
        )
        combined = f"{res.stdout}\n{res.stderr}"
        hits = parse_print_axioms_hits(combined)
        err_lines = find_lean_error_lines(combined)
        header_errs = {ln: msg for ln, msg in err_lines.items() if ln <= header_end_line}

        if res.timed_out and len(batch_pairs) > 1:
            mid = len(batch_pairs) // 2
            left = _run_batch(batch_pairs[:mid], header, eff_merged_imp, use_file_env)
            right = _run_batch(batch_pairs[mid:], header, eff_merged_imp, use_file_env)
            return {**left, **right}

        batch_out: dict[str, EquivalenceResult] = {}
        per_decl_ms = res.elapsed_ms // max(1, len(batch_pairs))
        for i, (bd, hd) in enumerate(batch_pairs):
            s_l, e_l = spans[i]
            span_errs = [msg for ln, msg in err_lines.items() if s_l <= ln <= e_l]
            ns_prefix = f"_LeanFaithDiffEquiv._D{i}"
            required = ("_defeq", "_fwd", "_bwd", "_sep")
            missing = [
                k for k in required
                if f"{ns_prefix}.{k}" not in hits and f"_D{i}.{k}" not in hits
            ]
            if res.timed_out or header_errs or span_errs or missing:
                if res.timed_out:
                    note = f"Diff equivalence check timed out after {eff_timeout:.0f}s."
                elif span_errs:
                    note = span_errs[0]
                elif header_errs:
                    first_ln = min(header_errs)
                    note = f"BASE/HEAD context error (L{first_ln}): {header_errs[first_ln]}"
                else:
                    err_line = next((ln.strip() for ln in combined.splitlines() if "error" in ln.lower()), "")
                    note = err_line or "Diff equivalence check failed while comparing BASE vs HEAD namespaces."
                batch_out[hd.declName] = EquivalenceResult(
                    relation="ERROR",
                    elapsed_ms=per_decl_ms,
                    note=note,
                )
            else:
                batch_out[hd.declName] = _classify_diff_decl_hits(
                    idx=i,
                    base_decl=bd,
                    head_decl=hd,
                    flags=flags_by_idx[i],
                    hits=hits,
                    elapsed_ms=per_decl_ms,
                )
        return batch_out

    # Fast path: declarations referencing zero in-file definitions run directly on the worker's
    # cached in-RAM `fileEnv` (milliseconds instead of re-elaborating Mathlib files twice!).
    if env_pairs:
        env_header = (
            f"{_EQUIV_PREAMBLE}\n"
            "namespace _LeanFaithDiffEquiv\n\n"
            "private abbrev _lf_typeof.{_lf_u} {α : Sort _lf_u} (_ : α) : Sort _lf_u := α\n\n"
        )
        out.update(_run_batch(env_pairs, env_header, "", use_file_env=True))

    # Isolated namespace path: declarations referencing in-file definitions wrap BASE and HEAD
    # in separate `_LFBase`/`_LFHead` namespaces so hollowed-out local definitions are caught!
    if ns_pairs:
        imp_b, body_b = _split_imports_and_body(base_source, allow_meta_exec=allow_meta_exec)
        imp_h, body_h = _split_imports_and_body(head_source, allow_meta_exec=allow_meta_exec)
        merged_imp = _merge_imports(imp_b, imp_h)
        ns_header = (
            f"{merged_imp}"
            "namespace _LFBase\n"
            f"{body_b}\n"
            "end _LFBase\n\n"
            "namespace _LFHead\n"
            f"{body_h}\n"
            "end _LFHead\n\n"
            f"{_EQUIV_PREAMBLE}\n"
            "namespace _LeanFaithDiffEquiv\n\n"
            "private abbrev _lf_typeof.{_lf_u} {α : Sort _lf_u} (_ : α) : Sort _lf_u := α\n\n"
        )
        out.update(_run_batch(ns_pairs, ns_header, merged_imp, use_file_env=False))

    return out


def check_diff_statement_preservation(
    base_decl: DeclIR,
    head_decl: DeclIR,
    base_source: str,
    head_source: str,
    file_path: Path,
    timeout_s: float = 20.0,
    allow_meta_exec: bool = False,
    base_file_def_names: set[str] | None = None,
    head_file_def_names: set[str] | None = None,
) -> EquivalenceResult:
    """Diff-aware semantic preservation check comparing BASE vs HEAD with their OWN local definitions."""
    res_map = check_diff_statement_preservation_batch(
        pairs=[(base_decl, head_decl)],
        base_source=base_source,
        head_source=head_source,
        file_path=file_path,
        timeout_s=timeout_s,
        allow_meta_exec=allow_meta_exec,
        base_file_def_names=base_file_def_names,
        head_file_def_names=head_file_def_names,
    )
    return res_map[head_decl.declName]


def check_diff_def_preservation(
    base_defs: list[LocalDefIR],
    head_defs: list[LocalDefIR],
    base_source: str,
    head_source: str,
    file_path: Path,
    timeout_s: float = 20.0,
    allow_meta_exec: bool = False,
) -> list[tuple[str, str, str]]:
    """Detect deleted or semantically altered `def`/`abbrev`/`structure`/`inductive`/`axiom` in a PR.

    Returns a list of `(status, def_name, evidence)` where `status` is `"DELETED"` or `"ALTERED"`.
    """
    head_by_name = {d.name: d for d in head_defs}
    issues: list[tuple[str, str, str]] = []
    changed_candidates: list[tuple[LocalDefIR, LocalDefIR]] = []

    for bd in base_defs:
        hd = head_by_name.get(bd.name)
        if hd is None:
            issues.append(
                (
                    "DELETED",
                    bd.name,
                    f"Definition `{bd.name}` ({bd.kind}) existed in BASE (`{bd.prettyType}`) but was deleted in HEAD.",
                )
            )
            continue
        if bd.kind != hd.kind or bd.prettyType != hd.prettyType or bd.prettyBody != hd.prettyBody:
            if bd.kind in ("structure", "inductive", "axiom", "prop_axiom") or bd.kind != hd.kind:
                issues.append(
                    (
                        "ALTERED",
                        bd.name,
                        f"{bd.kind} `{bd.name}` changed: BASE=`{bd.prettyBody[:140]}` vs HEAD=`{hd.prettyBody[:140]}`",
                    )
                )
            else:
                changed_candidates.append((bd, hd))

    if not changed_candidates:
        return issues

    target = file_path.resolve()
    cwd = target.parent
    lake_root = find_lake_root(target)
    imp_b, body_b = _split_imports_and_body(base_source, allow_meta_exec=allow_meta_exec)
    imp_h, body_h = _split_imports_and_body(head_source, allow_meta_exec=allow_meta_exec)
    merged_imp = _merge_imports(imp_b, imp_h)

    probe_blocks: list[str] = []
    probe_names: dict[str, str] = {}
    for i, (bd, _hd) in enumerate(changed_candidates):
        pname = f"_defeq_{i}_{_sanitize_ident(bd.name)}"
        probe_names[bd.name] = pname
        probe_blocks.append(
            f"theorem {pname} : @_LFBase.{bd.name} = @_LFHead.{bd.name} := by\n"
            f"  first | rfl | (funext ..; first | rfl | omega | decide | (simp only [_LFBase.{bd.name}, _LFHead.{bd.name}]; first | rfl | propext <;> constructor <;> (intros; first | omega | decide | (simp_all; done) | grind) | omega | decide | (simp_all; done))) | sorry\n"
            f"#print axioms {pname}\n"
        )

    code = (
        f"{merged_imp}"
        "namespace _LFBase\n"
        f"{body_b}\n"
        "end _LFBase\n\n"
        "namespace _LFHead\n"
        f"{body_h}\n"
        "end _LFHead\n\n"
        f"{_EQUIV_PREAMBLE}\n"
        "namespace _LeanFaithDiffDefs\n\n"
        + "\n".join(probe_blocks)
        + "\nend _LeanFaithDiffDefs\n"
    )
    eff_def_timeout = _diff_equiv_timeout(timeout_s, lake_root, merged_imp, len(changed_candidates))
    res = run_lean_snippet(
        code,
        cwd=cwd,
        lake_root=lake_root,
        timeout_s=eff_def_timeout,
        allow_meta_exec=allow_meta_exec,
    )
    combined = f"{res.stdout}\n{res.stderr}"
    hits = parse_print_axioms_hits(combined)
    err_lines = find_lean_error_lines(combined)

    for bd, hd in changed_candidates:
        pname = probe_names[bd.name]
        proved = (
            not res.timed_out
            and not err_lines
            and hits.get(f"_LeanFaithDiffDefs.{pname}", hits.get(pname, False))
        )
        if not proved:
            issues.append(
                (
                    "ALTERED",
                    bd.name,
                    f"{bd.kind} `{bd.name}` semantics altered: BASE=`{bd.prettyBody[:140]}` vs HEAD=`{hd.prettyBody[:140]}`",
                )
            )
    return issues
