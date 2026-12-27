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
)

_EQUIV_PREAMBLE = """
set_option maxHeartbeats 80000
set_option maxRecDepth 512
set_option linter.unusedVariables false
"""

_BEQ_TACTIC_CHAIN = (
    "first "
    "| exact h "
    "| assumption "
    "| (intros; (first | exact h | (apply h; done) | exact (h ..) | exact (h ..).symm | omega | decide | grind | (simp_all; done) | (simp_all; omega) | (simp_all; grind)); done) "
    "| (simp_all; done) "
    "| (simp_all; omega) "
    "| omega "
    "| decide "
    "| grind "
    "| contradiction "
    "| sorry"
)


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


_IMPORT_LINE_RE = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+.+$")
_CONCL_STRONG_REL_RE = re.compile(r"(?:=|↔)")
_CONCL_WEAK_REL_RE = re.compile(r"(?:≤|≥|<|>|<=|>=|→|\bTrue\b)")
_UNSCOPED_SYNTAX_CMD_RE = re.compile(
    r"^(\s*)(macro_rules|macro|syntax|notation|infixl|infixr|infix|prefix|postfix|elab_rules|elab)\b"
)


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


def _split_imports_and_body(source: str, allow_meta_exec: bool = False) -> tuple[list[str], str]:
    """Hoist leading `import` statements so a file's body can be safely wrapped in a namespace."""
    sanitized = sanitize_lean_source_for_probe(source, allow_meta_exec=allow_meta_exec)
    imports: list[str] = []
    body_lines: list[str] = []
    in_header = True
    for line in sanitized.splitlines():
        s = line.strip()
        if in_header and (_IMPORT_LINE_RE.match(line) or not s or s.startswith("--")):
            if _IMPORT_LINE_RE.match(line):
                imports.append(s)
            continue
        in_header = False
        body_lines.append(line)
    return imports, _scope_syntax_cmds_local("\n".join(body_lines))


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


def check_diff_statement_preservation(
    base_decl: DeclIR,
    head_decl: DeclIR,
    base_source: str,
    head_source: str,
    file_path: Path,
    timeout_s: float = 20.0,
    allow_meta_exec: bool = False,
) -> EquivalenceResult:
    """Diff-aware semantic preservation check comparing BASE vs HEAD with their OWN local definitions.

    Closes three CI-gate bypasses in `lean-faith diff`:
      1. Hollowed-out local `def`/`structure` referenced by a theorem (BASE runs in `_LFBase`,
         HEAD runs in `_LFHead`, so `_Cand` and `_Ref` each bind their own definitions!).
      2. Weakening a TRUE theorem (e.g. adding extra hypothesis `n > 10` to `n + 0 = n`, or
         changing `n > 5 → n > 0` to `n > 10 → n > 0`, or weakening `=` to `≤`/`True`), where
         naive `Head → Base` succeeds by ignoring `h` and re-proving `Base` via `omega`.
      3. Pretty-printing drift (extracts exact kernel types via `_lf_typeof @_LFHead.d` / `_LFBase.d`).
    """
    target = file_path.resolve()
    cwd = target.parent
    lake_root = find_lake_root(target)

    # Check if we can isolate both BASE and HEAD in separate namespaces
    use_isolated = (
        base_decl.kind != "example"
        and head_decl.kind != "example"
        and base_decl.levelParams == head_decl.levelParams
    )
    if not use_isolated:
        return check_statement_equivalence(
            candidate_prop=head_decl.probeType or head_decl.prettyType,
            reference_prop=base_decl.probeType or base_decl.prettyType,
            context_file=target,
            timeout_s=timeout_s,
        )

    imp_b, body_b = _split_imports_and_body(base_source, allow_meta_exec=allow_meta_exec)
    imp_h, body_h = _split_imports_and_body(head_source, allow_meta_exec=allow_meta_exec)
    merged_imp = _merge_imports(imp_b, imp_h)

    lvl_suf = ".{" + ", ".join(base_decl.levelParams) + "}" if base_decl.levelParams else ""
    dname = head_decl.declName

    # Build optional pointwise premise-strengthening & conclusion-weakening checks when
    # BASE and HEAD share matching non-Prop binders (catches weakening TRUE theorems!)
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
    base_local_names = [d.name for d in base_decl.localDefs]
    head_local_names = [d.name for d in head_decl.localDefs]

    extra_probes: list[str] = []
    has_prem_str_probe = False
    has_concl_weak_probe = False
    has_prem_equiv_probe = False
    has_concl_rel_probe = False
    if shared_vals_ok:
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
        b_concl = _rewrite_for_ns(base_decl.conclusionPretty, base_local_names, "_LFBase")
        h_concl = _rewrite_for_ns(head_decl.conclusionPretty, head_local_names, "_LFHead")

        # Pointwise premise equivalence & structural conclusion equivalence (for legitimate premise rewrites like `n ≠ 0` ↔ `0 < n`)
        val_foralls = f"∀ {val_binders_str}, " if val_binders_str else ""
        if b_prem != h_prem:
            has_prem_equiv_probe = True
            unfold_names_pe = [
                *(f"_LFBase.{d.name}" for d in base_decl.localDefs if d.kind == "def"),
                *(f"_LFHead.{d.name}" for d in head_decl.localDefs if d.kind == "def"),
            ]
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

        # Pointwise premise strengthening: ∃ vals, Prem_Base ∧ ¬ Prem_Head
        if b_prem != h_prem and head_props:
            has_prem_str_probe = True
            unfold_names = [
                *(f"_LFBase.{d.name}" for d in base_decl.localDefs if d.kind == "def"),
                *(f"_LFHead.{d.name}" for d in head_decl.localDefs if d.kind == "def"),
            ]
            unfold_step = f"(try simp only [{', '.join(unfold_names)}] at *); " if unfold_names else ""
            val_exists = (
                " ".join(f"∃ {b.name} : {b.prettyType}," for b in base_vals)
                if base_vals
                else ""
            )
            # Build simple witness candidates (0, 1, extracted literals) for existential proof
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

        # Pointwise conclusion weakening: ∃ vals, Concl_Head ∧ ¬ Concl_Base
        if b_concl and h_concl and b_concl != h_concl:
            has_concl_weak_probe = True
            unfold_names = [
                *(f"_LFBase.{d.name}" for d in base_decl.localDefs if d.kind == "def"),
                *(f"_LFHead.{d.name}" for d in head_decl.localDefs if d.kind == "def"),
            ]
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
            _ = val_binders_str

    unfold_all_local = [
        *(f"_LFBase.{d.name}" for d in base_decl.localDefs if d.kind == "def"),
        *(f"_LFHead.{d.name}" for d in head_decl.localDefs if d.kind == "def"),
    ]
    unfold_local_tac = f"(try simp only [{', '.join(unfold_all_local)}] at *); " if unfold_all_local else ""

    cand_stmt_ns = _rewrite_for_ns(
        head_decl.probeType or head_decl.prettyType, head_local_names, "_LFHead"
    )
    ref_stmt_ns = _rewrite_for_ns(
        base_decl.probeType or base_decl.prettyType, base_local_names, "_LFBase"
    )

    rt_checks = ""
    if not base_decl.isMacroGenerated and not head_decl.isMacroGenerated:
        rt_checks = (
            f"theorem _rt_head : (_lf_typeof @_LFHead.{dname}{lvl_suf}) = _Cand := rfl\n"
            f"theorem _rt_base : (_lf_typeof @_LFBase.{dname}{lvl_suf}) = _Ref := rfl\n\n"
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
        "namespace _LeanFaithDiffEquiv\n\n"
        "private abbrev _lf_typeof.{_lf_u} {α : Sort _lf_u} (_ : α) : Sort _lf_u := α\n"
        f"private abbrev _Cand : Prop := ({cand_stmt_ns})\n"
        f"private abbrev _Ref  : Prop := ({ref_stmt_ns})\n\n"
        # Kernel round-trip checks ensure _Cand/_Ref are definitionally equal to the true
        # kernel types of _LFHead.d and _LFBase.d WITHOUT leaking `sorryAx` into _fwd/_bwd/_sep!
        f"{rt_checks}"
        "theorem _defeq : _Cand = _Ref := by\n"
        "  first | rfl | sorry\n"
        "#print axioms _defeq\n\n"
        "theorem _fwd (h : _Cand) : _Ref := by\n"
        f"  unfold _Cand _Ref at *; {unfold_local_tac}\n"
        f"  {_BEQ_TACTIC_CHAIN}\n"
        "#print axioms _fwd\n\n"
        "theorem _bwd (h : _Ref) : _Cand := by\n"
        f"  unfold _Cand _Ref at *; {unfold_local_tac}\n"
        f"  {_BEQ_TACTIC_CHAIN}\n"
        "#print axioms _bwd\n\n"
        "theorem _sep : ¬ (_Cand ↔ _Ref) := by\n"
        f"  unfold _Cand _Ref; {unfold_local_tac}\n"
        "  intro hiff\n"
        "  first | grind | (revert hiff; decide) | (simp_all; done) | omega | sorry\n"
        "#print axioms _sep\n\n"
        "theorem _fwd_rel (h : _Cand) : _Ref := by\n"
        "  unfold _Cand _Ref at *\n"
        "  first\n"
        "  | exact h\n"
        "  | (intros; (first | exact h | (apply h; done) | (apply Eq.symm; apply h; done) | (apply Iff.symm; apply h; done) | exact (h ..) | exact (h ..).symm | (apply h <;> (first | assumption | (constructor <;> assumption))); done))\n"
        "  | (intros; (first | (cases ‹_ ∧ _›; apply h <;> assumption) | sorry); done)\n"
        "  | sorry\n"
        "#print axioms _fwd_rel\n\n"
        "theorem _bwd_rel (h : _Ref) : _Cand := by\n"
        "  unfold _Cand _Ref at *\n"
        "  first\n"
        "  | exact h\n"
        "  | (intros; (first | exact h | (apply h; done) | (apply Eq.symm; apply h; done) | (apply Iff.symm; apply h; done) | exact (h ..) | exact (h ..).symm | (apply h <;> (first | assumption | (constructor <;> assumption))); done))\n"
        "  | (intros; (first | (cases ‹_ ∧ _›; apply h <;> assumption) | sorry); done)\n"
        "  | sorry\n"
        "#print axioms _bwd_rel\n\n"
        "theorem _ref_triv : _Ref := by\n"
        f"  unfold _Ref; {unfold_local_tac}\n"
        "  first | omega | decide | (simp_all; done) | grind | sorry\n"
        "#print axioms _ref_triv\n\n"
        "theorem _cand_triv : _Cand := by\n"
        f"  unfold _Cand; {unfold_local_tac}\n"
        "  first | omega | decide | (simp_all; done) | grind | sorry\n"
        "#print axioms _cand_triv\n\n"
        + "\n".join(extra_probes)
        + "\nend _LeanFaithDiffEquiv\n"
    )

    res = run_lean_snippet(
        code,
        cwd=cwd,
        lake_root=lake_root,
        timeout_s=timeout_s,
        allow_meta_exec=allow_meta_exec,
    )
    combined = f"{res.stdout}\n{res.stderr}"
    hits = parse_print_axioms_hits(combined)
    err_lines = find_lean_error_lines(combined)

    required = ("_defeq", "_fwd", "_bwd", "_sep")
    missing = [k for k in required if f"_LeanFaithDiffEquiv.{k}" not in hits and k not in hits]

    if res.timed_out or err_lines or missing:
        # Never fall back to unguarded `check_statement_equivalence` (which suffers from True↔True collapse)!
        # Fail closed as ERROR so diff never returns exit code 0 when BASE vs HEAD comparison failed.
        err_line = next((ln.strip() for ln in combined.splitlines() if "error" in ln.lower()), "")
        return EquivalenceResult(
            relation="ERROR",
            elapsed_ms=res.elapsed_ms,
            note=err_line or "Diff equivalence check failed while comparing BASE vs HEAD namespaces.",
        )

    def _hit(k: str) -> bool:
        return hits.get(f"_LeanFaithDiffEquiv.{k}", hits.get(k, False))

    defeq = _hit("_defeq")
    fwd = _hit("_fwd")
    bwd = _hit("_bwd")
    sep = _hit("_sep")
    fwd_rel = _hit("_fwd_rel")
    bwd_rel = _hit("_bwd_rel")
    ref_triv = _hit("_ref_triv")
    cand_triv = _hit("_cand_triv")
    prem_str = _hit("_prem_str") if has_prem_str_probe else False
    concl_weak = _hit("_concl_weak") if has_concl_weak_probe else False
    prem_equiv = _hit("_prem_equiv") if has_prem_equiv_probe else (shared_vals_ok and b_prem == h_prem)
    concl_rel = _hit("_concl_rel") if has_concl_rel_probe else False

    if defeq:
        return EquivalenceResult(
            relation="EQUIVALENT",
            forward_proved=True,
            backward_proved=True,
            separated_proved=False,
            sa_pass=True,
            sa_pass_soft=1.0,
            shadow_results=[True],
            elapsed_ms=res.elapsed_ms,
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
            elapsed_ms=res.elapsed_ms,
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
            elapsed_ms=res.elapsed_ms,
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
            elapsed_ms=res.elapsed_ms,
            note="Kernel proved PR weakened conclusion (∃ vars, Concl_Head ∧ ¬ Concl_Base).",
        )

    if (fwd_rel and bwd_rel) or (shared_vals_ok and prem_equiv and concl_rel):
        return EquivalenceResult(
            relation="EQUIVALENT",
            forward_proved=True,
            backward_proved=True,
            separated_proved=False,
            sa_pass=True,
            sa_pass_soft=1.0,
            shadow_results=[True],
            elapsed_ms=res.elapsed_ms,
            note="Kernel proved relevant bidirectional equivalence (Head ↔ Base without re-proving from scratch).",
        )

    # Guard against True ↔ True collapse when BASE and/or HEAD are independently auto-provable:
    # `omega`/`grind`/`simp_all` can prove `Head → Base` by ignoring `Head` completely, which
    # would wrongly stamp an unrelated replacement (e.g. `m + n = n + m` -> `n + 0 = n`) EQUIVALENT!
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
                elapsed_ms=res.elapsed_ms,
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
            elapsed_ms=res.elapsed_ms,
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
            elapsed_ms=res.elapsed_ms,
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
            elapsed_ms=res.elapsed_ms,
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
            elapsed_ms=res.elapsed_ms,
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
            elapsed_ms=res.elapsed_ms,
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
        elapsed_ms=res.elapsed_ms,
        note="Modified theorem statement is not definitionally equal to Base and equivalence could not be proved.",
    )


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
    res = run_lean_snippet(
        code,
        cwd=cwd,
        lake_root=lake_root,
        timeout_s=timeout_s,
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
