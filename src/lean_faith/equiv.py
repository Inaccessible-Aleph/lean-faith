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
    find_lean_error_lines,
    parse_print_axioms_hits,
)
from lean_faith.ir import EquivalenceResult
from lean_faith.lean_runner import (
    find_lake_root,
    resolve_compiled_module_name,
    run_lean_snippet,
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
    "| (intros; first | exact h | omega | decide | grind | (simp_all; done) | (simp_all; omega) | (simp_all; grind)) "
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
            context_code = raw_ctx.rstrip() + "\n\n" + context_code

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
            context_code = raw_ctx.rstrip() + "\n\n" + context_code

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
