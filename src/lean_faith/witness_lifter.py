"""P1.3: Kernel-Certified Refutation Lifter (`LSG301`) & Minimal Correction L0-2 Re-Auditor (`--suggest-fix`).

1. Witness Lifting (`lift_witness_to_lean_refutation`):
   Attempts to turn an LLM or numerical counterexample witness into a standalone, sorry-free,
   axiom-pure Lean 4 refutation theorem `theorem _lean_faith_refute : ¬ (<stmt>) := by ...`,
   verified by `lean` + `#print axioms` so candidate warnings (`LSG302`) upgrade to 0-FP
   kernel-certified `LSG301` (`CRITICAL`, `machine_verified=True`).

2. Minimal Correction Re-Audit (`recheck_suggested_fix`):
   When `--suggest-fix` is active and Layer 3 outputs a repaired Lean 4 proposition, synthesizes
   a minimal unified diff AND compiles the repaired statement through Layers 0–2 (`Extract.lean`
   + static/junk rules + vacuity/falsifiability probes) to confirm the fix compiles and is clean.
"""

from __future__ import annotations

import contextlib
import difflib
import re
import tempfile
from pathlib import Path

from lean_faith.config import ProjectConfig
from lean_faith.dynamic_probes import _extract_module_open_prefix, run_dynamic_probes_batch
from lean_faith.ir import DeclIR, DivergingWitness, FixRecheckResult, Severity
from lean_faith.lean_runner import (
    extract_file_ir,
    find_lake_root,
    run_lean_snippet,
    sanitize_lean_source_for_probe,
    worker_enabled,
)
from lean_faith.static_rules import evaluate_static_rules

_FORBIDDEN_SNIPPET_RE = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|csimp)\b")
_ASSIGN_RE = re.compile(
    r"([^\W\d][\w'\u2070-\u209f\u00b2\u00b3\u00b9]*)\s*=\s*"
    r"("
    r"\[[^\]]*\]"
    r"|\(\s*-?\d+(?:/\d+)?\s*(?:,\s*-?\d+(?:/\d+)?\s*)+\)"
    r"|some\s+(?:\([^)]+\)|-?\d+(?:/\d+)?|true|false|\[\]|none)"
    r"|none"
    r"|∅"
    r'|"(?:[^"\\]|\\.)*"'
    r"|-?\d+(?:/\d+)?"
    r"|true|false"
    r")",
    re.IGNORECASE,
)
_STRICT_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def _axioms_are_pure(stdout: str, decl_name: str) -> bool:
    """Confirm `#print axioms <decl_name>` appeared AND reports zero `sorryAx`/untrusted axioms."""
    if not stdout or "sorryAx" in stdout or "Lean.ofReduceBool" in stdout or "Lean.trustCompiler" in stdout:
        return False
    for line in stdout.splitlines():
        if decl_name in line and "does not depend on any axioms" in line:
            return True
        if decl_name in line and "depends on axioms:" in line:
            m = re.search(r"\[([^\]]*)\]", line)
            if not m:
                return False
            axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
            return all(ax in _STRICT_AXIOMS for ax in axs)
    return False


def _format_witness_arg(raw_v: str) -> str:
    val = raw_v.strip()
    low = val.lower()
    if low in ("true", "false", "none"):
        return low
    if val.startswith("[") or val.startswith("(") or val.startswith('"') or val == "∅":
        return val
    if low.startswith("some "):
        inner = val[5:].strip()
        if ("-" in inner or "/" in inner) and not inner.startswith("("):
            inner = f"({inner})"
        return f"(some {inner})"
    if "-" in val or "/" in val or " " in val:
        return f"({val})"
    return val


def _extract_witness_call_args(decl: DeclIR, witness_text: str) -> list[str]:
    """Match concrete Lean values (Int/Nat/Rat/Bool/List/Option/Tuple/String/EmptySet) to explicit binders."""
    found = {m.group(1): m.group(2) for m in _ASSIGN_RE.finditer(witness_text or "")}
    if not found:
        return []
    args: list[str] = []
    matched_any_val = False
    for b in decl.binders:
        if b.binderKind in ("implicit", "strict_implicit", "inst_implicit") or b.isInstance:
            continue
        if b.isProp:
            args.append("?_")
            continue
        if b.name in found:
            args.append(_format_witness_arg(found[b.name]))
            matched_any_val = True
        else:
            return []
    return args if matched_any_val else []


def _run_checked_refutation(
    source_text: str,
    snippet: str,
    cwd: Path,
    lake_root: Path | None,
    timeout_s: float,
    refute_name: str | None = None,
    probe_file: Path | None = None,
) -> tuple[bool, str]:
    if _FORBIDDEN_SNIPPET_RE.search(snippet):
        return False, "Rejected candidate refutation containing forbidden keyword."
    check_tail = f"\n#print axioms {refute_name}\n" if refute_name else ""
    body = (
        "set_option maxHeartbeats 50000\n"
        "set_option maxRecDepth 512\n"
        f"{snippet.strip()}{check_tail}\n"
    )
    if probe_file is not None and worker_enabled():
        res = run_lean_snippet(
            body,
            cwd=cwd,
            lake_root=lake_root,
            timeout_s=timeout_s,
            probe_file=probe_file,
        )
    else:
        sanitized = sanitize_lean_source_for_probe(source_text)
        full_code = f"{sanitized.rstrip()}\n\n{body}"
        res = run_lean_snippet(full_code, cwd=cwd, lake_root=lake_root, timeout_s=timeout_s)
    if res.returncode == 0 and not res.timed_out:
        if refute_name and not _axioms_are_pure(res.stdout, refute_name):
            return False, "Refutation compiled but depended on sorryAx or untrusted axioms."
        return True, f"Kernel-certified refutation verified in {res.elapsed_ms} ms (0 sorry, pure axioms)."
    err_excerpt = (res.stderr or res.stdout).strip().splitlines()[:2]
    return False, f"Kernel check did not pass: {' | '.join(err_excerpt)}"


def lift_witness_to_lean_refutation(
    decl: DeclIR,
    file_path: Path,
    witness: DivergingWitness,
    timeout_s: float = 15.0,
) -> tuple[bool, str, str | None]:
    """Attempt to lift a witness into a kernel-verified, sorry-free Lean 4 refutation term.

    Returns `(verified, note, certified_lean_snippet)`.
    """
    if not file_path.is_file() or file_path.suffix != ".lean":
        return False, "Witness lifting requires a local `.lean` source file.", None

    target = file_path.resolve()
    lake_root = find_lake_root(target)
    source_text = target.read_text(encoding="utf-8", errors="replace")
    uses_mathlib = "import Mathlib" in source_text

    open_prefix = _extract_module_open_prefix(decl.declName)

    # 1. Try LLM-supplied optional Lean example directly first (upgrading `example` to a named theorem for axiom purity check)
    if witness.optional_lean_example:
        raw_ex = witness.optional_lean_example.strip()
        ex_name: str | None = None
        if re.match(r"^example\b", raw_ex):
            ex_name = "_lean_faith_llm_ex"
            checked_ex = re.sub(r"^example\b", f"theorem {ex_name}", raw_ex, count=1)
        else:
            m_thm = re.match(r"^(?:private\s+)?(?:theorem|lemma)\s+([^\s:(\[{]+)", raw_ex)
            ex_name = m_thm.group(1) if m_thm else None
            checked_ex = raw_ex
        ok, note = _run_checked_refutation(
            source_text,
            f"{open_prefix}{checked_ex}",
            target.parent,
            lake_root,
            timeout_s,
            refute_name=ex_name,
            probe_file=target,
        )
        if ok:
            return True, note, raw_ex

    # 2. Lift concrete assignments (Nat/Int/Rat/Bool/List/Option/Tuple/String/∅) into a formal `¬ stmt` theorem
    prop_expr = (decl.probeType or decl.prettyType).strip()
    if not prop_expr or len(prop_expr) > 2000:
        return False, "Statement unavailable or too large for automatic refutation lifting.", None

    refute_name = "_lean_faith_lifted_refute"
    call_args = _extract_witness_call_args(decl, witness.object_description)
    candidates: list[str] = []
    if call_args:
        app_args = " ".join(call_args)
        candidates.append(
            f"{open_prefix}"
            f"theorem {refute_name} : ¬ ({prop_expr}) := by\n"
            f"  intro _lf_h\n"
            f"  refine absurd (_lf_h {app_args}) ?_ <;> first | decide | omega | (simp_all; done) | grind"
        )
        if uses_mathlib:
            candidates.append(
                f"{open_prefix}"
                f"theorem {refute_name} : ¬ ({prop_expr}) := by\n"
                f"  intro _lf_h\n"
                f"  refine absurd (_lf_h {app_args}) ?_ <;> first | norm_num | linarith | decide | omega | (simp_all; done)"
            )
    # 3. Direct tactic refutation fallback (catches counterexamples without explicit assignment syntax)
    candidates.append(
        f"{open_prefix}"
        f"theorem {refute_name} : ¬ ({prop_expr}) := by\n"
        f"  intro _lf_h\n"
        f"  first | (omega) | (decide) | (simp_all; done) | (grind)"
    )

    last_note = "Could not lift witness to a Lean 4 kernel refutation."
    for cand in candidates:
        ok, note = _run_checked_refutation(
            source_text,
            cand,
            target.parent,
            lake_root,
            timeout_s,
            refute_name=refute_name,
            probe_file=target,
        )
        if ok:
            return True, note, cand
        last_note = note
    return False, last_note, None


def compute_signature_diff(original_sig: str, suggested_sig: str, decl_name: str) -> str:
    """Render a compact unified diff between original and suggested Lean 4 signatures."""
    orig_lines = [ln + "\n" for ln in original_sig.strip().splitlines()]
    sugg_lines = [ln + "\n" for ln in suggested_sig.strip().splitlines()]
    diff = difflib.unified_diff(
        orig_lines,
        sugg_lines,
        fromfile=f"{decl_name} (original)",
        tofile=f"{decl_name} (suggested)",
        n=2,
    )
    return "".join(diff).strip()


def recheck_suggested_fix(
    decl: DeclIR,
    file_path: Path,
    suggested_signature: str,
    project_cfg: ProjectConfig | None = None,
    timeout_s: float = 25.0,
) -> FixRecheckResult:
    """Re-audit a Layer 3 minimal suggested Lean signature through Layers 0–2."""
    cfg = project_cfg or ProjectConfig()
    clean_sugg = suggested_signature.strip()
    diff_text = compute_signature_diff(decl.prettyType, clean_sugg, decl.declName)

    if not clean_sugg or _FORBIDDEN_SNIPPET_RE.search(clean_sugg):
        return FixRecheckResult(
            ran=True,
            compiles=False,
            l0_2_clean=False,
            remaining_findings=["Suggested signature is empty or contains forbidden tokens."],
            unified_diff=diff_text,
            note="Skipped L0-2 recheck: invalid suggested signature.",
        )

    if not file_path.is_file() or file_path.suffix != ".lean":
        return FixRecheckResult(
            ran=False,
            compiles=False,
            l0_2_clean=False,
            unified_diff=diff_text,
            note="Diff computed; skipped Lean compilation recheck (no local .lean file).",
        )

    target = file_path.resolve()
    source_text = target.read_text(encoding="utf-8", errors="replace")
    # Avoid leading `_` so Lean's `Name.isInternal` does not filter out the declaration
    fix_decl_name = "leanFaithSuggestedFix"
    # Accept either a bare Prop (`∀ n, ...`) or a full `theorem foo ... : ...` header
    if re.match(r"^(?:theorem|lemma)\s+", clean_sugg):
        sugg_decl_line = re.sub(r"^(?:theorem|lemma)\s+\S+", f"theorem {fix_decl_name}", clean_sugg, count=1)
        if ":=" not in sugg_decl_line:
            sugg_decl_line = f"{sugg_decl_line} := sorry"
    else:
        sugg_decl_line = f"theorem {fix_decl_name} : {clean_sugg} := sorry"

    tmp_path: Path | None = None
    try:
        sanitized_src = sanitize_lean_source_for_probe(source_text, allow_meta_exec=cfg.allow_metaprogramming)
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".lean",
            prefix="_lean_faith_fix_",
            dir=str(target.parent),
            encoding="utf-8",
            delete=False,
        ) as fh:
            fh.write(f"{sanitized_src.rstrip()}\n\n{sugg_decl_line}\n")
            tmp_path = Path(fh.name)

        probe = extract_file_ir(
            tmp_path,
            decl_name=fix_decl_name,
            extra_stdlib=cfg.extra_stdlib_prefixes or None,
            timeout_s=timeout_s,
        )
        if not probe.ok or not probe.declarations:
            return FixRecheckResult(
                ran=True,
                compiles=False,
                l0_2_clean=False,
                remaining_findings=[probe.error or "Suggested signature failed to elaborate in Lean 4."],
                unified_diff=diff_text,
                note="Suggested fix did not compile cleanly under Lean 4.",
            )

        fixed_decl = probe.declarations[0]
        l1 = evaluate_static_rules(
            fixed_decl,
            custom_junk_rules=cfg.custom_junk_rules,
            defer_nat_sub_to_probes=True,
        )
        batch_probes = run_dynamic_probes_batch(
            file_path=tmp_path,
            decls=[fixed_decl],
            timeout_s=min(timeout_s, cfg.probe_timeout_s),
            enable_plausible=False,
        )
        ps, l2 = batch_probes.get(fixed_decl.declName, (None, []))
        all_f = [*l1, *l2]
        severe = [
            f"[{f.rule_id}/{f.severity.value}] {f.title}"
            for f in all_f
            if f.severity.rank() >= Severity.WARN.rank()
        ]
        incomplete = ps is not None and ps.probe_status == "incomplete"
        if incomplete:
            severe.append(
                f"[INCOMPLETE] Layer 2 probes did not complete: {', '.join(ps.incomplete_probes)}"
            )

        # Kernel definitional-equality check (`rfl`): reject cosmetic no-op fixes (e.g. alpha-renaming
        # `n -> m` or formatting-only edits) without falsely rejecting genuine fixes between two true Props.
        orig_prop = (decl.probeType or decl.prettyType).strip()
        fixed_prop = (fixed_decl.probeType or fixed_decl.prettyType).strip()
        is_noop = False
        if orig_prop and fixed_prop:
            open_prefix = _extract_module_open_prefix(decl.declName)
            noop_name = "_lean_faith_noop_defeq"
            noop_snip = (
                f"{open_prefix}"
                f"theorem {noop_name} : ({orig_prop}) = ({fixed_prop}) := rfl"
            )
            lake_root = find_lake_root(target)
            is_noop, _ = _run_checked_refutation(
                source_text,
                noop_snip,
                target.parent,
                lake_root,
                min(10.0, timeout_s),
                refute_name=noop_name,
                probe_file=target,
            )
            if is_noop:
                severe.append(
                    "[NO-OP] Suggested fix is definitionally identical (`rfl`) to the original defective statement."
                )

        clean = len(severe) == 0 and not incomplete
        return FixRecheckResult(
            ran=True,
            compiles=True,
            l0_2_clean=clean,
            remaining_findings=severe,
            unified_diff=diff_text,
            note=(
                "Suggested fix compiled and passed Layers 0-2 with 0 warnings/errors."
                if clean
                else (
                    "Suggested fix compiled but Layer 2 probes were INCOMPLETE."
                    if incomplete
                    else (
                        "Suggested fix compiled but is definitionally identical (`rfl`) to the original statement."
                        if is_noop
                        else f"Suggested fix compiled but triggered {len(severe)} Layer 1-2 finding(s)."
                    )
                )
            ),
        )
    finally:
        if tmp_path is not None and tmp_path.exists():
            with contextlib.suppress(OSError):
                tmp_path.unlink()
