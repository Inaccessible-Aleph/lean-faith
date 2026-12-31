"""Layer 2: Batched kernel dynamic probes + `.olean` import reuse + `Plausible` counterexamples.

Probes merged into ONE single Lean 4 invocation via `first | <tactics> | sorry` + `#print axioms`:
  - `LSG201`: Not-safe Vacuity Probe (`Premises -> False`)
  - `LSG202`: Pre-Proof Falsifiability Probe (`¬ Statement` on `sorry` stubs)
  - `LSG203`: No-Hypothesis Triviality Probe (conclusion holds with ALL `Prop` hyps stripped)
  - `LSG204`: `leanprover-community/plausible` shrunk QuickCheck counterexamples (auto-detected)
  - `LSG205`: Leave-One-Out Premise Ablation Probe (machine-proves individual hypothesis redundancy)
  - `LSG206`: Trap Reachability Probe (machine-proves `Nat.sub` truncation `a < b` or `Div` `b = 0`
              is actually reachable under the theorem's hypotheses — 0% false positives!)
"""

from __future__ import annotations

import re
import shutil
import time
from pathlib import Path
from typing import TYPE_CHECKING

from lean_faith.ir import DeclIR, DynamicProbeSummary, Finding, SCIDimension, Severity

if TYPE_CHECKING:
    from lean_faith.audit_result import CheckBatch
from lean_faith.lean_runner import (
    compile_temp_olean,
    find_lake_root,
    is_plausible_available,
    resolve_compiled_module_name,
    run_lean_snippet,
    sanitize_lean_source_for_probe,
    worker_enabled,
)
from lean_faith.probe_builders import (  # noqa: F401
    _PRIVATE_DECL_RE,
    _boundary_values_for_type,
    _extract_module_open_prefix,
    _extract_numeric_literals,
    _format_binder,
    _is_valid_lean_ident,
    _make_ablation_auto_gate,
    _make_ablation_probes,
    _make_div_guard_probes,
    _make_falsifiability_probe,
    _make_nat_sub_guard_probes,
    _make_reachability_probes,
    _make_roundtrip_probes,
    _make_triviality_probe,
    _make_vacuity_probe,
    _ProbeSpec,
    _sanitize_ident,
    _select_boundary_combos,
    _synthesize_bound_witnesses,
    find_lean_error_lines,
)

_PROBE_PREAMBLE = """
set_option maxHeartbeats 50000
set_option maxRecDepth 512
set_option linter.unusedVariables false
set_option autoImplicit true
"""

_AXIOM_NONE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")
_AXIOM_LIST_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")


_PRIVATE_AXIOM_PREFIX_RE = re.compile(r"^_private\.(?:[^.]+\.)*\d+\.")


def parse_print_axioms_hits(output: str) -> dict[str, bool]:
    """Parse `#print axioms` output into `{probe_name: proved_without_sorry}`.

    Also records normalized names with Lean 4's `_private.<Module>.<idx>.` prefix stripped so
    probes elaborated inside Lean 4 `module` files (where declarations outside `public section`
    become automatically private) match cleanly.
    """
    results: dict[str, bool] = {}

    def _record(raw_name: str, proved: bool) -> None:
        results[raw_name] = proved
        stripped = _PRIVATE_AXIOM_PREFIX_RE.sub("", raw_name)
        if stripped and stripped != raw_name:
            results[stripped] = proved

    for m in _AXIOM_NONE_RE.finditer(output):
        _record(m.group(1), True)
    for m in _AXIOM_LIST_RE.finditer(output):
        name = m.group(1)
        axioms = [tok.strip() for tok in m.group(2).split(",") if tok.strip()]
        _record(name, "sorryAx" not in axioms)
    return results


def parse_plausible_counterexample(output: str) -> str | None:
    """Extract a shrunk counterexample from `plausible` tactic output, if present."""
    marker = "Found a counter-example!"
    idx = output.find(marker)
    if idx == -1:
        return None
    tail = output[idx:].splitlines()
    captured = [tail[0].strip()]
    for line in tail[1:12]:
        s = line.strip()
        if not s:
            if len(captured) > 1:
                break
            continue
        if ":=" in s or s.startswith("issue:") or s.startswith("guard:"):
            captured.append(s)
        elif s.startswith("error:") or s.startswith("warning:") or len(captured) > 1:
            break
    return " | ".join(captured)


def _prepend_import(header_code: str, import_line: str) -> str:
    if import_line in header_code:
        return header_code
    return f"{import_line}\n{header_code}"


def _parse_plausible_batch_output(
    combined: str,
    line_spans: dict[str, tuple[int, int]],
) -> dict[str, str]:
    """Map `Found a counter-example!` diagnostics back to their owning declaration via line spans."""
    results: dict[str, str] = {}
    if "Found a counter-example!" not in combined:
        return results

    diag_re = re.compile(r"^.*?:(\d+):(\d+):\s*(?:error|warning|info):\s*(.*)$")
    lines = combined.splitlines()
    cur_decl: str | None = None
    i = 0
    while i < len(lines):
        m = diag_re.match(lines[i])
        if m:
            ln = int(m.group(1))
            cur_decl = None
            for dname, (s_l, e_l) in line_spans.items():
                if s_l <= ln <= e_l:
                    cur_decl = dname
                    break
        if "Found a counter-example!" in lines[i]:
            snippet = "\n".join(lines[i : i + 12])
            ce = parse_plausible_counterexample(snippet)
            if ce:
                target_decl = cur_decl
                if target_decl is None and len(line_spans) == 1:
                    target_decl = next(iter(line_spans))
                if target_decl is not None and target_decl not in results:
                    results[target_decl] = ce
        i += 1
    return results


def _run_plausible_batch(
    context_code: str,
    decls: list[DeclIR],
    cwd: Path,
    lake_root: Path | None,
    timeout_s: float,
    extra_lean_path: Path | None = None,
    allow_meta_exec: bool = False,
) -> tuple[dict[str, str], int, str | None]:
    """Run `leanprover-community/plausible` for multiple `sorry` decls in ONE batched invocation.

    Returns `(counterexamples_by_decl, elapsed_ms, note_if_not_clean)`.
    Timeouts and elaboration errors are returned as advisory notes rather than blocking INCOMPLETE.
    """
    if not decls:
        return {}, 0, None
    header = (
        f"{_prepend_import(context_code, 'import Plausible')}\n"
        f"{_PROBE_PREAMBLE}\n"
        "namespace _LeanFaithPlausibleBatch\n\n"
    )
    cur_line = header.count("\n") + 1
    parts = [header]
    line_spans: dict[str, tuple[int, int]] = {}
    for idx, decl in enumerate(decls):
        open_prefix = _extract_module_open_prefix(decl)
        probe_name = f"_lf_plausible_{idx}_{_sanitize_ident(decl.declName)}"
        block = (
            f"{open_prefix}"
            f"private theorem {probe_name} : {decl.prettyType} := by\n"
            f"  plausible\n"
        )
        n_lines = block.count("\n")
        line_spans[decl.declName] = (cur_line, cur_line + max(n_lines - 1, 0))
        parts.append(block + "\n")
        cur_line += n_lines + 1
    parts.append("end _LeanFaithPlausibleBatch\n")
    snippet = "".join(parts)

    res = run_lean_snippet(
        snippet,
        cwd=cwd,
        lake_root=lake_root,
        timeout_s=timeout_s,
        extra_lean_path=extra_lean_path,
        allow_meta_exec=allow_meta_exec,
    )
    combined = f"{res.stdout}\n{res.stderr}"
    ces = _parse_plausible_batch_output(combined, line_spans)
    note: str | None = None
    if res.timed_out:
        note = "plausible_timeout"
    elif not ces and res.returncode != 0:
        low = combined.lower()
        if "unknown identifier" in low or "unknown module" in low or "heartbeat" in low:
            note = "plausible_elaboration_or_heartbeat_error"
    return ces, res.elapsed_ms, note


def _run_plausible_probe(
    context_code: str,
    decl: DeclIR,
    cwd: Path,
    lake_root: Path | None,
    timeout_s: float,
    extra_lean_path: Path | None = None,
) -> tuple[str | None, int, str | None]:
    """Invoke `leanprover-community/plausible` on a `sorry`-stubbed declaration.

    Returns `(counterexample, elapsed_ms, incomplete_reason)`.
    """
    open_prefix = _extract_module_open_prefix(decl)
    probe_name = f"_lf_plausible_{_sanitize_ident(decl.declName)}"
    snippet = (
        f"{_prepend_import(context_code, 'import Plausible')}\n"
        f"{_PROBE_PREAMBLE}\n"
        f"{open_prefix}"
        f"private theorem {probe_name} : {decl.prettyType} := by\n"
        f"  plausible\n"
    )
    res = run_lean_snippet(
        snippet,
        cwd=cwd,
        lake_root=lake_root,
        timeout_s=timeout_s,
        extra_lean_path=extra_lean_path,
    )
    combined = f"{res.stdout}\n{res.stderr}"
    ce = parse_plausible_counterexample(combined)
    incomplete_reason: str | None = None
    if res.timed_out:
        incomplete_reason = "plausible_timeout"
    elif ce is None and res.returncode != 0:
        low = combined.lower()
        if "unknown identifier" in low or "unknown module" in low or "heartbeat" in low:
            incomplete_reason = "plausible_elaboration_or_heartbeat_error"
    return ce, res.elapsed_ms, incomplete_reason


def _probe_display_label(spec: _ProbeSpec) -> str:
    if spec.meta_label:
        return f"{spec.kind}({spec.meta_label})"
    return spec.kind


def _assemble_probe_chunk(
    context_code: str,
    chunk_specs: list[_ProbeSpec],
) -> tuple[str, int, dict[str, tuple[int, int]]]:
    """Build a Lean snippet for `chunk_specs` and return `(code, header_end_line, line_spans)`."""
    header = (
        f"{context_code}\n"
        f"{_PROBE_PREAMBLE}\n"
        "namespace _LeanFaithBatchProbes\n\n"
        "private abbrev _lf_typeof.{_lf_u} {α : Sort _lf_u} (_ : α) : Sort _lf_u := α\n\n"
    )
    header_end_line = header.count("\n")
    cur_line = header_end_line + 1
    parts = [header]
    line_spans: dict[str, tuple[int, int]] = {}
    for spec in chunk_specs:
        block = spec.code_block
        if not block.endswith("\n"):
            block += "\n"
        n_lines = block.count("\n")
        line_spans[spec.probe_name] = (cur_line, cur_line + max(n_lines - 1, 0))
        parts.append(block + "\n")
        cur_line += n_lines + 1
    parts.append("end _LeanFaithBatchProbes\n")
    return "".join(parts), header_end_line, line_spans


def run_dynamic_probes_batch(
    file_path: Path,
    decls: list[DeclIR],
    timeout_s: float = 15.0,
    enable_plausible: bool = True,
    chunk_size: int = 50,
    total_timeout_s: float = 180.0,
    allow_meta_exec: bool = False,
) -> dict[str, tuple[DynamicProbeSummary, list[Finding]]]:
    """Run all Layer 2 dynamic probes in declaration chunks with bisection on timeout.

    Core guarantee: a probe is considered COMPLETE only if Lean outputs `#print axioms`
    for it AND no `error` diagnostic (elaboration failure or `maxHeartbeats` exhaustion)
    falls within its line span. Timed-out chunks harvest partial output and bisect
    remaining probes down to singletons within `total_timeout_s`; any unfinished probe
    is marked `probe_status = "incomplete"` and NEVER silently treated as PASS.
    """
    target = file_path.resolve()
    lake_root = find_lake_root(target)
    source_text = target.read_text(encoding="utf-8", errors="replace")
    sanitized_source = sanitize_lean_source_for_probe(source_text, allow_meta_exec=allow_meta_exec)
    has_private_decls = bool(_PRIVATE_DECL_RE.search(source_text)) or any(d.isPrivate for d in decls)
    compiled_mod = None if has_private_decls else resolve_compiled_module_name(target, lake_root)
    used_olean = compiled_mod is not None
    effective_chunk_size = max(1, chunk_size)

    use_worker_env = worker_enabled()
    temp_olean_dir: Path | None = None
    if use_worker_env:
        # Persistent worker already has `target`'s elaborated `Environment` in RAM (`fileEnvCache`);
        # reuse it directly instead of spawning cold `lake env lean` processes per chunk, even
        # for compiled Lake modules (saves 2-8s of repeated Mathlib `.olean` loading per chunk).
        context_code = ""
        used_olean = False
    elif used_olean and compiled_mod is not None:
        context_code = f"import {compiled_mod}\n"
    elif not has_private_decls and len(decls) > effective_chunk_size:
        compiled = compile_temp_olean(
            target,
            lake_root=lake_root,
            timeout_s=min(60.0, max(15.0, total_timeout_s * 0.35)),
        )
        if compiled is not None:
            temp_olean_dir, temp_mod = compiled
            context_code = f"import {temp_mod}\n"
            used_olean = True
        else:
            context_code = sanitized_source.rstrip() + "\n\n"
    else:
        context_code = sanitized_source.rstrip() + "\n\n"

    try:
        summaries: dict[str, DynamicProbeSummary] = {}
        findings_map: dict[str, list[Finding]] = {}
        specs_by_decl: dict[str, list[_ProbeSpec]] = {}

        use_monotonic_ablation_gate = len(decls) > 15
        deferred_ablation_decls: list[tuple[int, DeclIR]] = []

        for idx, decl in enumerate(decls):
            s = DynamicProbeSummary(
                ran=True,
                batched=True,
                used_olean_import=used_olean,
                probe_status="complete",
            )
            if decl.conclusionIsFalse or decl.conclusionIsNot:
                s.notes.append("vacuity_skipped_negation_or_false_conclusion")
            summaries[decl.declName] = s
            findings_map[decl.declName] = []
            decl_specs: list[_ProbeSpec] = []

            # Standalone `Prop`-typed `axiom` declarations have no proof body and are already
            # flagged as CRITICAL LSG009 in Layer 1; skip theorem-signature probes cleanly.
            if decl.kind == "axiom":
                s.notes.append("axiom_decl_probes_skipped")
                specs_by_decl[decl.declName] = []
                continue

            # Native kernel MetaM vacuity verdict (handles hygienic macro-generated local defs
            # that cannot be named from external probe source strings without round-trip loss)
            if decl.nativeVacuityProved:
                s.vacuity_checked = True
                s.premises_contradictory = True
                findings_map[decl.declName].append(
                    Finding(
                        rule_id="LSG201",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.CONSTRAINT,
                        sci_category="C-VacuousPremises",
                        title="Vacuous theorem: hypotheses derive False in Lean kernel",
                        detail=(
                            "Lean 4 automatically proved `False` directly on the kernel `Expr` "
                            "(native MetaM delta-expansion + kernel `Meta.check`). Any conclusion "
                            "holds vacuously under these premises."
                        ),
                        evidence="Native kernel MetaM vacuity probe succeeded (zero string round-trip)",
                        machine_verified=True,
                    )
                )
            if decl.hasHygienicLocalDef:
                s.vacuity_checked = True
                s.notes.append("native_metam_probe_used_for_hygienic_local_def")
                specs_by_decl[decl.declName] = []
                continue

            vac = None if decl.nativeVacuityProved else _make_vacuity_probe(decl, idx)
            if vac is not None:
                s.vacuity_checked = True
                decl_specs.append(vac)

            neg = _make_falsifiability_probe(decl, idx)
            if neg is not None:
                s.falsifiability_checked = True
                decl_specs.append(neg)

            triv = _make_triviality_probe(decl, idx)
            if triv is not None:
                s.triviality_checked = True
                decl_specs.append(triv)

            if use_monotonic_ablation_gate:
                ag = _make_ablation_auto_gate(decl, idx)
                if ag is not None:
                    s.ablation_checked = True
                    decl_specs.append(ag)
                    deferred_ablation_decls.append((idx, decl))
            else:
                abls = _make_ablation_probes(decl, idx)
                if abls:
                    s.ablation_checked = True
                    decl_specs.extend(abls)

            reaches = _make_reachability_probes(decl, idx)
            if reaches:
                s.reachability_checked = True
                decl_specs.extend(reaches)

            nsub_guards = _make_nat_sub_guard_probes(decl, idx)
            if nsub_guards:
                decl_specs.extend(nsub_guards)

            div_guards = _make_div_guard_probes(decl, idx)
            if div_guards:
                decl_specs.extend(div_guards)

            # Layer B General Safety Net: prepend kernel `rfl` round-trip definitional-equality checks
            # BEFORE any whole-statement probes so type/coercion/shadowing drift is caught immediately!
            has_stmt_probes = any(
                sp.kind in ("vacuity", "falsifiability", "triviality", "ablation", "auto_gate")
                for sp in decl_specs
            )
            has_peeled_probes = any(
                sp.kind in ("vacuity", "triviality", "ablation", "auto_gate")
                for sp in decl_specs
            )
            if has_stmt_probes:
                rt_specs = _make_roundtrip_probes(decl, idx, has_peeled_probes=has_peeled_probes)
                decl_specs = [*rt_specs, *decl_specs]

            specs_by_decl[decl.declName] = decl_specs

        completed_outcomes: dict[str, bool] = {}
        completed_elapsed_ms: dict[str, int] = {}
        incomplete_probes_by_decl: dict[str, list[str]] = {d.declName: [] for d in decls}
        incomplete_reasons_by_decl: dict[str, list[str]] = {d.declName: [] for d in decls}

        def _mark_incomplete(spec: _ProbeSpec, reason: str) -> None:
            incomplete_probes_by_decl[spec.decl_name].append(_probe_display_label(spec))
            incomplete_reasons_by_decl[spec.decl_name].append(reason)

        deadline = time.monotonic() + max(1.0, total_timeout_s)
        total_exec_ms = 0

        # Group declarations into evenly balanced chunks so parallel waves finish in 1 pass
        # and 1-core CPUs don't pay redundant Lean startup overhead on tiny tail chunks.
        import math
        import os

        cpu_n = max(1, os.cpu_count() or 1)
        max_w = min(4, cpu_n)
        if len(decls) > effective_chunk_size and effective_chunk_size >= 40:
            # Keep chunks <= 85 decls so each chunk finishes well below the 65s per-chunk timeout
            # while evenly balancing across multi-core workers (1 parallel wave for 300 decls).
            num_chunks = max(max_w, math.ceil(len(decls) / 85))
            balanced_chunk_size = math.ceil(len(decls) / num_chunks)
        else:
            balanced_chunk_size = effective_chunk_size

        initial_chunks: list[list[_ProbeSpec]] = []
        for start_i in range(0, len(decls), balanced_chunk_size):
            chunk_decls = decls[start_i : start_i + balanced_chunk_size]
            chunk_specs = [sp for d in chunk_decls for sp in specs_by_decl[d.declName]]
            if chunk_specs:
                initial_chunks.append(chunk_specs)

        def _process_chunk(
            initial_specs: list[_ProbeSpec],
        ) -> tuple[
            dict[str, bool],
            dict[str, int],
            list[tuple[str, str, str]],
            set[str],
            int,
        ]:
            local_outcomes: dict[str, bool] = {}
            local_elapsed: dict[str, int] = {}
            local_inc: list[tuple[str, str, str]] = []
            local_timeout_decls: set[str] = set()
            local_ms = 0

            work_queue: list[list[_ProbeSpec]] = [initial_specs]
            while work_queue:
                batch = work_queue.pop(0)
                remaining = deadline - time.monotonic()
                if remaining <= 1.0:
                    for sp in batch:
                        local_inc.append((sp.decl_name, _probe_display_label(sp), "total_timeout_budget_exceeded"))
                    continue

                batch_code, header_end_line, line_spans = _assemble_probe_chunk(context_code, batch)
                desired_timeout = min(max(timeout_s, 10.0 + 1.5 * len(batch)), 65.0)
                run_timeout = min(remaining, desired_timeout)

                run_kwargs: dict[str, object] = {
                    "cwd": target.parent,
                    "lake_root": lake_root,
                    "timeout_s": run_timeout,
                }
                if temp_olean_dir is not None:
                    run_kwargs["extra_lean_path"] = temp_olean_dir
                elif use_worker_env:
                    run_kwargs["probe_file"] = target
                if allow_meta_exec:
                    run_kwargs["allow_meta_exec"] = True
                res = run_lean_snippet(batch_code, **run_kwargs)  # type: ignore[arg-type]
                local_ms += res.elapsed_ms

                combined = f"{res.stdout}\n{res.stderr}"
                hits = parse_print_axioms_hits(combined)
                err_lines = find_lean_error_lines(combined)
                header_errs = {ln: msg for ln, msg in err_lines.items() if ln <= header_end_line}

                if res.timed_out:
                    local_timeout_decls.update(sp.decl_name for sp in batch)

                missing: list[_ProbeSpec] = []
                for sp in batch:
                    full_name = f"_LeanFaithBatchProbes.{sp.probe_name}"
                    has_hit = (full_name in hits) or (sp.probe_name in hits)
                    s_l, e_l = line_spans[sp.probe_name]
                    span_errs = [msg for ln, msg in err_lines.items() if s_l <= ln <= e_l]

                    if span_errs:
                        err_text = " ".join(span_errs).lower()
                        if sp.kind in ("roundtrip", "roundtrip_peeled"):
                            reason = "roundtrip_type_mismatch"
                        elif "heartbeat" in err_text:
                            reason = "max_heartbeats"
                        else:
                            reason = "elaboration_error"
                        local_inc.append((sp.decl_name, _probe_display_label(sp), reason))
                    elif header_errs:
                        local_inc.append((sp.decl_name, _probe_display_label(sp), "context_elaboration_error"))
                    elif has_hit:
                        local_outcomes[sp.probe_name] = hits.get(
                            full_name, hits.get(sp.probe_name, False)
                        )
                        local_elapsed[sp.probe_name] = res.elapsed_ms
                    else:
                        missing.append(sp)

                if missing:
                    rem_after = deadline - time.monotonic()
                    if res.timed_out:
                        if len(missing) == 1:
                            local_inc.append((missing[0].decl_name, _probe_display_label(missing[0]), "timeout"))
                        elif rem_after <= 2.0:
                            for sp in missing:
                                local_inc.append(
                                    (sp.decl_name, _probe_display_label(sp), "total_timeout_budget_exceeded")
                                )
                        else:
                            mid = len(missing) // 2
                            work_queue = [missing[:mid], missing[mid:], *work_queue]
                    else:
                        if len(missing) < len(batch) and len(missing) >= 1 and rem_after > 2.0:
                            if len(missing) == 1:
                                work_queue = [missing, *work_queue]
                            else:
                                mid = len(missing) // 2
                                work_queue = [missing[:mid], missing[mid:], *work_queue]
                        else:
                            reason = "lean_error_exit" if res.returncode != 0 else "missing_axiom_output"
                            for sp in missing:
                                local_inc.append((sp.decl_name, _probe_display_label(sp), reason))

            return local_outcomes, local_elapsed, local_inc, local_timeout_decls, local_ms

        if len(initial_chunks) <= 1 or max_w <= 1:
            chunk_results = [_process_chunk(ch) for ch in initial_chunks]
        else:
            from concurrent.futures import ThreadPoolExecutor

            eff_w = min(len(initial_chunks), max_w)
            with ThreadPoolExecutor(max_workers=eff_w) as pool:
                chunk_results = list(pool.map(_process_chunk, initial_chunks))

        for loc_out, loc_el, loc_inc, loc_to, loc_ms in chunk_results:
            completed_outcomes.update(loc_out)
            completed_elapsed_ms.update(loc_el)
            total_exec_ms += loc_ms
            for d_name in loc_to:
                if "batch_probe_timeout" not in summaries[d_name].notes:
                    summaries[d_name].notes.append("batch_probe_timeout")
            for d_name, p_label, reason in loc_inc:
                incomplete_probes_by_decl[d_name].append(p_label)
                incomplete_reasons_by_decl[d_name].append(reason)

        # Pass 2 (only for large files): run leave-one-out ablation ONLY on declarations whose
        # monotonicity `auto_gate` succeeded (and neither vacuity nor triviality already fired).
        if deferred_ablation_decls:
            pass2_specs: list[_ProbeSpec] = []
            for idx, decl in deferred_ablation_decls:
                dname = decl.declName
                ag_spec = next((sp for sp in specs_by_decl[dname] if sp.kind == "auto_gate"), None)
                vac_spec = next((sp for sp in specs_by_decl[dname] if sp.kind == "vacuity"), None)
                triv_spec = next((sp for sp in specs_by_decl[dname] if sp.kind == "triviality"), None)
                if ag_spec is None or not completed_outcomes.get(ag_spec.probe_name, False):
                    continue
                if vac_spec is not None and completed_outcomes.get(vac_spec.probe_name, False):
                    continue
                if triv_spec is not None and completed_outcomes.get(triv_spec.probe_name, False):
                    continue
                abls = _make_ablation_probes(decl, idx)
                if abls:
                    specs_by_decl[dname].extend(abls)
                    pass2_specs.extend(abls)

            if pass2_specs:
                p2_chunks = [
                    pass2_specs[i : i + max(1, balanced_chunk_size * 3)]
                    for i in range(0, len(pass2_specs), max(1, balanced_chunk_size * 3))
                ]
                if len(p2_chunks) <= 1 or max_w <= 1:
                    p2_results = [_process_chunk(ch) for ch in p2_chunks]
                else:
                    from concurrent.futures import ThreadPoolExecutor

                    eff_w2 = min(len(p2_chunks), max_w)
                    with ThreadPoolExecutor(max_workers=eff_w2) as pool:
                        p2_results = list(pool.map(_process_chunk, p2_chunks))
                for loc_out, loc_el, loc_inc, loc_to, loc_ms in p2_results:
                    completed_outcomes.update(loc_out)
                    completed_elapsed_ms.update(loc_el)
                    total_exec_ms += loc_ms
                    for d_name in loc_to:
                        if "batch_probe_timeout" not in summaries[d_name].notes:
                            summaries[d_name].notes.append("batch_probe_timeout")
                    for d_name, p_label, reason in loc_inc:
                        incomplete_probes_by_decl[d_name].append(p_label)
                        incomplete_reasons_by_decl[d_name].append(reason)

        per_decl_ms = total_exec_ms // max(len(decls), 1)
        for s in summaries.values():
            s.elapsed_ms = per_decl_ms

        by_decl_simple: dict[str, dict[str, bool]] = {d.declName: {} for d in decls}
        by_decl_ablation: dict[str, list[str]] = {d.declName: [] for d in decls}
        by_decl_reach: dict[str, list[str]] = {d.declName: [] for d in decls}
        by_decl_unguarded_sub: dict[str, list[tuple[str, str]]] = {d.declName: [] for d in decls}
        by_decl_unguarded_div: dict[str, list[tuple[str, str]]] = {d.declName: [] for d in decls}

        for d in decls:
            for spec in specs_by_decl[d.declName]:
                if spec.probe_name not in completed_outcomes:
                    continue
                proved = completed_outcomes[spec.probe_name]
                if spec.kind == "ablation":
                    if proved:
                        by_decl_ablation[spec.decl_name].append(spec.meta_label)
                elif spec.kind == "reachability":
                    if proved:
                        by_decl_reach[spec.decl_name].append(spec.meta_label)
                elif spec.kind == "nat_sub_guard":
                    if not proved:
                        by_decl_unguarded_sub[spec.decl_name].append(
                            (spec.meta_label, spec.meta_extra)
                        )
                elif spec.kind == "div_guard":
                    if not proved:
                        by_decl_unguarded_div[spec.decl_name].append(
                            (spec.meta_label, spec.meta_extra)
                        )
                else:
                    by_decl_simple[spec.decl_name][spec.kind] = proved

        roundtrip_failed_decls: set[str] = {
            d.declName for d in decls if not d.probeTypeVerified and not d.hasHygienicLocalDef
        }
        for d_name, reasons in incomplete_reasons_by_decl.items():
            if "roundtrip_type_mismatch" in reasons:
                roundtrip_failed_decls.add(d_name)
        for d_name in roundtrip_failed_decls:
            if "roundtrip_type_mismatch" not in incomplete_reasons_by_decl[d_name]:
                incomplete_reasons_by_decl[d_name].append("roundtrip_type_mismatch")
            if not any("roundtrip" in p for p in incomplete_probes_by_decl[d_name]):
                incomplete_probes_by_decl[d_name].append("roundtrip")

        for decl in decls:
            dname = decl.declName
            s = summaries[dname]
            f_list = findings_map[dname]
            # Total Safety Net: if the kernel `rfl` round-trip check failed (or Extract.lean could
            # not verify round-trip `isDefEq`), NEVER emit whole-statement `[KERNEL]` findings from
            # potentially drifted re-elaborations — leave the declaration marked `INCOMPLETE`!
            outcomes = {} if dname in roundtrip_failed_decls else by_decl_simple[dname]
            decl_ablation = [] if dname in roundtrip_failed_decls else by_decl_ablation[dname]

            if outcomes.get("vacuity"):
                s.premises_contradictory = True
                f_list.append(
                    Finding(
                        rule_id="LSG201",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.CONSTRAINT,
                        sci_category="C-VacuousPremises",
                        title="Vacuous theorem: hypotheses derive False in Lean kernel",
                        detail=(
                            "Lean 4 automatically proved `False` from the theorem's hypotheses alone "
                            "(using `contradiction`/`omega`/`simp_all`/`grind`). Any conclusion holds "
                            "vacuously under these premises."
                        ),
                        evidence=f"Kernel vacuity probe succeeded in {s.elapsed_ms} ms (batched)",
                        machine_verified=True,
                    )
                )
            elif outcomes.get("falsifiability"):
                s.negation_provable = True
                f_list.append(
                    Finding(
                        rule_id="LSG202",
                        layer="L2-probe",
                        severity=Severity.CRITICAL,
                        sci_dimension=SCIDimension.SEMANTIC,
                        sci_category="S-ProvablyFalseStatement",
                        title="False statement: negation proved by Lean kernel before proof search",
                        detail=(
                            "Lean 4 proved `¬ (statement)` directly for this `sorry`-stubbed "
                            "declaration. The formalization is mathematically false (missing "
                            "hypothesis, wrong bound, or flipped quantifier)."
                        ),
                        evidence=f"Kernel negation probe succeeded in {s.elapsed_ms} ms (batched)",
                        machine_verified=True,
                    )
                )
            elif outcomes.get("triviality"):
                s.conclusion_trivial_without_hyps = True
                f_list.append(
                    Finding(
                        rule_id="LSG203",
                        layer="L2-probe",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.CONSTRAINT,
                        sci_category="C-TrivialConclusionWithoutHyps",
                        title="Conclusion holds trivially even after stripping all Prop hypotheses",
                        detail=(
                            "After removing every `Prop` hypothesis from the theorem signature, "
                            "Lean 4 proved the conclusion automatically (`rfl`/`simp`/`omega`/"
                            "`decide`). Check for totalisation degeneration or a tautological goal."
                        ),
                        evidence=f"No-hypothesis probe succeeded in {s.elapsed_ms} ms (batched)",
                        machine_verified=True,
                    )
                )
            elif decl_ablation:
                s.redundant_hypotheses = decl_ablation
                f_list.append(
                    Finding(
                        rule_id="LSG205",
                        layer="L2-probe",
                        severity=Severity.WARN,
                        sci_dimension=SCIDimension.CONSTRAINT,
                        sci_category="C-RedundantHypothesis",
                        title="Premise ablation proved one or more hypotheses are mathematically redundant",
                        detail=(
                            "Removing individual `Prop` hypothesis/hypotheses still left the "
                            "conclusion automatically provable by Lean 4. Check for decoy, overly "
                            "strong, or misstated constraints."
                        ),
                        evidence="; ".join(decl_ablation),
                        machine_verified=True,
                    )
                )

            for expr_str, guard_goal in by_decl_unguarded_sub[dname]:
                f_list.append(
                    Finding(
                        rule_id="LSG001",
                        layer="L2-probe",
                        severity=Severity.WARN,
                        sci_dimension=SCIDimension.IMPLEMENTATION,
                        sci_category="I-NatSubTruncation",
                        title=f"Nat subtraction guard not confirmed at `{expr_str}`",
                        detail=(
                            f"Could not confirm `{guard_goal}` under the local path context using "
                            "`omega`/`assumption`/`simp_all`. This indicates the guard is unconfirmed "
                            "(not necessarily that the theorem is wrong); verify whether `Nat.sub` "
                            "truncation to `0` is intended here."
                        ),
                        evidence=f"{expr_str} (unconfirmed: {guard_goal})",
                        machine_verified=False,
                    )
                )

            if by_decl_unguarded_div[dname]:
                examples = [lbl for lbl, _ in by_decl_unguarded_div[dname][:3]]
                f_list.append(
                    Finding(
                        rule_id="LSG002",
                        layer="L2-probe",
                        severity=Severity.WARN,
                        sci_dimension=SCIDimension.IMPLEMENTATION,
                        sci_category="I-TotalisedDivision",
                        title="Division without confirmed nonzero denominator guard",
                        detail=(
                            "In Lean 4, division by zero evaluates to `0` (totalisation). Could "
                            "not confirm `denom ≠ 0` under the local path context using "
                            "`omega`/`assumption`/`simp_all`; check whether the `denom = 0` "
                            "boundary silently shifts semantics."
                        ),
                        evidence="; ".join(examples),
                        machine_verified=False,
                    )
                )

            if by_decl_reach[dname] and not s.premises_contradictory:
                s.reachable_traps = by_decl_reach[dname]
                f_list.append(
                    Finding(
                        rule_id="LSG206",
                        layer="L2-probe",
                        severity=Severity.HIGH,
                        sci_dimension=SCIDimension.IMPLEMENTATION,
                        sci_category="I-ReachableTotalisationTrap",
                        title="Lean kernel proved a totalisation trap is reachable under the hypotheses",
                        detail=(
                            "Constructed a machine-checked existential witness satisfying all "
                            "theorem premises where `Nat.sub` truncates (`a < b`) or division "
                            "hits `0` (`denom = 0`)."
                        ),
                        evidence="; ".join(by_decl_reach[dname]),
                        machine_verified=True,
                    )
                )

        # Optional Plausible QuickCheck counterexample pass for unfalsified `sorry` declarations
        # Batched into a single deadline-bounded Lean call so best-effort QuickCheck never blows
        # past `total_timeout_s` or turns completed kernel probes into blocking `INCOMPLETE`.
        plausible_ok = enable_plausible and is_plausible_available(
            str(lake_root) if lake_root else None
        )
        if plausible_ok:
            eligible_plausible = [
                decl
                for decl in decls
                if decl.usesSorry
                and decl.kind != "axiom"
                and not summaries[decl.declName].premises_contradictory
                and not summaries[decl.declName].negation_provable
            ]
            if eligible_plausible:
                max_plausible_per_file = 12
                batch_decls = eligible_plausible[:max_plausible_per_file]
                for skipped_decl in eligible_plausible[max_plausible_per_file:]:
                    summaries[skipped_decl.declName].notes.append("plausible_capped")
                rem_budget = deadline - time.monotonic()
                if rem_budget <= 2.0:
                    for decl in batch_decls:
                        summaries[decl.declName].notes.append("plausible_skipped_budget")
                else:
                    plausible_timeout = min(rem_budget, max(timeout_s, 30.0))
                    plausible_ctx = (
                        f"import {compiled_mod}\n"
                        if compiled_mod is not None
                        else (sanitized_source.rstrip() + "\n\n" if use_worker_env else context_code)
                    )
                    ces, ce_ms, p_note = _run_plausible_batch(
                        context_code=plausible_ctx,
                        decls=batch_decls,
                        cwd=target.parent,
                        lake_root=lake_root,
                        timeout_s=plausible_timeout,
                        extra_lean_path=temp_olean_dir,
                        allow_meta_exec=allow_meta_exec,
                    )
                    per_decl_ms = ce_ms // max(1, len(batch_decls))
                    for decl in batch_decls:
                        s = summaries[decl.declName]
                        s.plausible_checked = True
                        s.elapsed_ms += per_decl_ms
                        ce = ces.get(decl.declName)
                        if ce:
                            s.plausible_counterexample = ce
                            findings_map[decl.declName].append(
                                Finding(
                                    rule_id="LSG204",
                                    layer="L2-probe",
                                    severity=Severity.HIGH,
                                    sci_dimension=SCIDimension.SEMANTIC,
                                    sci_category="S-PlausibleCounterexample",
                                    title="Plausible found a concrete counterexample before proof search",
                                    detail=(
                                        "The `plausible` property-testing tactic falsified this `sorry`-stubbed "
                                        "declaration and shrank a concrete counterexample."
                                    ),
                                    evidence=ce,
                                    machine_verified=False,
                                )
                            )
                        elif p_note:
                            s.notes.append(p_note)

        # Finalize probe_status & incomplete_probes for every declaration
        for decl in decls:
            dname = decl.declName
            s = summaries[dname]
            inc_p = list(dict.fromkeys(incomplete_probes_by_decl[dname]))
            inc_r = list(dict.fromkeys(incomplete_reasons_by_decl[dname]))
            s.incomplete_probes = inc_p
            s.incomplete_reasons = inc_r
            s.probe_status = "incomplete" if inc_p else "complete"

        return {d.declName: (summaries[d.declName], findings_map[d.declName]) for d in decls}
    finally:
        if temp_olean_dir is not None and temp_olean_dir.exists():
            shutil.rmtree(temp_olean_dir, ignore_errors=True)


def run_dynamic_probes(
    file_path: Path,
    decl: DeclIR,
    timeout_s: float = 15.0,
    enable_plausible: bool = True,
    chunk_size: int = 50,
    total_timeout_s: float = 180.0,
) -> tuple[DynamicProbeSummary, list[Finding]]:
    """Run Layer 2 kernel probes for a single declaration (delegates to batched engine)."""
    res = run_dynamic_probes_batch(
        file_path=file_path,
        decls=[decl],
        timeout_s=timeout_s,
        enable_plausible=enable_plausible,
        chunk_size=chunk_size,
        total_timeout_s=total_timeout_s,
    )
    return res[decl.declName]


def probe_summary_to_check_batch(
    *,
    check_id: str,
    target_id: str,
    summary: DynamicProbeSummary,
    findings: list[Finding],
    context_digest: str,
    required: bool = True,
    check_kind: str = "probe.dynamic",
    rule_version: str = "1.0",
) -> CheckBatch:
    """Adapt a :class:`DynamicProbeSummary` and its findings into a v2 :class:`CheckBatch`.

    Preserves ``summary.incomplete_reasons`` verbatim without fabricating 1-to-1 mappings to
    deduplicated ``incomplete_probes``. Does NOT synthesize ``ProofReceipt`` or ``verified``
    claims (live proof receipt issuance belongs to B1).
    """
    from lean_faith.audit_result import (
        CheckBatch,
        CheckLayer,
        CheckRun,
        CheckStatus,
        Claim,
        ClaimKind,
        Diagnostic,
        DiagnosticImpact,
        Evidence,
        EvidenceKind,
        ExecutionSource,
        FindingV2,
        NumericDetail,
        ObservationDetail,
        VerificationStatus,
        canonical_digest,
    )

    ev_list: list[Evidence] = []
    fnd_list: list[FindingV2] = []
    ev_ids: list[str] = []
    diags: list[Diagnostic] = []

    reasons: list[str] = list(summary.incomplete_reasons)
    if summary.probe_status == "skipped":
        if required:
            status = CheckStatus.INCOMPLETE
            exec_source = ExecutionSource.NONE
            attempts = 0
            reason_code: str | None = "skipped_while_required"
            reasons = reasons or ["required dynamic probe check was skipped"]
        else:
            status = CheckStatus.DISABLED
            exec_source = ExecutionSource.NONE
            attempts = 0
            reason_code = "disabled"
            reasons = reasons or ["dynamic probes disabled by config"]
    elif summary.probe_status == "incomplete":
        status = CheckStatus.INCOMPLETE
        exec_source = ExecutionSource.LIVE if summary.ran else ExecutionSource.NONE
        attempts = 1 if summary.ran else 0
        reason_code = (
            "missing_result"
            if "missing_result" in summary.incomplete_probes
            else (reasons[0] if reasons else "incomplete_probe")
        )
        if not reasons:
            detail_probes = ", ".join(summary.incomplete_probes) if summary.incomplete_probes else "unspecified"
            reasons = [f"incomplete probe(s): {detail_probes}"]
        elif summary.incomplete_probes:
            reasons = [*reasons, f"incomplete_probes: {', '.join(summary.incomplete_probes)}"]
        diags.append(
            Diagnostic(
                code="probe_incomplete",
                message="; ".join(reasons),
                impact=DiagnosticImpact.INCOMPLETE if required else DiagnosticImpact.NOTICE,
                target_id=target_id,
                check_id=check_id,
            )
        )
    else:
        status = CheckStatus.COMPLETED
        exec_source = ExecutionSource.LIVE if summary.ran else ExecutionSource.NONE
        attempts = 1 if summary.ran else 0
        reason_code = None

    for idx, f in enumerate(findings):
        rid = f.rule_id.upper()
        eid = f"ev_{check_id}_{idx}"
        fid = f"fnd_{check_id}_{idx}"
        stmt = (f.evidence or f.title).strip() or f.rule_id
        input_digest = canonical_digest(
            {"rule_id": rid, "target_id": target_id, "evidence": f.evidence or "", "title": f.title},
            namespace="probe_finding",
        )
        if rid == "LSG204":
            ev_kind = EvidenceKind.NUMERIC
            claim_kind = ClaimKind.NUMERIC_CANDIDATE
            verif = VerificationStatus.UNVERIFIED
            detail = NumericDetail(
                input_digest=input_digest,
                environment_digest=context_digest,
                parameters={"tool": "plausible"},
                precision_bits=64,
            )
        else:
            ev_kind = EvidenceKind.OBSERVATION
            claim_kind = ClaimKind.RISK
            verif = VerificationStatus.UNVERIFIED
            detail = ObservationDetail(
                predicate=rid,
                version=rule_version,
                location=None,
                input_digest=input_digest,
            )
        ev_list.append(
            Evidence(
                id=eid,
                check_id=check_id,
                target_ids=[target_id],
                kind=ev_kind,
                claim=Claim(
                    kind=claim_kind,
                    statement=stmt,
                    subject_ids=[target_id],
                ),
                context_digest=context_digest,
                verification=verif,
                detail=detail,
            )
        )
        ev_ids.append(eid)
        fnd_list.append(
            FindingV2(
                finding_id=fid,
                check_id=check_id,
                target_ids=[target_id],
                rule_id=f.rule_id,
                sci_dimension=f.sci_dimension,
                sci_category=f.sci_category,
                layer=CheckLayer.L2_PROBE,
                claim_kind=claim_kind,
                evidence_ids=[eid],
                severity=f.severity,
                title=f.title,
                detail=f.detail + (f" [evidence: {f.evidence}]" if f.evidence else ""),
                location=None,
            )
        )

    check = CheckRun(
        check_id=check_id,
        check_kind=check_kind,
        target_ids=[target_id],
        layer=CheckLayer.L2_PROBE,
        required=required,
        status=status,
        execution_source=exec_source,
        reason_code=reason_code,
        reasons=reasons,
        elapsed_ms=max(0, int(summary.elapsed_ms)),
        attempts=attempts,
        evidence_ids=ev_ids,
    )
    return CheckBatch(checks=[check], evidence=ev_list, findings=fnd_list, errors=diags)
