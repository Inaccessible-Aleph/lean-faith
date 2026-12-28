"""CLI entrypoint for `lean-faith` (`audit`, `diff`, `equiv`, `bench`, `mcp`)."""

from __future__ import annotations

import json
from importlib import resources
from pathlib import Path
from typing import Annotated

import typer
from rich.console import Console

from lean_faith import __version__
from lean_faith.ir import AuditReport, Severity
from lean_faith.pipeline import AuditConfig, audit_git_diff, audit_path
from lean_faith.report import (
    render_blueprint_summary,
    render_html,
    render_markdown,
    render_sarif,
    render_terminal,
)
from lean_faith.spec_resolver import collect_project_blueprint_nodes

app = typer.Typer(
    name="lean-faith",
    help="Semantic specification auditor for Lean 4 theorem statements.",
    no_args_is_help=True,
)
console = Console()


def _resolve_seed_cases_dir() -> Path | None:
    """Locate the 26-case seed benchmark directory from CWD, editable repo, or installed wheel."""
    candidates = [
        Path("benchmarks/seed_cases"),
        Path(__file__).resolve().parents[2] / "benchmarks" / "seed_cases",
    ]
    try:
        pkg_seed = Path(str(resources.files("lean_faith").joinpath("_seed_cases")))
        candidates.append(pkg_seed)
    except Exception:
        pass
    for c in candidates:
        if c.is_dir() and (c / "manifest.json").is_file():
            return c
    return None


def _parse_fail_on(value: str) -> Severity | None:
    low = value.strip().lower()
    if low in ("none", "off", "never", ""):
        return None
    return Severity(low)


def _write_outputs(
    report: AuditReport,
    json_out: Path | None,
    markdown_out: Path | None,
    sarif_out: Path | None,
    html_out: Path | None,
    quiet: bool,
    blueprint_out: Path | None = None,
    blueprint_root: Path | None = None,
) -> None:
    if not quiet:
        render_terminal(report, console=console)
    if json_out is not None:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(report.model_dump_json(indent=2), encoding="utf-8")
    if markdown_out is not None:
        markdown_out.parent.mkdir(parents=True, exist_ok=True)
        markdown_out.write_text(render_markdown(report), encoding="utf-8")
    if sarif_out is not None:
        sarif_out.parent.mkdir(parents=True, exist_ok=True)
        sarif_out.write_text(render_sarif(report), encoding="utf-8")
    if html_out is not None:
        html_out.parent.mkdir(parents=True, exist_ok=True)
        html_out.write_text(render_html(report), encoding="utf-8")
    if blueprint_out is not None:
        blueprint_out.parent.mkdir(parents=True, exist_ok=True)
        bp_nodes = collect_project_blueprint_nodes(blueprint_root) if blueprint_root else []
        blueprint_out.write_text(
            render_blueprint_summary(report, blueprint_nodes=bp_nodes),
            encoding="utf-8",
        )


def _check_exit_code(
    report: AuditReport,
    fail_on: str,
    fail_on_incomplete: bool | None = None,
) -> None:
    """Exit code contract:
      - 0: clean (or below threshold and complete / incomplete explicitly allowed)
      - 1: findings met or exceeded `--fail-on` severity threshold
      - 2: fatal extraction/CLI error with zero audited declarations
      - 3: incomplete audit (probe timeout/elaboration/heartbeat error or partial file error)
    """
    if report.errors and not report.results:
        raise typer.Exit(code=2)
    threshold = _parse_fail_on(fail_on)
    if (
        threshold is not None
        and report.max_severity is not None
        and report.max_severity.rank() >= threshold.rank()
    ):
        raise typer.Exit(code=1)
    effective_fail_incomplete = (
        (threshold is not None) if fail_on_incomplete is None else fail_on_incomplete
    )
    if effective_fail_incomplete and report.has_incomplete:
        raise typer.Exit(code=3)


@app.command()
def version() -> None:
    """Print lean-faith version."""
    console.print(f"lean-faith {__version__}")


@app.command()
def audit(
    target: Annotated[Path, typer.Argument(help="Path to a .lean file or directory.")],
    decl: Annotated[str | None, typer.Option("--decl", "-d", help="Specific declaration name to audit.")] = None,
    roots: Annotated[str | None, typer.Option("--roots", help="Comma-separated multi-root declarations to audit jointly (unified Lean Compass cone).")] = None,
    spec: Annotated[Path | None, typer.Option("--spec", "-s", help="Informal spec (.md or .tex) file.")] = None,
    config: Annotated[Path | None, typer.Option("--config", "-c", help="Optional path to lean-faith.toml.")] = None,
    no_llm: Annotated[bool, typer.Option("--no-llm/--llm", help="Skip Layer 3 LLM audit (default: offline 0-token mode).")] = True,
    no_probes: Annotated[bool, typer.Option("--no-probes", help="Skip Layer 2 kernel dynamic probes.")] = False,
    no_plausible: Annotated[bool, typer.Option("--no-plausible", help="Disable Plausible QuickCheck counterexample probing.")] = False,
    probe_chunk_size: Annotated[int | None, typer.Option("--probe-chunk-size", help="Max declarations per Layer 2 probe chunk (default 50).")] = None,
    probe_total_timeout: Annotated[float | None, typer.Option("--probe-total-timeout", help="Total Layer 2 probe time budget in seconds (default 180).")] = None,
    model: Annotated[str, typer.Option("--model", "-m", help="LLM model for Layer 3 blind back-translation (and judge if --judge-model unset).")] = "gpt-5.4-mini",
    provider: Annotated[str | None, typer.Option("--provider", help="LLM provider: auto, openai, openai-compat, anthropic, gemini, deepseek, openrouter, ollama.")] = None,
    judge_model: Annotated[str | None, typer.Option("--judge-model", help="Optional stronger model for Call B judging (e.g. gpt-5.5, claude-sonnet-4-5, gemini-2.5-pro).")] = None,
    judge_provider: Annotated[str | None, typer.Option("--judge-provider", help="Optional separate LLM provider for --judge-model (cross-provider hybrid).")] = None,
    base_url: Annotated[str | None, typer.Option("--base-url", help="Custom OpenAI-compatible or provider API base URL (vLLM, Ollama, LiteLLM).")] = None,
    escalate_model: Annotated[str | None, typer.Option("--escalate-model", help="Optional frontier model for cascading verification.")] = None,
    samples: Annotated[int, typer.Option("--samples", help="Self-consistency vote count for Layer 3 (1-5).")] = 1,
    dealias: Annotated[bool, typer.Option("--dealias/--no-dealias", help="Mask local def names during blind back-translation.")] = True,
    verify_witness: Annotated[bool, typer.Option("--verify-witness", help="Kernel-verify & lift LLM witnesses into Lean 4 refutations (LSG301).")] = False,
    suggest_fix: Annotated[bool, typer.Option("--suggest-fix", help="Generate minimal repaired Lean signature + re-audit it through Layers 0-2.")] = False,
    numeric_check: Annotated[bool, typer.Option("--numeric-check/--no-numeric-check", help="Run Layer 3b sandboxed Python numerical falsifier on multi-def analytic claims.")] = True,
    with_axiom_audit: Annotated[bool, typer.Option("--with-axiom-audit", help="Compose external `lake exe axiom-audit --json` into report.")] = False,
    safeverify_spec: Annotated[Path | None, typer.Option("--safeverify-spec", help="Compose external `SafeVerify` against reference spec .lean.")] = None,
    comparator_config: Annotated[Path | None, typer.Option("--comparator-config", help="Compose external `lake comparator` / `nanoda` independent kernel check.")] = None,
    comparator_paranoid: Annotated[bool, typer.Option("--comparator-paranoid", help="Pass `--paranoid` (nanoda/lean4lean) to `lake comparator`.")] = False,
    no_cache: Annotated[bool, typer.Option("--no-cache", help="Disable proof-body-immune Layer 3 cache.")] = False,
    json_out: Annotated[Path | None, typer.Option("--json-out", help="Write full JSON report.")] = None,
    markdown_out: Annotated[Path | None, typer.Option("--markdown-out", help="Write Markdown PR comment.")] = None,
    sarif_out: Annotated[Path | None, typer.Option("--sarif-out", help="Write SARIF 2.1.0 report.")] = None,
    html_out: Annotated[Path | None, typer.Option("--html-out", help="Write interactive HTML audit dashboard.")] = None,
    blueprint_out: Annotated[Path | None, typer.Option("--blueprint-out", help="Write Blueprint-node-grouped JSON audit summary.")] = None,
    fail_on: Annotated[str, typer.Option("--fail-on", help="Fail threshold: none, info, warn, high, critical.")] = "none",
    fail_on_incomplete: Annotated[
        bool | None,
        typer.Option(
            "--fail-on-incomplete/--allow-incomplete",
            help="Exit code 3 when any probe or file audit is incomplete (default: enabled whenever --fail-on != none).",
        ),
    ] = None,
    no_inline_ignore: Annotated[bool, typer.Option("--no-inline-ignore", help="Ignore all `-- lean-faith: ignore*` inline comments.")] = False,
    no_repo_config: Annotated[bool, typer.Option("--no-repo-config", help="Ignore auto-discovered repository `lean-faith.toml` (only honor explicit `--config`).")] = False,
    allow_empty: Annotated[bool, typer.Option("--allow-empty", help="Allow exit code 0 when a target directory contains zero `.lean` files.")] = False,
    strict: Annotated[bool, typer.Option("--strict", help="CI gate strict mode: enables `--no-inline-ignore`, `--no-repo-config`, and fails on empty targets.")] = False,
    quiet: Annotated[bool, typer.Option("--quiet", "-q", help="Suppress terminal table output.")] = False,
) -> None:
    """Audit Lean 4 declarations for vacuity, trap reachability, axiom purity, and semantic drift."""
    if not target.exists():
        console.print(f"[bold red]Target not found:[/bold red] {target}")
        raise typer.Exit(code=2)

    parsed_roots = [r.strip() for r in roots.split(",") if r.strip()] if roots else None
    cfg = AuditConfig(
        decl_name=decl,
        roots=parsed_roots,
        spec_path=spec,
        config_path=config,
        run_probes=not no_probes,
        enable_plausible=not no_plausible,
        probe_chunk_size=probe_chunk_size,
        probe_total_timeout_s=probe_total_timeout,
        run_llm=not no_llm,
        model=model,
        judge_model=judge_model,
        escalate_model=escalate_model,
        provider=provider,
        judge_provider=judge_provider,
        base_url=base_url,
        samples=samples,
        dealias=dealias,
        verify_witness=verify_witness,
        suggest_fix=suggest_fix,
        numeric_check=numeric_check,
        with_axiom_audit=with_axiom_audit,
        safeverify_spec=safeverify_spec,
        comparator_config=comparator_config,
        comparator_paranoid=comparator_paranoid,
        use_cache=not no_cache,
        ignore_inline_suppressions=no_inline_ignore or strict,
        ignore_repo_config=no_repo_config or strict,
        allow_empty=allow_empty,
        strict=strict,
    )
    report = audit_path(target, cfg)
    _write_outputs(
        report,
        json_out,
        markdown_out,
        sarif_out,
        html_out,
        quiet,
        blueprint_out=blueprint_out,
        blueprint_root=target.resolve(),
    )
    _check_exit_code(report, fail_on, fail_on_incomplete=fail_on_incomplete)


@app.command()
def diff(
    base: Annotated[str, typer.Option("--base", "-b", help="Git ref to diff against.")] = "origin/main",
    repo: Annotated[Path, typer.Option("--repo", help="Git repository root.")] = Path("."),
    spec: Annotated[Path | None, typer.Option("--spec", "-s", help="Optional spec file.")] = None,
    config: Annotated[Path | None, typer.Option("--config", "-c", help="Optional path to lean-faith.toml.")] = None,
    no_llm: Annotated[bool, typer.Option("--no-llm/--llm", help="Skip Layer 3 LLM audit.")] = True,
    no_plausible: Annotated[bool, typer.Option("--no-plausible", help="Disable Plausible counterexample probing.")] = False,
    probe_chunk_size: Annotated[int | None, typer.Option("--probe-chunk-size", help="Max declarations per Layer 2 probe chunk (default 50).")] = None,
    probe_total_timeout: Annotated[float | None, typer.Option("--probe-total-timeout", help="Total Layer 2 probe time budget in seconds (default 180).")] = None,
    no_diff_equiv: Annotated[bool, typer.Option("--no-diff-equiv", help="Skip automatic BASE-vs-HEAD equivalence check on edited theorems.")] = False,
    with_axiom_audit: Annotated[bool, typer.Option("--with-axiom-audit", help="Compose external `axiom-audit --json`.")] = False,
    model: Annotated[str, typer.Option("--model", "-m", help="LLM model for Layer 3 blind back-translation (and judge if --judge-model unset).")] = "gpt-5.4-mini",
    provider: Annotated[str | None, typer.Option("--provider", help="LLM provider: auto, openai, openai-compat, anthropic, gemini, deepseek, openrouter, ollama.")] = None,
    judge_model: Annotated[str | None, typer.Option("--judge-model", help="Optional stronger model for Call B judging.")] = None,
    judge_provider: Annotated[str | None, typer.Option("--judge-provider", help="Optional separate LLM provider for --judge-model.")] = None,
    base_url: Annotated[str | None, typer.Option("--base-url", help="Custom OpenAI-compatible or provider API base URL.")] = None,
    escalate_model: Annotated[str | None, typer.Option("--escalate-model", help="Optional frontier model for cascading verification.")] = None,
    numeric_check: Annotated[bool, typer.Option("--numeric-check/--no-numeric-check", help="Run Layer 3b sandboxed Python numerical falsifier on multi-def analytic claims.")] = True,
    samples: Annotated[int, typer.Option("--samples", help="Self-consistency vote count for Layer 3 (1-5).")] = 1,
    dealias: Annotated[bool, typer.Option("--dealias/--no-dealias", help="Mask local def names.")] = True,
    verify_witness: Annotated[bool, typer.Option("--verify-witness", help="Kernel-verify & lift LLM witnesses into Lean 4 refutations.")] = False,
    suggest_fix: Annotated[bool, typer.Option("--suggest-fix", help="Generate minimal repaired Lean signature + re-audit through Layers 0-2.")] = False,
    comparator_config: Annotated[Path | None, typer.Option("--comparator-config", help="Compose external `lake comparator` / `nanoda` check.")] = None,
    comparator_paranoid: Annotated[bool, typer.Option("--comparator-paranoid", help="Pass `--paranoid` to `lake comparator`.")] = False,
    json_out: Annotated[Path | None, typer.Option("--json-out", help="Write JSON report.")] = None,
    markdown_out: Annotated[Path | None, typer.Option("--markdown-out", help="Write Markdown report.")] = None,
    sarif_out: Annotated[Path | None, typer.Option("--sarif-out", help="Write SARIF report.")] = None,
    html_out: Annotated[Path | None, typer.Option("--html-out", help="Write interactive HTML dashboard.")] = None,
    blueprint_out: Annotated[Path | None, typer.Option("--blueprint-out", help="Write Blueprint-node-grouped JSON audit summary.")] = None,
    fail_on: Annotated[str, typer.Option("--fail-on", help="Fail threshold.")] = "critical",
    fail_on_incomplete: Annotated[
        bool | None,
        typer.Option(
            "--fail-on-incomplete/--allow-incomplete",
            help="Exit code 3 when any probe or file audit is incomplete (default: enabled whenever --fail-on != none).",
        ),
    ] = None,
    no_inline_ignore: Annotated[bool, typer.Option("--no-inline-ignore", help="Ignore all `-- lean-faith: ignore*` inline comments.")] = False,
    no_repo_config: Annotated[bool, typer.Option("--no-repo-config", help="Ignore repository `lean-faith.toml` (only honor explicit `--config`).")] = False,
    strict: Annotated[bool, typer.Option("--strict", help="CI gate strict mode: enables `--no-inline-ignore` and `--no-repo-config`.")] = False,
    quiet: Annotated[bool, typer.Option("--quiet", "-q", help="Suppress terminal output.")] = False,
) -> None:
    """Incrementally audit changed declarations since `--base` (with BASE-vs-HEAD equivalence check)."""
    cfg = AuditConfig(
        spec_path=spec,
        config_path=config,
        run_probes=True,
        enable_plausible=not no_plausible,
        probe_chunk_size=probe_chunk_size,
        probe_total_timeout_s=probe_total_timeout,
        check_diff_equiv=not no_diff_equiv,
        with_axiom_audit=with_axiom_audit,
        run_llm=not no_llm,
        model=model,
        judge_model=judge_model,
        escalate_model=escalate_model,
        provider=provider,
        judge_provider=judge_provider,
        base_url=base_url,
        numeric_check=numeric_check,
        samples=samples,
        dealias=dealias,
        verify_witness=verify_witness,
        suggest_fix=suggest_fix,
        comparator_config=comparator_config,
        comparator_paranoid=comparator_paranoid,
        ignore_inline_suppressions=no_inline_ignore or strict,
        ignore_repo_config=no_repo_config or strict,
        strict=strict,
    )
    report = audit_git_diff(base, repo.resolve(), cfg)
    _write_outputs(
        report,
        json_out,
        markdown_out,
        sarif_out,
        html_out,
        quiet,
        blueprint_out=blueprint_out,
        blueprint_root=repo.resolve(),
    )
    _check_exit_code(report, fail_on, fail_on_incomplete=fail_on_incomplete)


@app.command()
def equiv(
    candidate: Annotated[str, typer.Argument(help="Candidate Lean 4 proposition (e.g. '∀ a b : Nat, a + b = b + a').")],
    reference: Annotated[str | None, typer.Argument(help="Reference Lean 4 proposition to compare against (optional when --shadow is used).")] = None,
    shadow: Annotated[list[str] | None, typer.Option("--shadow", help="Repeatable ShadowBench SA-Pass auxiliary shadow proposition.")] = None,
    context_file: Annotated[Path | None, typer.Option("--context", "-f", help="Optional .lean file providing local definitions/imports.")] = None,
    json_out: Annotated[bool, typer.Option("--json", help="Print JSON result.")] = False,
) -> None:
    """Machine-check bidirectional semantic equivalence (`BEq+` / ShadowBench SA-Pass) between Lean 4 statements."""
    from lean_faith.equiv import check_shadow_alignment, check_statement_equivalence

    if shadow:
        res = check_shadow_alignment(candidate, shadow, context_file=context_file)
    elif reference is not None:
        res = check_statement_equivalence(candidate, reference, context_file=context_file)
    else:
        console.print("[bold red]Provide either a REFERENCE proposition or one or more --shadow options.[/bold red]")
        raise typer.Exit(code=2)
    if json_out:
        typer.echo(res.model_dump_json(indent=2))
    else:
        console.print(f"[bold]Relation:[/bold] {res.relation} ({res.elapsed_ms} ms)")
        console.print(f"  Forward  (Cand → Ref): {res.forward_proved}")
        console.print(f"  Backward (Ref → Cand): {res.backward_proved}")
        console.print(f"  Separated (¬ ↔)      : {res.separated_proved}")
        if res.sa_pass_soft is not None:
            console.print(f"  SA-Pass / SA-Pass_soft: {res.sa_pass} / {res.sa_pass_soft:.4f}")
        console.print(f"  Note: {res.note}")
    if res.relation in ("WEAKER", "SEPARATED", "ERROR"):
        raise typer.Exit(code=1)


@app.command("shadow-gen")
def shadow_gen(
    target_prop: Annotated[str, typer.Argument(help="Target Lean 4 proposition to decompose into ShadowBench shadows.")],
    spec: Annotated[Path | None, typer.Option("--spec", "-s", help="Optional informal specification file.")] = None,
    context_file: Annotated[Path | None, typer.Option("--context", "-f", help="Optional .lean file providing local defs/imports.")] = None,
    model: Annotated[str, typer.Option("--model", "-m", help="LLM model to draft candidate shadows.")] = "deepseek-chat",
    provider: Annotated[str | None, typer.Option("--provider", help="LLM provider.")] = None,
    base_url: Annotated[str | None, typer.Option("--base-url", help="Custom API base URL.")] = None,
    out: Annotated[Path | None, typer.Option("--out", help="Write verified shadow set JSON to file.")] = None,
) -> None:
    """Draft a ShadowBench shadow theorem set via LLM and verify completeness in the Lean 4 kernel."""
    from lean_faith.equiv import generate_verified_shadows

    spec_text = spec.read_text(encoding="utf-8", errors="replace") if (spec and spec.is_file()) else None
    result = generate_verified_shadows(
        target_prop=target_prop,
        informal_spec=spec_text,
        context_file=context_file,
        model=model,
        provider=provider,
        base_url=base_url,
    )
    rendered = json.dumps(result, indent=2, ensure_ascii=False)
    if out is not None:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(rendered, encoding="utf-8")
    typer.echo(rendered)
    if not result.get("complete"):
        raise typer.Exit(code=1)


@app.command()
def coverage(
    target: Annotated[Path, typer.Argument(help="Lean 4 project directory or .lean file.")],
    paper: Annotated[Path | None, typer.Option("--paper", "-p", help="Optional source LaTeX (.tex) or Markdown (.md) paper.")] = None,
    probes: Annotated[bool, typer.Option("--probes/--no-probes", help="Run Layer 2 vacuity/falsifiability probes during coverage check.")] = False,
    llm: Annotated[bool, typer.Option("--llm/--no-llm", help="Enable Layer 3 LLM alignment check.")] = False,
    model: Annotated[str, typer.Option("--model", "-m", help="LLM model when --llm is set.")] = "deepseek-chat",
    judge_model: Annotated[str | None, typer.Option("--judge-model", help="Optional judge model when --llm is set.")] = None,
    provider: Annotated[str | None, typer.Option("--provider", help="LLM provider.")] = None,
    base_url: Annotated[str | None, typer.Option("--base-url", help="Custom API base URL.")] = None,
    export_tasks: Annotated[Path | None, typer.Option("--export-tasks", help="Export dependency-ordered AI Agent task queue JSON.")] = None,
    json_out: Annotated[Path | None, typer.Option("--json-out", help="Write full coverage report JSON.")] = None,
    markdown_out: Annotated[Path | None, typer.Option("--markdown-out", help="Write Markdown coverage matrix.")] = None,
    quiet: Annotated[bool, typer.Option("--quiet", "-q", help="Suppress terminal table.")] = False,
) -> None:
    """Compute LeanTrail 5-state Paper/Blueprint coverage matrix + Agent task queue."""
    from lean_faith.coverage import (
        audit_paper_coverage,
        export_agent_task_queue,
        render_coverage_markdown,
        render_coverage_terminal,
    )

    if not target.exists():
        console.print(f"[bold red]Target not found:[/bold red] {target}")
        raise typer.Exit(code=2)

    cov_report = audit_paper_coverage(
        target_path=target,
        paper_path=paper,
        run_probes=probes,
        run_llm=llm,
        model=model,
        judge_model=judge_model,
        provider=provider,
        base_url=base_url,
    )
    if not quiet:
        render_coverage_terminal(cov_report, console=console)
    if json_out is not None:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(cov_report.model_dump_json(indent=2), encoding="utf-8")
    if markdown_out is not None:
        markdown_out.parent.mkdir(parents=True, exist_ok=True)
        markdown_out.write_text(render_coverage_markdown(cov_report), encoding="utf-8")
    if export_tasks is not None:
        export_tasks.parent.mkdir(parents=True, exist_ok=True)
        export_tasks.write_text(export_agent_task_queue(cov_report), encoding="utf-8")


@app.command()
def bench(
    dataset: Annotated[
        str,
        typer.Option(
            "--dataset",
            help="Benchmark suite: `seed` (26 offline cases), `mixed` (LeanReviewBench + FormalRx-Test), or `leanreviewbench` (full 197 real projects).",
        ),
    ] = "seed",
    limit: Annotated[int, typer.Option("--limit", "-n", help="Sample size for `mixed` (or optional cap for `leanreviewbench`).")] = 30,
    seed: Annotated[int, typer.Option("--seed", help="Random seed for stratified sampling.")] = 42,
    prepare_only: Annotated[
        bool,
        typer.Option("--prepare-only", help="Download and save stratified mixed sample without running LLM."),
    ] = False,
    no_llm: Annotated[
        bool,
        typer.Option(
            "--no-llm/--llm",
            help="Skip Layer 3 LLM (on `seed` or with `--ablation all`; pass `--llm` to include Layer 3).",
        ),
    ] = True,
    model: Annotated[str, typer.Option("--model", "-m", help="LLM model for Layer 3.")] = "gpt-5.4-mini",
    provider: Annotated[str | None, typer.Option("--provider", help="LLM provider: auto, openai, openai-compat, anthropic, gemini, deepseek, openrouter, ollama.")] = None,
    judge_model: Annotated[str | None, typer.Option("--judge-model", help="Optional stronger judge model for Asymmetric 2-Call Hybrid.")] = None,
    judge_provider: Annotated[str | None, typer.Option("--judge-provider", help="Optional separate LLM provider for --judge-model.")] = None,
    base_url: Annotated[str | None, typer.Option("--base-url", help="Custom API base URL.")] = None,
    escalate_model: Annotated[str | None, typer.Option("--escalate-model", help="Optional frontier escalation model for cascading verification.")] = None,
    samples: Annotated[int, typer.Option("--samples", help="Self-consistency vote count (1-5).")] = 1,
    workers: Annotated[int, typer.Option("--workers", "-w", help="Parallel worker threads for full benchmarks.")] = 4,
    checkpoint: Annotated[Path | None, typer.Option("--checkpoint", help="Incremental JSONL checkpoint file for resume on `leanreviewbench`.")] = None,
    sample_file: Annotated[
        Path,
        typer.Option("--sample-file", help="Path to cached mixed sample JSON."),
    ] = Path("benchmarks/data/mixed_sample.json"),
    refresh: Annotated[
        bool,
        typer.Option("--refresh", help="Force re-downloading the mixed sample."),
    ] = False,
    flag_on: Annotated[
        str,
        typer.Option("--flag-on", help="Minimum severity counted as flagged: warn (SUSPICIOUS+MISFORMALIZED) or high (MISFORMALIZED only)."),
    ] = "warn",
    ablation: Annotated[
        str,
        typer.Option("--ablation", help="Layer ablation mode: auto, static (L1 only), kernel (L1+L2), llm (L1+L2+L3), or all."),
    ] = "auto",
    split: Annotated[
        str,
        typer.Option("--split", help="Project-grouped split preventing project leakage: all, dev, or test."),
    ] = "all",
    dev_ratio: Annotated[
        float,
        typer.Option("--dev-ratio", help="Fraction of projects assigned to dev when --split is dev or test."),
    ] = 0.3,
    out: Annotated[Path | None, typer.Option("--out", help="Write JSON benchmark summary.")] = None,
) -> None:
    """Run reproducible semantic-alignment benchmarks with trivial baselines, bootstrap CIs, project splits, and ablations."""
    from lean_faith.bench import run_leanreviewbench_full, run_mixed_benchmark, run_seed_benchmark

    abl_norm = ablation.strip().lower()
    if abl_norm not in ("auto", "static", "kernel", "llm", "all"):
        console.print(
            f"[bold red]Unknown ablation mode:[/bold red] {ablation} "
            "(use `auto`, `static`, `kernel`, `llm`, or `all`)"
        )
        raise typer.Exit(code=2)

    try:
        flag_sev = Severity(flag_on.strip().lower())
    except ValueError:
        console.print(
            f"[bold red]Unknown --flag-on severity:[/bold red] {flag_on} "
            "(use `info`, `warn`, `high`, or `critical`)"
        )
        raise typer.Exit(code=2) from None

    if dataset == "seed":
        seed_dir = _resolve_seed_cases_dir()
        if seed_dir is None:
            console.print(
                "[bold red]Seed benchmark directory not found.[/bold red] "
                "Run from a lean-faith checkout or reinstall a lean-faith wheel containing bundled seed cases."
            )
            raise typer.Exit(code=2)
        if abl_norm == "all":
            modes = ["static", "kernel"] + ([] if no_llm else ["llm"])
            ablation_runs: dict[str, dict] = {}
            for m_name in modes:
                m_res, d_res = run_seed_benchmark(
                    seed_dir=seed_dir,
                    run_llm=(m_name == "llm"),
                    model=model,
                    judge_model=judge_model,
                    escalate_model=escalate_model,
                    provider=provider,
                    judge_provider=judge_provider,
                    base_url=base_url,
                    samples=samples,
                    flag_threshold=flag_sev,
                    ablation=m_name,  # type: ignore[arg-type]
                    split=split,
                    dev_ratio=dev_ratio,
                    split_seed=seed,
                    console=console,
                )
                ablation_runs[m_name] = {"metrics": m_res.to_dict(), "details": d_res}
            if out is not None:
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_text(json.dumps({"ablation": ablation_runs}, indent=2), encoding="utf-8")
        else:
            abl_arg = None if abl_norm == "auto" else abl_norm
            metrics, details = run_seed_benchmark(
                seed_dir=seed_dir,
                run_llm=not no_llm,
                model=model,
                judge_model=judge_model,
                escalate_model=escalate_model,
                provider=provider,
                judge_provider=judge_provider,
                base_url=base_url,
                samples=samples,
                flag_threshold=flag_sev,
                ablation=abl_arg,  # type: ignore[arg-type]
                split=split,
                dev_ratio=dev_ratio,
                split_seed=seed,
                console=console,
            )
            if out is not None:
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_text(
                    json.dumps({"metrics": metrics.to_dict(), "details": details}, indent=2),
                    encoding="utf-8",
                )
    elif dataset == "mixed":
        if not prepare_only and abl_norm == "all":
            modes = ["static", "kernel"] + ([] if no_llm else ["llm"])
            ablation_runs = {}
            for idx, m_name in enumerate(modes):
                m_res, d_res = run_mixed_benchmark(
                    sample_path=sample_file,
                    total_limit=limit,
                    seed=seed,
                    prepare_only=False,
                    model=model,
                    judge_model=judge_model,
                    escalate_model=escalate_model,
                    provider=provider,
                    judge_provider=judge_provider,
                    base_url=base_url,
                    samples=samples,
                    flag_threshold=flag_sev,
                    force_refresh=(refresh if idx == 0 else False),
                    ablation=m_name,  # type: ignore[arg-type]
                    split=split,
                    dev_ratio=dev_ratio,
                    console=console,
                )
                if m_res is not None:
                    ablation_runs[m_name] = {"metrics": m_res.to_dict(), "details": d_res}
            if out is not None:
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_text(json.dumps({"ablation": ablation_runs}, indent=2), encoding="utf-8")
        else:
            abl_arg = "llm" if abl_norm == "auto" else abl_norm
            metrics, details = run_mixed_benchmark(
                sample_path=sample_file,
                total_limit=limit,
                seed=seed,
                prepare_only=prepare_only,
                model=model,
                judge_model=judge_model,
                escalate_model=escalate_model,
                provider=provider,
                judge_provider=judge_provider,
                base_url=base_url,
                samples=samples,
                flag_threshold=flag_sev,
                force_refresh=refresh,
                ablation=abl_arg,  # type: ignore[arg-type]
                split=split,
                dev_ratio=dev_ratio,
                console=console,
            )
            if out is not None and metrics is not None:
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_text(
                    json.dumps({"metrics": metrics.to_dict(), "details": details}, indent=2),
                    encoding="utf-8",
                )
    elif dataset == "leanreviewbench":
        if abl_norm == "all":
            modes = ["static", "kernel"] + ([] if no_llm else ["llm"])
            ablation_runs = {}
            for m_name in modes:
                mode_ckpt = (
                    checkpoint.with_name(f"{checkpoint.stem}_{m_name}{checkpoint.suffix}")
                    if checkpoint is not None
                    else None
                )
                m_res, d_res = run_leanreviewbench_full(
                    repo_dir=Path(".lean-faith-cache/LeanReviewBench"),
                    model=model,
                    judge_model=judge_model,
                    escalate_model=escalate_model,
                    provider=provider,
                    judge_provider=judge_provider,
                    base_url=base_url,
                    samples=samples,
                    flag_threshold=flag_sev,
                    checkpoint_path=mode_ckpt,
                    workers=workers,
                    limit=limit if limit != 30 else None,
                    ablation=m_name,  # type: ignore[arg-type]
                    split=split,
                    dev_ratio=dev_ratio,
                    split_seed=seed,
                    console=console,
                )
                ablation_runs[m_name] = {"metrics": m_res.to_dict(), "details": d_res}
            if out is not None:
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_text(json.dumps({"ablation": ablation_runs}, indent=2), encoding="utf-8")
        else:
            abl_arg = "llm" if abl_norm == "auto" else abl_norm
            metrics, details = run_leanreviewbench_full(
                repo_dir=Path(".lean-faith-cache/LeanReviewBench"),
                model=model,
                judge_model=judge_model,
                escalate_model=escalate_model,
                provider=provider,
                judge_provider=judge_provider,
                base_url=base_url,
                samples=samples,
                flag_threshold=flag_sev,
                checkpoint_path=checkpoint,
                workers=workers,
                limit=limit if limit != 30 else None,
                ablation=abl_arg,  # type: ignore[arg-type]
                split=split,
                dev_ratio=dev_ratio,
                split_seed=seed,
                console=console,
            )
            if out is not None:
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_text(
                    json.dumps({"metrics": metrics.to_dict(), "details": details}, indent=2),
                    encoding="utf-8",
                )
    else:
        console.print(
            f"[bold red]Unknown dataset:[/bold red] {dataset} (use `seed`, `mixed`, or `leanreviewbench`)"
        )
        raise typer.Exit(code=2)


@app.command()
def mcp() -> None:
    """Start the read-only lean-faith MCP server (stdio) for Codex CLI / Claude Code."""
    from lean_faith.mcp_server import run_mcp_server

    run_mcp_server()
