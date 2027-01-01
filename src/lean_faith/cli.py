"""CLI entrypoint for `lean-faith` (`audit`, `diff`, `equiv`, `bench`, `mcp`)."""

from __future__ import annotations

import json
from importlib import resources
from pathlib import Path
from typing import Annotated

import typer
from rich.console import Console

from lean_faith import __version__
from lean_faith.audit_policy import parse_fail_on as _policy_parse_fail_on
from lean_faith.audit_policy import resolve_effective_policy
from lean_faith.audit_result import AuditReportV2
from lean_faith.ir import AuditReport, Severity
from lean_faith.pipeline import (
    AuditConfig,
    AuditRequest,
    audit_v2_with_v1,
    build_v2_report_from_v1,
)
from lean_faith.report import (
    render_blueprint_summary,
    render_html,
    render_markdown,
    render_sarif,
    render_terminal,
)
from lean_faith.report_compat import parse_output_format, project_v1
from lean_faith.report_compat import render as render_compat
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
    parsed = _policy_parse_fail_on(value)
    return None if parsed == "none" else parsed


def _write_outputs(
    report: AuditReport,
    json_out: Path | None,
    markdown_out: Path | None,
    sarif_out: Path | None,
    html_out: Path | None,
    quiet: bool,
    blueprint_out: Path | None = None,
    blueprint_root: Path | None = None,
    *,
    report_v2: AuditReportV2 | None = None,
    output_format: str = "v1",
) -> None:
    fmt = parse_output_format(output_format)
    if not quiet:
        render_terminal(report, console=console, report_v2=report_v2)
    if json_out is not None:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_text = (
            render_compat(report_v2, "v2")
            if (report_v2 is not None and fmt == "v2")
            else report.model_dump_json(indent=2)
        )
        json_out.write_text(json_text, encoding="utf-8")
    if markdown_out is not None:
        markdown_out.parent.mkdir(parents=True, exist_ok=True)
        markdown_out.write_text(render_markdown(report, report_v2=report_v2), encoding="utf-8")
    if sarif_out is not None:
        sarif_out.parent.mkdir(parents=True, exist_ok=True)
        sarif_out.write_text(render_sarif(report, report_v2=report_v2), encoding="utf-8")
    if html_out is not None:
        html_out.parent.mkdir(parents=True, exist_ok=True)
        html_out.write_text(render_html(report, report_v2=report_v2), encoding="utf-8")
    if blueprint_out is not None:
        blueprint_out.parent.mkdir(parents=True, exist_ok=True)
        bp_nodes = collect_project_blueprint_nodes(blueprint_root) if blueprint_root else []
        blueprint_out.write_text(
            render_blueprint_summary(report, blueprint_nodes=bp_nodes, report_v2=report_v2),
            encoding="utf-8",
        )


def _check_exit_code(
    report: AuditReport,
    fail_on: str,
    fail_on_incomplete: bool | None = None,
) -> None:
    """Exit code contract delegated to the unified v2 policy engine:
      - 0: clean (or below threshold and complete / incomplete explicitly allowed)
      - 1: findings met or exceeded `--fail-on` severity threshold
      - 2: fatal extraction/CLI error with zero audited declarations
      - 3: incomplete audit (probe timeout/elaboration/heartbeat error or partial file error)
    """
    policy = resolve_effective_policy(
        command="audit",
        fail_on=fail_on,
        fail_on_incomplete=fail_on_incomplete,
    )
    report_v2 = build_v2_report_from_v1(report, policy)
    if report_v2.decision.exit_code != 0:
        raise typer.Exit(code=report_v2.decision.exit_code)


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
    provider: Annotated[str | None, typer.Option("--provider", help="LLM provider: auto, openai, openai-compat, anthropic, gemini, deepseek, opencode-go, openrouter, ollama.")] = None,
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
    comparator_config: Annotated[Path | None, typer.Option("--comparator-config", help="Run `lake comparator`. Startup and build failures leave the check incomplete.")] = None,
    comparator_paranoid: Annotated[bool, typer.Option("--comparator-paranoid", help="Request additional kernel checks bundled with this Lake version.")] = False,
    no_cache: Annotated[bool, typer.Option("--no-cache", help="Disable proof-body-immune Layer 3 cache.")] = False,
    output_format: Annotated[str, typer.Option("--format", help="JSON report format: v1 (default compatibility projection) or v2 (Protocol 2.0).")] = "v1",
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
    try:
        policy = resolve_effective_policy(
            command="audit",
            fail_on=fail_on,
            fail_on_incomplete=fail_on_incomplete,
            strict=strict,
            allow_empty=allow_empty,
        )
    except ValueError as exc:
        console.print(f"[bold red]Invalid --fail-on value:[/bold red] {exc}")
        raise typer.Exit(code=2) from None

    try:
        fmt = parse_output_format(output_format)
    except ValueError as exc:
        console.print(f"[bold red]Invalid --format value:[/bold red] {exc}")
        raise typer.Exit(code=2) from None

    req = AuditRequest(target=target, config=cfg, mode="audit")
    report_v2, report = audit_v2_with_v1(req, policy)
    projected_v1 = project_v1(report_v2, base_v1=report)
    decision = report_v2.decision
    _write_outputs(
        projected_v1,
        json_out,
        markdown_out,
        sarif_out,
        html_out,
        quiet,
        blueprint_out=blueprint_out,
        blueprint_root=target.resolve(),
        report_v2=report_v2,
        output_format=fmt,
    )
    if decision.exit_code != 0:
        raise typer.Exit(code=decision.exit_code)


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
    provider: Annotated[str | None, typer.Option("--provider", help="LLM provider: auto, openai, openai-compat, anthropic, gemini, deepseek, opencode-go, openrouter, ollama.")] = None,
    judge_model: Annotated[str | None, typer.Option("--judge-model", help="Optional stronger model for Call B judging.")] = None,
    judge_provider: Annotated[str | None, typer.Option("--judge-provider", help="Optional separate LLM provider for --judge-model.")] = None,
    base_url: Annotated[str | None, typer.Option("--base-url", help="Custom OpenAI-compatible or provider API base URL.")] = None,
    escalate_model: Annotated[str | None, typer.Option("--escalate-model", help="Optional frontier model for cascading verification.")] = None,
    numeric_check: Annotated[bool, typer.Option("--numeric-check/--no-numeric-check", help="Run Layer 3b sandboxed Python numerical falsifier on multi-def analytic claims.")] = True,
    samples: Annotated[int, typer.Option("--samples", help="Self-consistency vote count for Layer 3 (1-5).")] = 1,
    dealias: Annotated[bool, typer.Option("--dealias/--no-dealias", help="Mask local def names.")] = True,
    verify_witness: Annotated[bool, typer.Option("--verify-witness", help="Kernel-verify & lift LLM witnesses into Lean 4 refutations.")] = False,
    suggest_fix: Annotated[bool, typer.Option("--suggest-fix", help="Generate minimal repaired Lean signature + re-audit through Layers 0-2.")] = False,
    comparator_config: Annotated[Path | None, typer.Option("--comparator-config", help="Run `lake comparator`. Startup and build failures leave the check incomplete.")] = None,
    comparator_paranoid: Annotated[bool, typer.Option("--comparator-paranoid", help="Pass `--paranoid` to `lake comparator`.")] = False,
    output_format: Annotated[str, typer.Option("--format", help="JSON report format: v1 (default compatibility projection) or v2 (Protocol 2.0).")] = "v1",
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
    try:
        policy = resolve_effective_policy(
            command="diff",
            fail_on=fail_on,
            fail_on_incomplete=fail_on_incomplete,
            strict=strict,
            allow_empty=False,
        )
    except ValueError as exc:
        console.print(f"[bold red]Invalid --fail-on value:[/bold red] {exc}")
        raise typer.Exit(code=2) from None

    resolved_repo = repo.resolve()
    req = AuditRequest(
        target=resolved_repo,
        config=cfg,
        mode="diff",
        git_base=base,
        repo_dir=resolved_repo,
    )
    try:
        fmt = parse_output_format(output_format)
    except ValueError as exc:
        console.print(f"[bold red]Invalid --format value:[/bold red] {exc}")
        raise typer.Exit(code=2) from None

    report_v2, report = audit_v2_with_v1(req, policy)
    projected_v1 = project_v1(report_v2, base_v1=report)
    decision = report_v2.decision
    _write_outputs(
        projected_v1,
        json_out,
        markdown_out,
        sarif_out,
        html_out,
        quiet,
        blueprint_out=blueprint_out,
        blueprint_root=resolved_repo,
        report_v2=report_v2,
        output_format=fmt,
    )
    if decision.exit_code != 0:
        raise typer.Exit(code=decision.exit_code)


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
    limit: Annotated[
        int | None,
        typer.Option(
            "--limit",
            "-n",
            help="Sample size for `mixed` (default 30 when omitted) or optional cap for `leanreviewbench` / `seed`.",
        ),
    ] = None,
    seed: Annotated[int, typer.Option("--seed", help="Random seed for stratified sampling and project split.")] = 42,
    prepare_only: Annotated[
        bool,
        typer.Option("--prepare-only", help="Freeze sample/manifest without running audits or creating model clients."),
    ] = False,
    no_llm: Annotated[
        bool | None,
        typer.Option(
            "--no-llm/--llm",
            help="Explicitly disable or enable Layer 3 LLM (default: unspecified -> auto selects kernel, all selects static+kernel).",
        ),
    ] = None,
    model: Annotated[str, typer.Option("--model", "-m", help="LLM model for Layer 3.")] = "gpt-5.4-mini",
    provider: Annotated[str | None, typer.Option("--provider", help="LLM provider: auto, openai, openai-compat, anthropic, gemini, deepseek, opencode-go, openrouter, ollama.")] = None,
    judge_model: Annotated[str | None, typer.Option("--judge-model", help="Optional stronger judge model for Asymmetric 2-Call Hybrid.")] = None,
    judge_provider: Annotated[str | None, typer.Option("--judge-provider", help="Optional separate LLM provider for --judge-model.")] = None,
    base_url: Annotated[str | None, typer.Option("--base-url", help="Custom API base URL.")] = None,
    escalate_model: Annotated[str | None, typer.Option("--escalate-model", help="Optional frontier escalation model for cascading verification.")] = None,
    samples: Annotated[int, typer.Option("--samples", help="Self-consistency vote count (1-5).")] = 1,
    workers: Annotated[int, typer.Option("--workers", "-w", help="Parallel worker threads for full benchmarks.")] = 4,
    checkpoint: Annotated[Path | None, typer.Option("--checkpoint", help="Checkpoint directory/path for resume across `seed`, `mixed`, and `leanreviewbench`.")] = None,
    retry_failed: Annotated[bool, typer.Option("--retry-failed", help="Explicitly retry previously committed error/incomplete cases when resuming.")] = False,
    sample_file: Annotated[
        Path,
        typer.Option("--sample-file", help="Path to cached mixed sample JSON."),
    ] = Path("benchmarks/data/mixed_sample.json"),
    repo_dir: Annotated[
        Path | None,
        typer.Option("--repo-dir", help="Trusted LeanReviewBench checkout. For mixed, bind and compile local project dependencies."),
    ] = None,
    refresh: Annotated[
        bool,
        typer.Option("--refresh", help="Force re-downloading the mixed sample."),
    ] = False,
    flag_on: Annotated[
        str,
        typer.Option("--flag-on", help="Minimum severity counted as flagged: info, warn, high, or critical."),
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
    manifest_dir: Annotated[
        Path | None,
        typer.Option("--manifest-dir", help="Directory to write canonical manifest.json and cases.jsonl."),
    ] = None,
    retention: Annotated[
        str,
        typer.Option("--retention", help="Artifact retention policy: digest_only (default) or replay_allowed."),
    ] = "digest_only",
    out: Annotated[Path | None, typer.Option("--out", help="Write JSON benchmark summary.")] = None,
) -> None:
    """Run reproducible semantic-alignment benchmarks with trivial baselines, bootstrap CIs, project splits, and ablations."""
    from itertools import combinations

    from lean_faith.bench import run_leanreviewbench_full, run_mixed_benchmark, run_seed_benchmark
    from lean_faith.bench_checkpoint import CanonicalBenchRun, redact_bench_output_payload
    from lean_faith.bench_manifest import (
        default_manifest_dir,
        preflight_manifest_targets,
        read_bench_manifest,
        resolve_bench_modes,
        resolve_effective_limit,
        resolve_retention,
    )
    from lean_faith.bench_metrics import (
        BENCH_SCORING_PROTOCOL_VERSION,
        compare_canonical_runs,
        print_paired_comparison,
        summarize_canonical_run,
    )

    def _load_frozen_manifest(m_dir: Path | None) -> tuple[dict | None, list[dict] | None]:
        if m_dir is None or not (m_dir / "cases.jsonl").is_file():
            return None, None
        m_obj, f_cases = read_bench_manifest(m_dir)
        return m_obj, f_cases

    def _summarize_cli_run(
        c_run: CanonicalBenchRun | None,
        m_res,
        m_dir: Path | None,
        mode_name: str,
    ):
        if c_run is None:
            return None, None
        m_obj, f_cases = _load_frozen_manifest(m_dir)
        exp_key = None
        exp_cases_digest = None
        if isinstance(m_obj, dict):
            exp_cases_digest = m_obj.get("cases_digest")
            exps = m_obj.get("experiments") or {}
            if isinstance(exps, dict) and isinstance(exps.get(mode_name), dict):
                exp_key = exps[mode_name].get("experiment_key")
        summary_obj = summarize_canonical_run(
            c_run,
            ordered_case_records=f_cases,
            expected_experiment_key=exp_key,
            expected_mode=mode_name,
            expected_cases_digest=exp_cases_digest,
            expected_flag_threshold=flag_sev.value,
            bootstrap_seed=seed,
            legacy_metrics=(m_res.to_dict() if m_res is not None else None),
        )
        return summary_obj, f_cases

    def _isolate_summary_error_count(summary_obj: dict | None) -> tuple[dict | None, dict[str, int]]:
        if not isinstance(summary_obj, dict):
            return summary_obj, {}
        saved: dict[str, int] = {}
        cloned = dict(summary_obj)
        mt = summary_obj.get("main_table")
        if isinstance(mt, dict) and isinstance(mt.get("state_counts"), dict):
            sc = dict(mt["state_counts"])
            err_val = sc.get("error")
            if isinstance(err_val, int) and not isinstance(err_val, bool):
                saved["main_table"] = sc.pop("error")
                mt_clone = dict(mt)
                mt_clone["state_counts"] = sc
                cloned["main_table"] = mt_clone
        pv = summary_obj.get("preview")
        if isinstance(pv, dict) and isinstance(pv.get("state_counts_with_pending"), dict):
            scp = dict(pv["state_counts_with_pending"])
            err_val = scp.get("error")
            if isinstance(err_val, int) and not isinstance(err_val, bool):
                saved["preview"] = scp.pop("error")
                pv_clone = dict(pv)
                pv_clone["state_counts_with_pending"] = scp
                cloned["preview"] = pv_clone
        return cloned, saved

    def _restore_summary_error_count(summary_obj: dict | None, saved: dict[str, int]) -> None:
        if not isinstance(summary_obj, dict) or not saved:
            return
        if "main_table" in saved:
            mt = summary_obj.get("main_table")
            if isinstance(mt, dict) and isinstance(mt.get("state_counts"), dict):
                mt["state_counts"]["error"] = saved["main_table"]
        if "preview" in saved:
            pv = summary_obj.get("preview")
            if isinstance(pv, dict) and isinstance(pv.get("state_counts_with_pending"), dict):
                pv["state_counts_with_pending"]["error"] = saved["preview"]

    def _write_redacted_out(out_file: Path, payload: dict) -> None:
        out_file.parent.mkdir(parents=True, exist_ok=True)
        sanitized = dict(payload)
        saved_top: dict[str, int] = {}
        saved_ablation: dict[str, dict[str, int]] = {}
        if "canonical_summary" in payload:
            sanitized["canonical_summary"], saved_top = _isolate_summary_error_count(payload.get("canonical_summary"))
        if isinstance(payload.get("ablation"), dict):
            abl_clone: dict = {}
            for mode_k, raw_entry in payload["ablation"].items():
                if isinstance(raw_entry, dict) and "canonical_summary" in raw_entry:
                    entry_clone = dict(raw_entry)
                    entry_clone["canonical_summary"], saved_m = _isolate_summary_error_count(
                        raw_entry.get("canonical_summary")
                    )
                    if saved_m:
                        saved_ablation[mode_k] = saved_m
                    abl_clone[mode_k] = entry_clone
                else:
                    abl_clone[mode_k] = raw_entry
            sanitized["ablation"] = abl_clone
        safe_payload = redact_bench_output_payload(sanitized, retention=eff_retention)
        if saved_top:
            _restore_summary_error_count(safe_payload.get("canonical_summary"), saved_top)
        if saved_ablation and isinstance(safe_payload.get("ablation"), dict):
            for mode_k, saved_m in saved_ablation.items():
                safe_entry = safe_payload["ablation"].get(mode_k)
                if isinstance(safe_entry, dict):
                    _restore_summary_error_count(safe_entry.get("canonical_summary"), saved_m)
        out_file.write_text(json.dumps(safe_payload, indent=2), encoding="utf-8")

    def _write_single_out(
        out_file: Path,
        c_run: CanonicalBenchRun | None,
        m_res,
        d_res: list,
        m_dir: Path | None,
        mode_name: str,
    ) -> None:
        d3_summary, _ = _summarize_cli_run(c_run, m_res, m_dir, mode_name)
        if m_res is None and d3_summary is None:
            return
        payload = {
            "protocol_version": BENCH_SCORING_PROTOCOL_VERSION,
            "canonical_summary": (d3_summary.to_dict() if d3_summary is not None else None),
            "metrics": (m_res.to_dict() if m_res is not None else None),
            "details": d_res,
            "legacy_compatibility": (
                d3_summary.legacy_compatibility
                if d3_summary is not None
                else (
                    {
                        "projection_only": True,
                        "not_main_table": True,
                        "metrics": m_res.to_dict(),
                    }
                    if m_res is not None
                    else None
                )
            ),
        }
        _write_redacted_out(out_file, payload)

    def _build_all_comparisons(
        runs_by_mode: dict[str, CanonicalBenchRun],
        m_dir: Path | None,
        cases_by_mode: dict[str, list[dict]] | None = None,
    ) -> dict[str, dict]:
        m_obj, f_cases = _load_frozen_manifest(m_dir)
        if f_cases is None and not cases_by_mode:
            return {}
        exps = m_obj.get("experiments") if isinstance(m_obj, dict) else None
        exp_cases_digest = m_obj.get("cases_digest") if isinstance(m_obj, dict) else None
        comps: dict[str, dict] = {}
        for left_m, right_m in combinations(resolved_modes, 2):
            if f_cases is not None:
                left_ek = (
                    exps.get(left_m, {}).get("experiment_key")
                    if isinstance(exps, dict) and isinstance(exps.get(left_m), dict)
                    else None
                )
                right_ek = (
                    exps.get(right_m, {}).get("experiment_key")
                    if isinstance(exps, dict) and isinstance(exps.get(right_m), dict)
                    else None
                )
                comp = compare_canonical_runs(
                    runs_by_mode.get(left_m),
                    runs_by_mode.get(right_m),
                    ordered_case_records=f_cases,
                    left_experiment_key=left_ek,
                    right_experiment_key=right_ek,
                    left_cases_digest=exp_cases_digest,
                    right_cases_digest=exp_cases_digest,
                    left_flag_threshold=flag_sev.value,
                    right_flag_threshold=flag_sev.value,
                    seed=seed,
                )
            else:
                cbm = cases_by_mode or {}
                comp = compare_canonical_runs(
                    runs_by_mode.get(left_m),
                    runs_by_mode.get(right_m),
                    left_cases=cbm.get(left_m),
                    right_cases=cbm.get(right_m),
                    left_flag_threshold=flag_sev.value,
                    right_flag_threshold=flag_sev.value,
                    seed=seed,
                )
            comps[f"{left_m}_vs_{right_m}"] = comp.to_dict()
            print_paired_comparison(comp, console)
        return comps

    llm_preference: bool | None = None if no_llm is None else (not no_llm)
    abl_norm = ablation.strip().lower()
    try:
        resolved_modes, _ = resolve_bench_modes(abl_norm, llm_preference)
    except ValueError as exc:
        console.print(f"[bold red]{exc}[/bold red]")
        raise typer.Exit(code=2) from None

    try:
        eff_retention = resolve_retention(retention)
    except ValueError as exc:
        console.print(f"[bold red]{exc}[/bold red]")
        raise typer.Exit(code=2) from None

    if dataset not in ("seed", "mixed", "leanreviewbench"):
        console.print(
            f"[bold red]Unknown dataset:[/bold red] {dataset} (use `seed`, `mixed`, or `leanreviewbench`)"
        )
        raise typer.Exit(code=2)

    try:
        eff_limit, limit_explicit = resolve_effective_limit(dataset, limit)
    except ValueError as exc:
        console.print(f"[bold red]{exc}[/bold red]")
        raise typer.Exit(code=2) from None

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
        eff_manifest_dir = (
            manifest_dir
            if manifest_dir is not None
            else (default_manifest_dir("seed", out_path=out) if (prepare_only or out is not None) else None)
        )
        if eff_manifest_dir is not None:
            try:
                preflight_manifest_targets(
                    eff_manifest_dir,
                    out_path=out,
                    source_paths=(seed_dir,),
                    dataset_kind="seed",
                )
            except ValueError as exc:
                console.print(f"[bold red]{exc}[/bold red]")
                raise typer.Exit(code=2) from None
        if prepare_only:
            try:
                run_seed_benchmark(
                    seed_dir=seed_dir,
                    run_llm=llm_preference,
                    model=model,
                    judge_model=judge_model,
                    escalate_model=escalate_model,
                    provider=provider,
                    judge_provider=judge_provider,
                    base_url=base_url,
                    samples=samples,
                    flag_threshold=flag_sev,
                    ablation=resolved_modes[0],
                    split=split,
                    dev_ratio=dev_ratio,
                    split_seed=seed,
                    limit=limit,
                    limit_explicit=limit_explicit,
                    prepare_only=True,
                    manifest_dir=eff_manifest_dir,
                    retention=eff_retention,
                    out_path=out,
                    manifest_modes=resolved_modes,
                    requested_ablation=abl_norm,
                    console=console,
                )
            except ValueError as exc:
                console.print(f"[bold red]{exc}[/bold red]")
                raise typer.Exit(code=2) from None
            return
        if abl_norm == "all":
            ablation_runs: dict[str, dict] = {}
            runs_by_mode: dict[str, CanonicalBenchRun] = {}
            cases_by_mode: dict[str, list[dict]] = {}
            for idx, m_name in enumerate(resolved_modes):
                captured_runs: list[CanonicalBenchRun] = []
                captured_cases: list[list[dict]] = []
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
                    ablation=m_name,
                    split=split,
                    dev_ratio=dev_ratio,
                    split_seed=seed,
                    limit=limit,
                    limit_explicit=limit_explicit,
                    manifest_dir=(eff_manifest_dir if idx == 0 else None),
                    retention=eff_retention,
                    out_path=out,
                    manifest_modes=resolved_modes,
                    requested_ablation=abl_norm,
                    checkpoint_path=checkpoint,
                    retry_failed=retry_failed,
                    console=console,
                    on_canonical_run=captured_runs.append,
                    on_ordered_case_records=captured_cases.append,
                )
                c_run = captured_runs[-1] if captured_runs else None
                if c_run is not None:
                    runs_by_mode[m_name] = c_run
                if captured_cases:
                    cases_by_mode[m_name] = captured_cases[-1]
                d3_summary, _ = _summarize_cli_run(c_run, m_res, eff_manifest_dir, m_name)
                if m_res is not None or d3_summary is not None:
                    ablation_runs[m_name] = {
                        "canonical_summary": (d3_summary.to_dict() if d3_summary is not None else None),
                        "metrics": (m_res.to_dict() if m_res is not None else None),
                        "details": d_res,
                        "legacy_compatibility": (d3_summary.legacy_compatibility if d3_summary is not None else None),
                    }
            comparisons = _build_all_comparisons(runs_by_mode, eff_manifest_dir, cases_by_mode)
            if out is not None:
                _write_redacted_out(
                    out,
                    {
                        "protocol_version": BENCH_SCORING_PROTOCOL_VERSION,
                        "ablation": ablation_runs,
                        "comparisons": comparisons,
                    },
                )
        else:
            captured_runs = []
            metrics, details = run_seed_benchmark(
                seed_dir=seed_dir,
                run_llm=llm_preference,
                model=model,
                judge_model=judge_model,
                escalate_model=escalate_model,
                provider=provider,
                judge_provider=judge_provider,
                base_url=base_url,
                samples=samples,
                flag_threshold=flag_sev,
                ablation=resolved_modes[0],
                split=split,
                dev_ratio=dev_ratio,
                split_seed=seed,
                limit=limit,
                limit_explicit=limit_explicit,
                manifest_dir=eff_manifest_dir,
                retention=eff_retention,
                out_path=out,
                requested_ablation=abl_norm,
                checkpoint_path=checkpoint,
                retry_failed=retry_failed,
                console=console,
                on_canonical_run=captured_runs.append,
            )
            if out is not None:
                _write_single_out(
                    out,
                    (captured_runs[-1] if captured_runs else None),
                    metrics,
                    details,
                    eff_manifest_dir,
                    resolved_modes[0],
                )
    elif dataset == "mixed":
        eff_manifest_dir = (
            manifest_dir
            if manifest_dir is not None
            else (
                default_manifest_dir("mixed", out_path=out, sample_path=sample_file)
                if (prepare_only or out is not None)
                else None
            )
        )
        if eff_manifest_dir is not None:
            try:
                preflight_manifest_targets(
                    eff_manifest_dir,
                    out_path=out,
                    source_paths=(sample_file,),
                    dataset_kind="mixed",
                )
            except ValueError as exc:
                console.print(f"[bold red]{exc}[/bold red]")
                raise typer.Exit(code=2) from None
        if prepare_only:
            try:
                run_mixed_benchmark(
                    sample_path=sample_file,
                    repo_dir=repo_dir,
                    workers=workers,
                    total_limit=limit,
                    seed=seed,
                    prepare_only=True,
                    model=model,
                    judge_model=judge_model,
                    escalate_model=escalate_model,
                    provider=provider,
                    judge_provider=judge_provider,
                    base_url=base_url,
                    samples=samples,
                    flag_threshold=flag_sev,
                    force_refresh=refresh,
                    ablation=resolved_modes[0],
                    run_llm=llm_preference,
                    split=split,
                    dev_ratio=dev_ratio,
                    limit_explicit=limit_explicit,
                    manifest_dir=eff_manifest_dir,
                    retention=eff_retention,
                    out_path=out,
                    manifest_modes=resolved_modes,
                    requested_ablation=abl_norm,
                    console=console,
                )
            except ValueError as exc:
                console.print(f"[bold red]{exc}[/bold red]")
                raise typer.Exit(code=2) from None
            return
        if abl_norm == "all":
            ablation_runs = {}
            runs_by_mode = {}
            cases_by_mode = {}
            for idx, m_name in enumerate(resolved_modes):
                captured_runs = []
                captured_cases = []
                m_res, d_res = run_mixed_benchmark(
                    sample_path=sample_file,
                    repo_dir=repo_dir,
                    workers=workers,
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
                    ablation=m_name,
                    run_llm=(m_name == "llm"),
                    split=split,
                    dev_ratio=dev_ratio,
                    limit_explicit=limit_explicit,
                    manifest_dir=(eff_manifest_dir if idx == 0 else None),
                    retention=eff_retention,
                    out_path=out,
                    manifest_modes=resolved_modes,
                    requested_ablation=abl_norm,
                    checkpoint_path=checkpoint,
                    retry_failed=retry_failed,
                    console=console,
                    on_canonical_run=captured_runs.append,
                    on_ordered_case_records=captured_cases.append,
                )
                c_run = captured_runs[-1] if captured_runs else None
                if c_run is not None:
                    runs_by_mode[m_name] = c_run
                if captured_cases:
                    cases_by_mode[m_name] = captured_cases[-1]
                d3_summary, _ = _summarize_cli_run(c_run, m_res, eff_manifest_dir, m_name)
                if m_res is not None or d3_summary is not None:
                    ablation_runs[m_name] = {
                        "canonical_summary": (d3_summary.to_dict() if d3_summary is not None else None),
                        "metrics": (m_res.to_dict() if m_res is not None else None),
                        "details": d_res,
                        "legacy_compatibility": (d3_summary.legacy_compatibility if d3_summary is not None else None),
                    }
            comparisons = _build_all_comparisons(runs_by_mode, eff_manifest_dir, cases_by_mode)
            if out is not None:
                _write_redacted_out(
                    out,
                    {
                        "protocol_version": BENCH_SCORING_PROTOCOL_VERSION,
                        "ablation": ablation_runs,
                        "comparisons": comparisons,
                    },
                )
        else:
            captured_runs = []
            metrics, details = run_mixed_benchmark(
                sample_path=sample_file,
                repo_dir=repo_dir,
                workers=workers,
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
                force_refresh=refresh,
                ablation=resolved_modes[0],
                run_llm=llm_preference,
                split=split,
                dev_ratio=dev_ratio,
                limit_explicit=limit_explicit,
                manifest_dir=eff_manifest_dir,
                retention=eff_retention,
                out_path=out,
                requested_ablation=abl_norm,
                checkpoint_path=checkpoint,
                retry_failed=retry_failed,
                console=console,
                on_canonical_run=captured_runs.append,
            )
            if out is not None:
                _write_single_out(
                    out,
                    (captured_runs[-1] if captured_runs else None),
                    metrics,
                    details,
                    eff_manifest_dir,
                    resolved_modes[0],
                )
    else:  # dataset == "leanreviewbench"
        lrb_repo = repo_dir if repo_dir is not None else Path(".lean-faith-cache/LeanReviewBench")
        eff_manifest_dir = (
            manifest_dir
            if manifest_dir is not None
            else (
                default_manifest_dir("leanreviewbench", out_path=out)
                if (prepare_only or out is not None)
                else None
            )
        )
        if eff_manifest_dir is not None:
            try:
                preflight_manifest_targets(
                    eff_manifest_dir,
                    out_path=out,
                    source_paths=(lrb_repo,),
                    dataset_kind="leanreviewbench",
                )
            except ValueError as exc:
                console.print(f"[bold red]{exc}[/bold red]")
                raise typer.Exit(code=2) from None
        if prepare_only:
            try:
                run_leanreviewbench_full(
                    repo_dir=lrb_repo,
                    model=model,
                    judge_model=judge_model,
                    escalate_model=escalate_model,
                    provider=provider,
                    judge_provider=judge_provider,
                    base_url=base_url,
                    samples=samples,
                    flag_threshold=flag_sev,
                    checkpoint_path=None,
                    workers=workers,
                    limit=eff_limit,
                    limit_explicit=limit_explicit,
                    ablation=resolved_modes[0],
                    run_llm=llm_preference,
                    split=split,
                    dev_ratio=dev_ratio,
                    split_seed=seed,
                    prepare_only=True,
                    manifest_dir=eff_manifest_dir,
                    retention=eff_retention,
                    out_path=out,
                    manifest_modes=resolved_modes,
                    requested_ablation=abl_norm,
                    console=console,
                )
            except ValueError as exc:
                console.print(f"[bold red]{exc}[/bold red]")
                raise typer.Exit(code=2) from None
            return
        if abl_norm == "all":
            ablation_runs = {}
            runs_by_mode = {}
            cases_by_mode = {}
            for idx, m_name in enumerate(resolved_modes):
                captured_runs = []
                captured_cases = []
                mode_ckpt = (
                    checkpoint.with_name(f"{checkpoint.stem}_{m_name}{checkpoint.suffix}")
                    if checkpoint is not None
                    else None
                )
                m_res, d_res = run_leanreviewbench_full(
                    repo_dir=lrb_repo,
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
                    limit=eff_limit,
                    limit_explicit=limit_explicit,
                    ablation=m_name,
                    run_llm=(m_name == "llm"),
                    split=split,
                    dev_ratio=dev_ratio,
                    split_seed=seed,
                    manifest_dir=(eff_manifest_dir if idx == 0 else None),
                    retention=eff_retention,
                    out_path=out,
                    manifest_modes=resolved_modes,
                    requested_ablation=abl_norm,
                    retry_failed=retry_failed,
                    console=console,
                    on_canonical_run=captured_runs.append,
                    on_ordered_case_records=captured_cases.append,
                )
                c_run = captured_runs[-1] if captured_runs else None
                if c_run is not None:
                    runs_by_mode[m_name] = c_run
                if captured_cases:
                    cases_by_mode[m_name] = captured_cases[-1]
                d3_summary, _ = _summarize_cli_run(c_run, m_res, eff_manifest_dir, m_name)
                if m_res is not None or d3_summary is not None:
                    ablation_runs[m_name] = {
                        "canonical_summary": (d3_summary.to_dict() if d3_summary is not None else None),
                        "metrics": (m_res.to_dict() if m_res is not None else None),
                        "details": d_res,
                        "legacy_compatibility": (d3_summary.legacy_compatibility if d3_summary is not None else None),
                    }
            comparisons = _build_all_comparisons(runs_by_mode, eff_manifest_dir, cases_by_mode)
            if out is not None:
                _write_redacted_out(
                    out,
                    {
                        "protocol_version": BENCH_SCORING_PROTOCOL_VERSION,
                        "ablation": ablation_runs,
                        "comparisons": comparisons,
                    },
                )
        else:
            captured_runs = []
            metrics, details = run_leanreviewbench_full(
                repo_dir=lrb_repo,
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
                limit=eff_limit,
                limit_explicit=limit_explicit,
                ablation=resolved_modes[0],
                run_llm=llm_preference,
                split=split,
                dev_ratio=dev_ratio,
                split_seed=seed,
                manifest_dir=eff_manifest_dir,
                retention=eff_retention,
                out_path=out,
                requested_ablation=abl_norm,
                retry_failed=retry_failed,
                console=console,
                on_canonical_run=captured_runs.append,
            )
            if out is not None:
                _write_single_out(
                    out,
                    (captured_runs[-1] if captured_runs else None),
                    metrics,
                    details,
                    eff_manifest_dir,
                    resolved_modes[0],
                )

@app.command()
def mcp(
    output_format: Annotated[
        str,
        typer.Option("--format", help="Default MCP JSON format: v1 (default compatibility projection) or v2 (Protocol 2.0)."),
    ] = "v1",
) -> None:
    """Start the read-only lean-faith MCP server (stdio) for Codex CLI / Claude Code."""
    from lean_faith.mcp_server import run_mcp_server

    try:
        fmt = parse_output_format(output_format)
    except ValueError as exc:
        console.print(f"[bold red]Invalid --format value:[/bold red] {exc}")
        raise typer.Exit(code=2) from None

    run_mcp_server(output_format=fmt)
