# Contributing to `lean-faith`

Thank you for helping make Lean 4 specifications and AI-assisted formalizations more faithful!

## High-Impact Contributions

1. **Real Misformalization Cases**: Did an LLM (or human) write a Lean 4 theorem that passed `lake build` and `axiom-audit` yet silently proved a vacuous or shifted claim? Add a minimal, zero-Mathlib reproduction under `benchmarks/seed_cases/` or submit it via the *Misformalization Case* issue template.
2. **Low-False-Positive Static Rules & Probes**: Every rule in `src/lean_faith/static_rules.py` must come with both true-positive fixtures and true-negative (aligned) regression fixtures so we never regress on false positives.
3. **Toolchain Compatibility**: `src/lean_faith/lean_probe/Extract.lean` intentionally uses core `Lean` APIs only (no Mathlib dependency). Keep changes compatible across Lean 4 releases.

## Local Development Setup

```bash
uv sync --extra dev
uv run pytest -m "not slow"  # local iteration
uv run pytest -m slow        # integration and other long-running checks
uv run pytest
uv run ruff check src tests benchmarks
```

The default command and the main CI matrix run both groups. Mark new expensive
tests with `@pytest.mark.slow`. This includes tests that start Lean, build a
project, or exercise a live MCP server. Use `--durations=20` to spot regressions.

The manual **Real Lake comparator** workflow runs on Ubuntu with bubblewrap and Lean
`4.37.0-rc1`. It requires five real outcomes with no skips. To reproduce locally
on a supported sandbox host, run `uv run pytest tests/test_comparator_gate.py -m external -ra`
with that toolchain. Linux requires an unprivileged account and working bubblewrap.
Windows exercises the startup failure path. A failed build or startup must never
be counted as a rejected proof.

## Pull Request Checklist

- [ ] Tests pass on both Windows and Linux (`uv run pytest`).
- [ ] Static rules include aligned negative tests (zero false positives on idiomatic Lean 4).
- [ ] Lean probe scripts stay within 100-character lines and avoid Mathlib imports.
- [ ] CLI help and README stay synchronized with any flag changes.
