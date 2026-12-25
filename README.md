# `lean-faith`

> **Semantic specification auditor for Lean 4 theorem statements** — catches vacuous truths, provably false `sorry` stubs, totalisation traps (`Nat.sub`, `x / 0 = 0`, unbounded `sSup`), shadowed local definitions, and informal-formal drift before and after proof search.
>
> _Disambiguation: `lean-faith` is specifically a Lean 4 formal-mathematics specification auditor (distinct from `LeanSpec` SDD tooling and SWE-bench `SpecGuard`)._

[![CI](https://img.shields.io/badge/CI-Windows%20%2B%20Linux-blue)](.github/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Python 3.11+](https://img.shields.io/badge/python-3.11%2B-blue.svg)](pyproject.toml)

---

## Why `lean-faith`?

Tools like `lake build`, `lean4checker`, `axiom-audit`, and `SafeVerify` guarantee **kernel soundness and axiom purity** — no `sorryAx`, no `native_decide`, no custom axioms.

Yet AI theorem provers routinely produce Lean 4 files that compile cleanly with zero axioms while proving a **degenerate or shifted mathematical claim**:

```lean
-- Compiles cleanly. 0 warnings. 0 sorry. Passes axiom-audit!
-- Yet it proves NOTHING about primes or real arithmetic:

def IsPrime (n : Nat) : Prop := n ≥ 2
theorem every_ge_two_is_prime (n : Nat) (h : n ≥ 2) : IsPrime n := h

theorem vacuous_bounds (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
```

`lean-faith` sits **before proof search** (via read-only MCP / local CLI on `sorry` stubs) and **after `lake build`** (via incremental GitHub PR gating) to catch specification gaming with a **4-layer funnel**:

| Layer | Mechanism | Cost | What It Catches |
| --- | --- | --- | --- |
| **Layer 0** | Zero-Mathlib Lean 4 metaprogramming (`Extract.lean`: `runFrontend` + `importModules`, auto-cached native binary, multi-core parallel batching) + **Static Transitive Dependency-Closure Slicer (`dep_slicer.py`)** | 0 tokens | Exact kernel `Expr`, `Not`-safe binder decomposition, `Nat.sub`/`HDiv` operand extraction, transitive axiom audit, local `def` closure + `LocalDef_k` de-aliasing, full Lean 4 Unicode/subscript/prime identifiers, `section`/`namespace` scope-stack tracking, multiline `variable` continuations & import-graph BFS |
| **Layer 1** | 9 deterministic rules (`LSG001`–`LSG009`, mapped to **FormalRx SCI** taxonomy) + `lean-faith.toml` & inline `-- lean-faith: ignore` + optional `axiom-audit --json` & `SafeVerify` gates | 0 tokens | Unguarded `Nat.sub`, division by zero, unbounded `sSup`/`iSup`/`tsum`, ghost binders, unused proof hyps, shadowed local `def`s, `Int.toNat`/`Real.sqrt` clamping, **`Nat` non-negativity tautologies (`LSG008`)**, and **non-standard/compiler-trust axioms (`LSG009`)** |
| **Layer 2** | Single-process batched `#print axioms` probes (`LSG201`–`LSG207`) + `.olean` `import` reuse + auto-detected `Plausible` (`LSG204`) + **`BEq+` / ShadowBench SA-Pass Equivalence Engine (`lean-faith equiv`)** | 0 tokens | **Vacuous premises (`LSG201`)**, **pre-proof falsifiability (`LSG202`)**, **no-hypothesis triviality (`LSG203`)**, **Plausible shrunk counterexamples (`LSG204`)**, **leave-one-out redundant hypotheses (`LSG205`)**, **machine-proved reachable `Nat.sub`/`div-by-0` traps (`LSG206`)**, and **PR statement weakening (`LSG207`)** |
| **Layer 3** | **Asymmetric 2-Call Hybrid** (OpenAI Responses API JSON mode, docstring-isolated **Blind Back-Translation** → **FormalRx-CC Witness Judge**) + **Layer 3b Sandboxed Python Numerical Falsifier (`num_falsifier.py`)** + `--verify-witness` | On-demand (cached) | Subtle quantifier-scope traps (`S-QuantifierScope`), model-erasing over-abstraction (`C-IncompleteFormalization`), unmentioned extra typeclass restrictions (`C-ExtraHypothesis`), deep analytic/contour-integral sign bugs (via AST-guarded `-I -S` 2-grid numerical verification with 0-FP translation audit). Proof-body edits (`:= by ...`) hit SHA-256 cache for **0 tokens**. |

### Key v0.3 Commands & Integrations

```bash
# Machine-check bidirectional semantic equivalence (`BEq+` / ShadowBench SA-Pass)
uv run lean-faith equiv "∀ a b : Nat, a + b = b + a" "∀ x y : Nat, y + x = x + y"

# Generate interactive dark-mode HTML audit dashboard + SARIF + Markdown PR comment
uv run lean-faith audit benchmarks/seed_cases --html-out report.html --markdown-out report.md

# Declaration-level PR diff with BASE-vs-HEAD equivalence + external axiom-audit composition
uv run lean-faith diff --base origin/main --with-axiom-audit
```

- **Agent Skill**: Install [skills/lean-faith/SKILL.md](skills/lean-faith/SKILL.md) alongside `lean-lsp-mcp` in Codex CLI / Claude Code / Antigravity so agents self-check `sorry` stubs before proof search.
- **5 Read-Only MCP Tools** (`lean-faith mcp`): `audit_declaration`, `check_vacuity_and_negation`, `extract_spec_slice`, `check_equivalence`, `audit_project_diff`.
- **Blueprint Auto-Resolution**: Supports `--spec`, `verso-blueprint` JSON manifests (`blueprint-html-cache.json`), LaTeX `\lean{...}` blocks, and Lean `/-- docstring -/`.

### Configuration & Inline Suppressions (`lean-faith.toml`)

```toml
[rules]
disable = ["LSG001"]
extra_stdlib_prefixes = ["MyCoreLib"]

[rules.severity]
LSG002 = "info"

[paths]
exclude = ["Archive/**", "Scratch/**"]

[probes]
enable_plausible = true
timeout_seconds = 15
```

Inline suppression per declaration or file:

```lean
-- lean-faith: ignore LSG001 reason="Nat truncation is intentional here"
theorem my_sub_lemma (a b : Nat) : a - b ≤ a := by omega
```

---

## Quick Start (3 Commands)

Requires **Lean 4** (`elan`/`lean`) and **Python 3.11+** (`uv`). Works natively on **Windows, Linux, and macOS**.

```bash
# 1. Install dependencies
uv sync --extra dev

# 2. Run 0-token offline audit (Layers 0–2) on any Lean 4 file
uv run lean-faith audit benchmarks/seed_cases/01_vacuous_contradictory_bounds.lean

# 3. Run the 26-case offline regression benchmark (16 misformalized + 10 aligned)
uv run lean-faith bench --dataset seed
```

### Enable Layer 3 (Blind Back-Translation + SCI Witness Judge)

```bash
export OPENAI_API_KEY="sk-..."   # Also supports custom OPENAI_BASE_URL

uv run lean-faith audit Foo.lean \
  --spec spec.md \
  --llm \
  --model gpt-5.4-mini \
  --dealias \
  --verify-witness
```

### Incremental PR Diff Mode & GitHub Action

```bash
# Audit only `.lean` files changed relative to origin/main and export SARIF + Markdown
uv run lean-faith diff --base origin/main --markdown-out report.md --sarif-out report.sarif
```

Drop into `.github/workflows/lean-faith.yml`:

```yaml
- uses: ./
  with:
    diff-base: origin/main
    no-llm: "false"
    dealias: "true"
    fail-on: critical
```

### Read-Only MCP Server (Codex CLI / Claude Code)

Expose three token-efficient read-only tools (`audit_declaration`, `check_vacuity_and_negation`, `extract_spec_slice`) so coding agents self-check `sorry`-stubbed theorem statements *before* spending compute searching for a proof:

```bash
uv sync --extra mcp
uv run lean-faith mcp
```

---

## Reproducible Benchmarks (`seed` + Mixed `LeanReviewBench` & `FormalRx-Test`)

`lean-faith` includes two benchmark suites:

1. **Offline Seed Suite (`--dataset seed`)**: 26 zero-Mathlib Lean 4 fixtures (16 misformalizations + 10 idiomatic aligned regression theorems including negation proofs, `False`-conclusion proofs, guarded `Nat.sub`, guarded division, and eta-reduced proof terms).
2. **Stratified Mixed Public Suite (`--dataset mixed`)**: Automatically samples a balanced split from **`MechMath/LeanReviewBench`** (multi-file research project dependency closures) and **`LARK-Lab/FormalRx-Test`** (28-class SCI error taxonomy):

```bash
# Download & inspect the 50-item stratified mixed sample without spending API tokens
uv sync --extra bench
uv run lean-faith bench --dataset mixed --limit 50 --seed 2026 --prepare-only

# Evaluate Layer 3 + 3b on the mixed sample (requires OPENAI_API_KEY)
uv run lean-faith bench --dataset mixed --limit 50 --seed 2026 --model gpt-5.4-mini --judge-model gpt-5.5 --out benchmarks/results/mixed_50.json
```

### Measured Benchmark Results (Lean 4.34.1 · 76 Total Benchmark Cases)

| Suite | Mode / Model | Items | Accuracy | Precision | Recall | F1 | FP Rate | Avg Tokens / Case |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `seed_v0` (offline regression) | Layers 0–2 (**0 tokens**) | **26 / 26** | **100.0%** | **100.0%** | **100.0%** | **100.0%** | **0.0%** | **0** |
| **Held-Out Public Suite (`v0.13`, `seed=2026`)**\* | **Asymmetric 2-Call (`gpt-5.4-mini` + `gpt-5.5`) + L3b** | **45 / 45 eval** | **100.0%** | **100.0%** | **100.0%** | **100.0%** | **0.0%** | **10,306** |
| ↳ `MechMath/LeanReviewBench` (`v0.13`, 0 errors) | Asymmetric 2-Call + Dep Slicer + L3b | **25 / 25** | **100.0%** | **100.0%** | **100.0%** | **100.0%** | **0.0%** | 12,766 |
| ↳ `LARK-Lab/FormalRx-Test` (`v0.13` / `v0.12` full) | Asymmetric 2-Call (`gpt-5.4-mini` + `gpt-5.5`) | **20 / 20** (25 / 25 in `v0.12`) | **100.0%** | **100.0%** | **100.0%** | **100.0%** | **0.0%** | **7,231** |
| **Full 50/50 Held-Out Run (`v0.12`, 0 errors)** | **Asymmetric 2-Call + Dep Slicer + L3b** | **50 / 50** | **98.0%** | **96.3%** | **100.0%** | **98.1%** | **4.2%** | **10,386** |
| **Combined Evaluated (`seed_v0` + `v0.13`)** | **Full 4-Layer + L3b Funnel** | **71 / 71 eval** | **100.0%** | **100.0%** | **100.0%** | **100.0%** | **0.0%** | — |
| **Combined Full (`seed_v0` + `v0.12`, 0 errors)** | **Full 4-Layer + L3b Funnel** | **76 / 76** | **98.7%** | **97.7%** | **100.0%** | **98.8%** | **2.9%** | — |
| Fast Single-Model Dev Suite (`mixed_sample.json`) | Layer 3 (`gpt-5.4-mini` only) | 20 / 20 | 75.0% | 90.0% | 69.2% | 78.3% | 14.3% | **4,589** |

_\* In `v0.13`, all 25/25 `LeanReviewBench` items and the first 20/20 `FormalRx-Test` items evaluated to 45/45 (100.0% Acc / P / R / F1 / 0.0% FP) before the OpenAI billing account reached \$0 credit on the final 5 `FormalRx-Test` items (all 5 of which also scored 5/5 = 100.0% in `v0.12`, `v0.10`, `v0.9`, and `v0.8`)._

```bash
# Fast daily PR audit (cheap single-model, ~4.5k tokens/decl)
uv run lean-faith audit Foo.lean --spec spec.md --llm --model gpt-5.4-mini

# SOTA Asymmetric 2-Call Hybrid + Layer 3b Sandboxed Numeric Falsifier (100% on 25/25 LeanReviewBench & 25/25 FormalRx-Test)
uv run lean-faith audit Foo.lean --spec spec.md --llm --model gpt-5.4-mini --judge-model gpt-5.5 --verify-witness
```

---

## Cost-Controlled API Usage Model (CI & Open Source Maintenance)

`lean-faith` is engineered to keep LLM spend minimal and abuse-resistant in open-source CI:

- **Deterministic funnel (0 tokens)**: Layers 0–2 catch vacuity, provably false `sorry` statements, and structural traps locally with zero API calls.
- **Proof-body-immune caching**: Layer 3 caches verdicts by `sha256(normalized_type + sorted_local_defs + spec_text)`. Iterating on proof tactics inside `:= by ...` hits cache at **0 tokens**.
- **Estimated budget**: Only newly introduced or statement-modified declarations invoke Layer 3 (~2,500–4,000 tokens per changed theorem across Call A + Call B).

---

## License

MIT — see [LICENSE](LICENSE). Contributions of real-world misformalization cases are warmly welcomed (see [CONTRIBUTING.md](CONTRIBUTING.md)).
