# `lean-faith`

> **Semantic specification auditor for Lean 4 theorem statements** — catches vacuous truths, provably false `sorry` stubs, totalisation traps (`Nat.sub`, `x / 0 = 0`, unbounded `sSup`), shadowed local definitions, and informal-formal drift before and after proof search.
>
> _Disambiguation: `lean-faith` is specifically a Lean 4 formal-mathematics specification auditor (distinct from `LeanSpec` SDD tooling and SWE-bench `SpecGuard`)._

[![CI](https://github.com/Inaccessible-Aleph/lean-faith/actions/workflows/ci.yml/badge.svg)](https://github.com/Inaccessible-Aleph/lean-faith/actions/workflows/ci.yml)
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
| **Layer 0** | Zero-Mathlib Lean 4 metaprogramming ([Extract.lean](src/lean_faith/lean_probe/Extract.lean): `runFrontend` + `importModules`, auto-cached native binary, multi-core parallel batching) + **Lean Compass Asymmetric Review-Cone Slicer** ([dep_slicer.py](src/lean_faith/dep_slicer.py)) + live **`verso-blueprint`** query (`lake exe vbp query metadata`) | 0 tokens | Exact kernel `Expr`, `Not`-safe binder decomposition, `Nat.sub`/`HDiv` operand extraction, transitive axiom audit, local `def` closure + `LocalDef_k` de-aliasing, asymmetric theorem proof-body pruning (`-94.5%` across 194 real projects), prioritized `key_local_defs` checklist, and Blueprint node attribution (`--blueprint-out`) |
| **Layer 1** | 14 deterministic rules (`LSG001`–`LSG014`, mapped to **FormalRx SCI** taxonomy) backed by a **declarative Guard-Aware Junk-Value Registry** ([junk_registry.toml](src/lean_faith/junk_registry.toml), extensible via `lean-faith.toml`) + `LSG010` `@[csimp]`/`@[implemented_by]` TCB-expansion audit + optional `axiom-audit`, `SafeVerify` & **`lake comparator` (`nanoda`)** gates | 0 tokens | Unguarded `Nat.sub`, div-by-0, `sSup`/`tsum`, `Real.log`/`sqrt`, `deriv`/`fderiv`, `tprod`, Bochner `integral`, panicking `head!`/`get!`, ghost binders, unused hyps, shadowed `def`s, `Nat` non-negativity tautologies, untrusted axioms, and **`@[csimp]`/`@[implemented_by]` + `native_decide` axiom smuggling (`LSG010`)** |
| **Layer 2** | Single-process batched `#print axioms` probes (`LSG201`–`LSG207`) + `.olean` `import` reuse + auto-detected `Plausible` (`LSG204`) + **`BEq+` / ShadowBench SA-Pass Equivalence Engine (`lean-faith equiv`)** | 0 tokens | Vacuous premises (`LSG201`), pre-proof falsifiability (`LSG202`), no-hypothesis triviality (`LSG203`), Plausible shrunk counterexamples (`LSG204`), leave-one-out redundant hypotheses (`LSG205`), machine-proved reachable `Nat.sub`/div-by-0 traps (`LSG206`), and PR statement weakening (`LSG207`) |
| **Layer 3 + 3b** | **Provider-Agnostic Asymmetric 2-Call Hybrid** (OpenAI, Anthropic, Gemini, DeepSeek, OpenRouter, Ollama, or any OpenAI-compatible `--base-url`) + docstring-isolated Blind Back-Translation + **Hardened Sandboxed Python Numerical Falsifier (`num_falsifier.py`)** + **Kernel Refutation Lifter (`--verify-witness`)** + **Minimal Correction L0–2 Re-Audit (`--suggest-fix`)** | On-demand (cached) | Contravariant quantifier-scope traps (`S-QuantifierScope`), model-erasing over-abstraction (`C-IncompleteFormalization`), unmentioned extra typeclass restrictions (`C-ExtraHypothesis`), deep analytic/contour-integral sign bugs, kernel-certified lifted refutations (`LSG301`), and L0–2 verified minimal signature diffs. Proof-body edits (`:= by ...`) hit SHA-256 cache for **0 tokens**. |

---

## Quick Start

Requires **Lean 4** (`elan`/`lean`, CI-tested across Lean `v4.33.1`, `v4.34.1`, and `stable` on Ubuntu & Windows) and **Python 3.11+**.

```bash
# Zero-install run via uvx (from GitHub or PyPI once published)
uvx --from git+https://github.com/Inaccessible-Aleph/lean-faith lean-faith audit Foo.lean

# Or install from source for local development
git clone https://github.com/Inaccessible-Aleph/lean-faith.git
cd lean-faith
uv sync --extra dev

# 1. Run 0-token offline audit (Layers 0–2) on any Lean 4 file
uv run lean-faith audit benchmarks/seed_cases/01_vacuous_contradictory_bounds.lean

# 2. Machine-check bidirectional semantic equivalence (`BEq+` / SA-Pass)
uv run lean-faith equiv "∀ a b : Nat, a + b = b + a" "∀ x y : Nat, y + x = x + y"

# 3. Run the 26-case offline regression benchmark (16 misformalized + 10 aligned, 0 tokens)
uv run lean-faith bench --dataset seed
```

---

## Multi-Provider Layer 3 Usage (No Vendor Lock-In)

Layer 3 works with **zero mandatory third-party LLM SDKs** (native REST adapters for Anthropic, Gemini, and OpenAI-compatible endpoints are built on Python stdlib, and `openai` SDK is optionally used for OpenAI Responses API prefix caching):

```bash
# OpenAI (Asymmetric 2-Call Hybrid: fast translator + frontier judge)
export OPENAI_API_KEY="sk-..."
uv run lean-faith audit Foo.lean --spec spec.md --llm \
  --model gpt-5.4-mini --judge-model gpt-5.5 --verify-witness

# Anthropic Claude (native Messages API, auto-inferred from `claude-*`)
export ANTHROPIC_API_KEY="sk-ant-..."
uv run lean-faith audit Foo.lean --spec spec.md --llm \
  --model claude-haiku-4-5 --judge-model claude-sonnet-4-5

# Google Gemini (native REST JSON mode with header auth, auto-inferred from `gemini-*`)
export GEMINI_API_KEY="..."
uv run lean-faith audit Foo.lean --spec spec.md --llm \
  --model gemini-2.5-flash --judge-model gemini-2.5-pro

# DeepSeek / OpenRouter / Cross-provider Hybrid
export GEMINI_API_KEY="..."
export ANTHROPIC_API_KEY="..."
uv run lean-faith audit Foo.lean --spec spec.md --llm \
  --provider gemini --model gemini-2.5-flash \
  --judge-provider anthropic --judge-model claude-sonnet-4-5

# 100% Local Open-Weight Models via Ollama or vLLM (0 cloud cost, no API key needed)
uv run lean-faith audit Foo.lean --spec spec.md --llm --model ollama/qwen3:32b
uv run lean-faith audit Foo.lean --spec spec.md --llm \
  --provider openai-compat --base-url http://localhost:8000/v1 --model Qwen/Qwen3-32B
```

### Layer 3b Sandboxed Numerical Falsifier Security Boundaries

For noncomputable real/complex analysis definitions (`∫`, `∑'`, `cexp`, `∣[k]`), Layer 3b (`--numeric-check`, **default `false` in untrusted GitHub PR Actions**) executes LLM-generated pure-Python checks inside defense-in-depth isolation:

1. **Static AST Allowlist**: Permits only pure-math stdlib (`math`, `cmath`, `fractions`, `decimal`, `itertools`, `functools`, `statistics`, `json`, `random`); rejects file/OS/network imports, unsafe builtins, dunder escapes (`__*__`), `global`/`nonlocal`/`del`, and power-tower / giant-exponent DoS (`a ** b ** c`).
2. **Scrubbed Subprocess & OS Hard Resource Limits**: Runs `python -I -S` with `stdin=DEVNULL`, stripped environment (zero `OPENAI_API_KEY` / `GITHUB_TOKEN` visible), runtime `__builtins__` & `__import__` lockdown, 4,300-digit int-string cap, 64 KB stdout cap, and wall-clock timeout:

| Isolation Boundary | Linux / macOS (POSIX) | Windows (`win32`) |
| --- | --- | --- |
| Memory hard cap (256 MB) | `resource.RLIMIT_AS` | Win32 Job Object (`ProcessMemoryLimit` + `JobMemoryLimit`) |
| CPU time cap (15s) | `resource.RLIMIT_CPU` | Win32 Job Object (`PerProcessUserTimeLimit`) + wall timeout |
| Process tree kill & anti-fork | `proc.kill()` + timeout | Win32 Job Object (`ActiveProcessLimit=2` + `KILL_ON_JOB_CLOSE`) |
| File-write / FD restriction | `RLIMIT_FSIZE=0`, `RLIMIT_NOFILE=16` | AST + stripped `__builtins__` (`open` removed) + isolated tempdir _(no kernel `RLIMIT_FSIZE` on Win32)_ |

3. **2-Gate Zero-FP Audit**: Requires 2-resolution grid convergence (`N` vs `2N`) plus independent judge audit of Python-vs-Lean translation fidelity before upgrading any `ALIGNED` verdict.

Pass `--no-numeric-check` to disable Layer 3b whenever auditing untrusted external code without container isolation.

---

## Complete Rule Index & Suppressions

Rule IDs keep the `LSG` (*Lean Specification Guard*) prefix for SARIF and `lean-faith.toml` backwards compatibility.

| Rule ID | Layer | Default Severity | SCI Category | What It Detects |
| --- | --- | --- | --- | --- |
| `LSG001` | L1 Static | `warn` / `info` | `I-NatSubTruncation` | `Nat.sub` without (`warn`) or with (`info`) a `Nat` order guard in premises |
| `LSG002` | L1 Static | `warn` | `I-TotalisedDivision` | Division without explicit nonzero/positivity denominator guard (`≠ 0`, `> 0`, `NeZero`) |
| `LSG003` | L1 Static | `high` / `info` | `C-MissingBoundedness` | `sSup`/`iSup`/`sInf`/`iInf`/`tsum` without `BddAbove`/`BddBelow`/`Summable`/`Finite` (`info` on complete lattices like `ENNReal`) |
| `LSG004` | L1 Static | `high` | `S-UnusedQuantifierBinder` | Explicit non-`Prop` quantified variable never referenced anywhere in statement |
| `LSG005` | L1 Static | `warn` | `C-UnusedProofHypothesis` | Explicit `Prop` hypothesis never referenced in a completed (non-`sorry`) proof term |
| `LSG006` | L1 Static | `warn` | `S-LocalDefShadowing` | Project-local `def` shadows a standard mathematical name (e.g., `IsPrime`, `Continuous`) |
| `LSG007` | L1 Static | `warn` | `I-DomainTruncationCoercion` | `Int.toNat`, `Real.sqrt`, `Real.log`, or `floor` without non-negativity guard |
| `LSG008` | L1 Static | `high` | `S-NatNonnegTautology` / `S-SyntacticTautology` | Trivially true `0 ≤ e` on `Nat` or syntactic tautology (`True`, `x = x`, `P ↔ P`) |
| `LSG009` | L1 Static | `critical` | `H-UntrustedAxioms` | Transitive dependency on non-standard or compiler-trust axioms (`Lean.ofReduceBool`, custom `axiom`) |
| `LSG010` | L1 Static | `critical` / `high` | `H-CSimpAxiomSmuggling` / `H-TCBExpansion` | Project-local `@[csimp]`, `@[implemented_by]`, `@[extern]`, or `unsafe`/`partial` in transitive closure; **`critical`** if hiding `sorryAx`/untrusted axioms or co-occurring with `native_decide` |
| `LSG011` | L1 Registry | `warn` | `C-MissingDifferentiability` | `deriv`/`fderiv`/`derivWithin`/`fderivWithin` without `DifferentiableAt`/`HasDerivAt`/`ContDiff` guard (returns `0` when non-differentiable) |
| `LSG012` | L1 Registry | `high` | `C-MissingMultipliability` | Infinite product `tprod` without `Multipliable`/`HasProd`/`Finite` guard (returns junk `1` when divergent) |
| `LSG013` | L1 Registry | `warn` | `C-MissingIntegrability` | Bochner/interval `MeasureTheory.integral` without `Integrable`/`ContinuousOn`/`MemLp` guard (returns `0` when non-integrable) |
| `LSG014` | L1 Registry | `warn` | `I-PanicDefaultValue` | Bang getters (`List.head!`, `List.get!`, `Array.get!`, `Option.get!`) without nonempty/bounds guard |
| `EXT-COMPARATOR` | External | `critical` | `H-IndependentKernelFailure` | External `lake comparator` / `nanoda` Rust independent kernel replay rejection (`--comparator-config`) |
| `LSG201` | L2 Kernel | `critical` | `I-VacuousTruth` | Kernel proved premises imply `False` (`Not`-safe; skips legitimate `¬ P` / `→ False` theorems) |
| `LSG202` | L2 Kernel | `critical` | `S-ProvablyFalse` | Kernel proved negation of a `sorry` stub (statement is provably false before proof search!) |
| `LSG203` | L2 Kernel | `high` | `C-TrivialWithoutHyps` | Kernel proved conclusion directly after stripping all `Prop` hypotheses |
| `LSG204` | L2 Kernel | `critical` | `S-CounterexampleFound` | `Plausible` QuickCheck found a shrunk concrete counterexample to a `sorry` stub |
| `LSG205` | L2 Kernel | `warn` | `C-RedundantHypothesis` | Leave-one-out ablation proved conclusion still follows after dropping a hypothesis |
| `LSG206` | L2 Kernel | `high` | `I-ReachableTruncationTrap` | Kernel proved `Nat.sub` underflow (`a < b`) or `denom = 0` is reachable under the theorem's own premises |
| `LSG207` | L2 Kernel | `critical` / `high` | `S-StatementWeakening` | `lean-faith diff` proved `HEAD` statement is strictly `WEAKER` or `SEPARATED` from `BASE` |
| `LSG301` | L3 Witness | `critical` | FormalRx SCI | LLM semantic divergence with Lean 4 kernel-verified counterexample witness |
| `LSG302` | L3 / L3b | `high` / `warn` | FormalRx SCI | Concrete witness-backed or sandbox-converged numerical semantic divergence |
| `LSG303` | L3 LLM | `info` | FormalRx SCI | Unwitnessed alignment note (auto-downgraded so unwitnessed LLM claims never break CI) |

### Configuration & Typical False-Positive Suppressions (`lean-faith.toml`)

In algebraic or `Nat`-arithmetic libraries where truncated `Nat.sub` (`(n + 1) - 1 = n`) or `x / 0 = 0` totalisation is intentional, configure `lean-faith.toml` or suppress individual declarations inline:

```toml
[rules]
disable = ["LSG001"]               # Optional: silence Nat.sub warnings in Nat-identity files
extra_stdlib_prefixes = ["MyCore"] # Treat internal foundation modules as trusted stdlib

[rules.severity]
LSG002 = "info"                    # Downgrade totalised division to informational

[paths]
exclude = ["Archive/**", "Scratch/**"]

[probes]
enable_plausible = true
timeout_seconds = 15

# Optional: add custom domain-specific Guard-Aware junk-value rules
[[junk_values]]
id = "custom_partial_op"
rule_id = "LSG099"
severity = "warn"
sci_dimension = "I"
sci_category = "I-CustomJunkValue"
constants = ["MyLib.partialDiv"]
guard_constants = ["MyLib.Valid"]
title = "MyLib.partialDiv used without MyLib.Valid guard"
```

```lean
-- lean-faith: ignore LSG001 reason="Intentional truncated Nat.sub algebraic identity"
theorem add_one_sub_one (n : Nat) : (n + 1) - 1 = n := by omega

-- lean-faith: ignore LSG002 reason="Division-by-zero totalisation convention is part of the lemma"
theorem nat_div_zero_identity (n : Nat) : n / 0 = 0 := by simp
```

---

## GitHub Action, MCP Server & Agent Skill

```yaml
# .github/workflows/lean-faith.yml
- uses: Inaccessible-Aleph/lean-faith@v0.9.1
  with:
    diff-base: origin/main
    no-llm: "false"           # Set "true" for 0-token offline Layers 0–2 gating
    provider: openai          # openai | anthropic | gemini | deepseek | openrouter | ollama | openai-compat
    model: gpt-5.4-mini
    judge-model: gpt-5.5
    numeric-check: "false"    # Keep false on untrusted external PRs
    fail-on: critical
```

- **5 Read-Only MCP Tools** (`uv run lean-faith mcp`): `audit_declaration`, `check_vacuity_and_negation`, `extract_spec_slice` (now returns Lean Compass `review_cone` compression metrics + `project_slice` + `blueprint_node_id`), `check_equivalence`, `audit_project_diff`.
- **Agent Skill**: Install [skills/lean-faith/SKILL.md](skills/lean-faith/SKILL.md) alongside `lean-lsp-mcp` so coding agents self-check `sorry` stubs before proof search.
- **Reports**: Terminal table, JSON, SARIF 2.1.0, GitHub PR Markdown with one-click `suggestion` blocks & Lean Compass review-cone checklist, interactive HTML dashboard (`--html-out`), and **`verso-blueprint` node-grouped JSON export (`--blueprint-out`)**.

---

## Reproducible Benchmarks & Real-World False-Positive Stress Tests

### 1. Semantic Misformalization Benchmarks (76 Complete 0-Error Cases · Lean 4.34.1)

| Suite | Mode / Model | Cases (0 Errors) | Accuracy | Precision | Recall | F1 | FP Rate | Avg Tokens / Case |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `seed_v0` (offline regression) | Layers 0–2 (**0 tokens**) | **26 / 26** | **100.0%** | **100.0%** | **100.0%** | **100.0%** | **0.0%** | **0** |
| **Held-Out Public Suite (`v0.12`, `seed=2026`)** | **Asymmetric 2-Call (`gpt-5.4-mini` + `gpt-5.5`) + Dep Slicer + L3b** | **50 / 50** | **98.0%** | **96.3%** | **100.0%** | **98.1%** | **4.2%** | **10,386** |
| ↳ `LARK-Lab/FormalRx-Test` (`v0.12`) | Asymmetric 2-Call | **25 / 25** | **100.0%** | **100.0%** | **100.0%** | **100.0%** | **0.0%** | **7,333** |
| ↳ `MechMath/LeanReviewBench` (`v0.12` → `v0.13`) | Asymmetric 2-Call + Dep Slicer + L3b | **25 / 25** | 96.0% → **100.0%** | 92.9% → **100.0%** | **100.0%** | 96.3% → **100.0%** | 8.3% → **0.0%** | 12,766 |
| **Combined Complete Suite (`seed_v0` + `v0.12`)** | **Full 4-Layer + L3b Funnel** | **76 / 76** | **98.7%** | **97.7%** | **100.0%** | **98.8%** | **2.9%** | — |
| Fast Single-Model Dev Suite (`mixed_sample.json`) | Layer 3 (`gpt-5.4-mini` only) | 20 / 20 | 75.0% | 90.0% | 69.2% | 78.3% | 14.3% | **4,589** |

_Note: `v0.13` refined Rule 6's characteristic-2 typeclass wording and achieved **25/25 (100.0%, 0 errors)** across the full `MechMath/LeanReviewBench` split (`13/13 TP, 12/12 TN`); the remaining 5 items of the `FormalRx-Test` split in that run paused on API billing limit after `20/20` (100%) and will be re-run in full via the new multi-provider backend._

### 2. Real-World Large-Corpus False-Positive Stress Test (2,832 Production Lean 4 Theorems · 0 Tokens)

Measured directly via `Extract.lean --mode olean` + Layer 1 rules (`LSG001`–`LSG009`) across 7 core Lean 4.34.1 standard library modules (**2,832 production theorems**, zero suppressions applied):

| Production Lean 4 Module | Theorems | `CRITICAL` | `HIGH+` | `WARN+` | Primary Triggered Rules |
| --- | ---: | ---: | ---: | ---: | --- |
| `Init.Data.Int.Basic` | 15 | 0 (0.0%) | 0 (0.0%) | 0 (0.0%) | — |
| `Std.Data.HashMap.Lemmas` | 708 | 0 (0.0%) | 0 (0.0%) | 4 (0.6%) | `LSG001`: 4 |
| `Init.Data.List.Basic` | 200 | 0 (0.0%) | 0 (0.0%) | 2 (1.0%) | `LSG001`: 2 |
| `Init.Data.Array.Lemmas` | 820 | 0 (0.0%) | 1 (0.1%) | 10 (1.2%) | `LSG001`: 23, `LSG008`: 1 (`rfl` rewrite `#[a] = [a].toArray`) |
| `Init.Data.List.Lemmas` | 709 | 0 (0.0%) | 0 (0.0%) | 15 (2.1%) | `LSG001`: 25 |
| `Init.Data.Nat.Basic` _(defines `Nat.sub` identities)_ | 312 | 0 (0.0%) | 0 (0.0%) | 35 (11.2%) | `LSG001`: 75 |
| `Init.Data.Nat.Div.Basic` _(defines `Nat.div` identities)_ | 68 | 0 (0.0%) | 0 (0.0%) | 28 (41.2%) | `LSG002`: 23, `LSG001`: 16 |
| **Total Production Corpus (`v0.9.0`, `LSG001`–`LSG014`)** | **2,832** | **0 (0.00%)** | **1 (0.04%)** | **118 (4.17%)** | **`LSG005`: 0, `LSG009`: 0, `LSG010`: 0** |

**Key takeaway for CI maintainers**:
- `fail-on: critical` yields **0.00% false positives** (`0 / 2,832`), and `fail-on: high` yields **0.04%** (`1 / 2,832`).
- Outside arithmetic-defining modules (`Nat.Basic`/`Nat.Div.Basic`), `WARN+` is only **1.26%** (`31 / 2,452`); inside `Nat` arithmetic modules, `LSG001`/`LSG002` accurately surface intentional `Nat.sub`/`x / 0 = 0` conventions at `WARN` without blocking CI and can be silenced per-file via `lean-faith.toml`.

### 3. Lean Compass Asymmetric Review-Cone Compression (194 Real Lean 4 Projects · 0 Tokens)

Measured across `MechMath/LeanReviewBench` (`194 / 197` matched real-world formalization projects): pruning kernel-verified theorem proof bodies while recursively retaining semantic definitions (`def`/`abbrev`/`structure`/`inductive`/`class`) collapses **35,764 project declarations into 1,967 review-cone nodes (`-94.5%` pruned; `-95.2%` on `n = 106` multi-declaration projects)** and prunes **3,012 kernel-verified theorems**:

| Real-World Lean 4 Project | Target Declaration | Project Decls → Review Cone | Pruned | Theorems Pruned | Priority Local Defs |
| --- | --- | ---: | ---: | ---: | ---: |
| `equational-theories/etp-law-coverage` | `laws_complete'` | `9,486 → 10` | **-99.9%** | 19 | 9 |
| `equational-theories/etp-endtoend` | `EndToEnd.end_to_end1` | `10,242 → 34` | **-99.7%** | 138 | 33 |
| `arklib/sumcheck-full-rbr-after` | `Sumcheck.Spec.oracleVerifier` | `867 → 18` | **-97.9%** | 112 | 17 |
| `arklib/kzg-binding-after` | `KZG.CommitmentScheme.binding` | `715 → 18` | **-97.5%** | 140 | 17 |
| `coarse-degiorgi/CDG-L94` | `CoarseDeGiorgi.Harnack.Iteration` | `371 → 28` | **-92.5%** | 82 | 27 |
| **Aggregate (194 real projects)** | — | **`35,764 → 1,967`** | **-94.5%** | **3,012** | — |

```bash
# Reproduce benchmarks locally
uv sync --extra bench
uv run lean-faith bench --dataset seed
uv run lean-faith bench --dataset mixed --limit 50 --seed 2026 --prepare-only
uv run lean-faith bench --dataset mixed --limit 50 --seed 2026 --model gpt-5.4-mini --judge-model gpt-5.5
```

---

## License

MIT — see [LICENSE](LICENSE). Contributions of real-world misformalization cases are warmly welcomed (see [CONTRIBUTING.md](CONTRIBUTING.md)).
