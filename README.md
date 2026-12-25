<!-- mcp-name: io.github.Inaccessible-Aleph/lean-faith -->

# `lean-faith`

> **Semantic specification auditor for Lean 4 theorem statements** — catches vacuous truths, provably false `sorry` stubs, totalisation traps (`Nat.sub`, `x / 0 = 0`, unbounded `sSup`, unguarded `deriv`/`∫`/`Real.log`), `@[csimp]` axiom smuggling, shadowed local definitions, and informal-formal drift before and after proof search.
>
> _Disambiguation: `lean-faith` is specifically a Lean 4 formal-mathematics specification auditor (distinct from `LeanSpec` SDD tooling and SWE-bench `SpecGuard`)._

[![CI](https://github.com/Inaccessible-Aleph/lean-faith/actions/workflows/ci.yml/badge.svg)](https://github.com/Inaccessible-Aleph/lean-faith/actions/workflows/ci.yml)
[![PyPI](https://img.shields.io/pypi/v/lean-faith.svg)](https://pypi.org/project/lean-faith/)
[![Release](https://img.shields.io/github/v/release/Inaccessible-Aleph/lean-faith)](https://github.com/Inaccessible-Aleph/lean-faith/releases)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/LICENSE)
[![Python 3.11+](https://img.shields.io/badge/python-3.11%2B-blue.svg)](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/pyproject.toml)

---

## See It in 10 Seconds (0 Warnings in Lean · 0 LLM Tokens)

Tools like `lake build`, `lean4checker`, `axiom-audit`, and `SafeVerify` guarantee **kernel soundness and axiom purity**, yet these declarations compile cleanly with zero warnings while proving degenerate or false claims:

```lean
-- demo.lean — Compiles with 0 warnings. Passes axiom-audit!
def IsPrime (n : Nat) : Prop := n ≥ 2
theorem every_ge_two_is_prime (n : Nat) (h : n ≥ 2) : IsPrime n := h
theorem vacuous_bounds (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 42 := by omega
theorem nat_sub_underflow (a b : Nat) : a - b + b = a := sorry
```

```text
$ uvx lean-faith audit demo.lean
┌─────────────────────────────────────────────────────────────────────────────┐
│ lean-faith v1.1.2 | Target: demo.lean | Declarations: 3 | Tokens: 0         │
└─────────────────────────────────────────────────────────────────────────────┘
┌───────────────────────┬────────────┬──────────┬─────────────────────────────┐
│ Declaration           │ Stage      │ Risk     │ Findings / Verdict          │
├───────────────────────┼────────────┼──────────┼─────────────────────────────┤
│ every_ge_two_is_prime │ post-proof │ WARN     │ LSG006 Local definition     │
│                       │            │          │ shadows standard `IsPrime`  │
│ nat_sub_underflow     │ pre-proof  │ CRITICAL │ LSG001 Unguarded `a - b`    │
│                       │            │          │ LSG202 [KERNEL] False stub  │
│                       │            │          │ LSG206 [KERNEL] `a < b`     │
│ vacuous_bounds        │ post-proof │ CRITICAL │ LSG201 [KERNEL] Vacuous:    │
│                       │            │          │ hypotheses derive False     │
└───────────────────────┴────────────┴──────────┴─────────────────────────────┘
```

---

## 4-Layer Audit Funnel

`lean-faith` sits **before proof search** (via read-only MCP / local CLI on `sorry` stubs) and **after `lake build`** (via incremental GitHub PR gating):

| Layer | Mechanism | Cost | What It Catches |
| --- | --- | --- | --- |
| **Layer 0** | Zero-Mathlib Lean 4 metaprogramming ([Extract.lean](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/src/lean_faith/lean_probe/Extract.lean): `runFrontend` + `importModules`, auto-cached native binary, multi-core parallel batching) + **Lean Compass Asymmetric Review-Cone Slicer** ([dep_slicer.py](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/src/lean_faith/dep_slicer.py)) + live **`verso-blueprint`** query (`lake exe vbp query metadata`) | 0 tokens | Exact kernel `Expr`, `Not`-safe binder decomposition, `Nat.sub`/`HDiv` operand extraction, transitive axiom audit, local `def` closure + `LocalDef_k` de-aliasing, asymmetric theorem proof-body pruning (`-94.5%` across 194 real projects), prioritized `key_local_defs` checklist, and Blueprint node attribution (`--blueprint-out`) |
| **Layer 1** | 15 deterministic rules (`LSG001`–`LSG015`, mapped to **FormalRx SCI** taxonomy) backed by a **declarative Guard-Aware Junk-Value Registry** ([junk_registry.toml](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/src/lean_faith/junk_registry.toml), calibrated across 15,193 real Mathlib 4 theorems & extensible via `lean-faith.toml`) + **native Lean 4 IDE Linter** ([LeanFaithLinter.lean](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/lean/LeanFaithLinter.lean)) + `LSG010` `@[csimp]`/`@[implemented_by]` TCB-expansion audit + optional `axiom-audit`, `SafeVerify` & **`lake comparator` (`nanoda`)** gates | 0 tokens | Unguarded `Nat.sub`, div-by-0, `sSup`/`tsum`, `Real.log`/`sqrt`, `deriv`/`fderiv`, `tprod`, Bochner `integral`, panicking `head!`/`get!`, `formal-conjectures` `sInf ∅ = 0` & misplaced `answer(...)` (`LSG015`), ghost binders, unused hyps, shadowed `def`s, untrusted axioms, and **`@[csimp]`/`@[implemented_by]` + `native_decide` axiom smuggling (`LSG010`)** |
| **Layer 2** | Single-process batched `#print axioms` probes (`LSG201`–`LSG207`) + `.olean` `import` reuse + auto-detected `Plausible` (`LSG204`) + **`BEq+` & ShadowBench `SA-Pass` / `SA-Pass_soft` Engine (`lean-faith equiv --shadow`, `lean-faith shadow-gen`)** | 0 tokens | Vacuous premises (`LSG201`), pre-proof falsifiability (`LSG202`), no-hypothesis triviality (`LSG203`), Plausible shrunk counterexamples (`LSG204`), leave-one-out redundant hypotheses (`LSG205`), machine-proved reachable `Nat.sub`/div-by-0 traps (`LSG206`), PR statement weakening (`LSG207`), and continuous `SA-Pass_soft ∈ [0, 1]` shadow completeness |
| **Layer 3 + 3b** | **Provider-Agnostic Asymmetric 2-Call Hybrid** (OpenAI, DeepSeek, Anthropic, Gemini, OpenRouter, Ollama, `--base-url`) + **Multi-Root Joint Audit (`--roots`)** + **`FaithAlign` 3-State Abstention (`UNDECIDABLE` / `LSG304`)** + **Hardened Sandboxed Python Numerical Falsifier (`num_falsifier.py`)** + **Kernel Refutation Lifter (`--verify-witness`)** + **Minimal Correction L0–2 Re-Audit (`--suggest-fix`)** | On-demand (cached) | Contravariant quantifier-scope traps (`S-QuantifierScope`), model-erasing over-abstraction (`C-IncompleteFormalization`), unmentioned extra typeclass restrictions (`C-ExtraHypothesis`), context-gap abstention with exact `missing_context` retrieval targets (`LSG304`), deep analytic sign bugs, kernel-certified lifted refutations (`LSG301`), and L0–2 verified minimal signature diffs. |
| **Coverage** | **`LeanTrail`-Inspired 5-State Paper/Blueprint Coverage Engine (`lean-faith coverage`)** | 0 tokens (optional `--llm`) | Maps every theorem/lemma/definition in a LaTeX paper or Verso Blueprint to `Formalized` / `Partial` / `Statement only` / `Blueprint only` / `Missing` + TCB/axiom taint (`LSG009`/`LSG010`), and exports a dependency-ordered **AI Agent Task Queue** (`--export-tasks tasks.json`). |

---

## Quick Start

Requires **Lean 4** (`elan`/`lean`, CI-tested across Lean `v4.33.1`, `v4.34.1`, and `stable` on Ubuntu & Windows) and **Python 3.11+**.

```bash
# Zero-install run via uvx (recommended)
uvx lean-faith audit Foo.lean

# Or install via pip / uv
pip install lean-faith          # core offline Layers 0–2 + native REST Layer 3
pip install "lean-faith[all]"   # adds OpenAI SDK, MCP server, and benchmark extras

# 1. Run 0-token offline audit (Layers 0–2), multi-root joint audit, or Blueprint export
lean-faith audit Foo.lean --blueprint-out bp.json
lean-faith audit MyProject.lean --roots MainThm,HelperPred --spec paper.tex --llm

# 2. Machine-check equivalence (`BEq+`), ShadowBench `SA-Pass` / `SA-Pass_soft`, or generate verified shadows
lean-faith equiv "∀ a b : Nat, a + b = b + a" "∀ x y : Nat, y + x = x + y"
lean-faith equiv "∀ n : Nat, n = 0 ↔ n + n = 0" \
  --shadow "∀ x : Nat, x = 0 → x + x = 0" \
  --shadow "∀ y : Nat, y + y = 0 → y = 0"
lean-faith shadow-gen "∀ n : Nat, n = 0 ↔ n + n = 0" --provider deepseek --model deepseek-chat

# 3. Paper/Blueprint 5-state coverage matrix (`LeanTrail`) + dependency-ordered Agent Task Queue
lean-faith coverage ./my-lean-repo --paper paper.tex --export-tasks tasks.json

# 4. Run the 26-case offline regression benchmark from a git checkout (0 tokens)
uv run lean-faith bench --dataset seed
```

### Native Lean 4 IDE Linter (Live VS Code Infoview Squiggles)

Require `LeanFaithLinter` directly via Lake (zero Mathlib dependency):

```toml
# lakefile.toml
[[require]]
name = "LeanFaithLinter"
git = "https://github.com/Inaccessible-Aleph/lean-faith"
rev = "v1.1.2"
subDir = "lean"
```

Then add `import LeanFaithLinter` to get instant zero-token Infoview warnings (`LSG001`/`002`/`003`/`007`/`011`/`012`/`014`) as you type (toggle with `set_option linter.leanFaith false`). Or copy [lean/LeanFaithLinter.lean](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/lean/LeanFaithLinter.lean) directly.

---

## Agent & MCP Setup (Claude Code / Codex CLI / Antigravity)

`lean-faith mcp` exposes **6 strictly read-only, token-minimal tools** (`audit_declaration`, `check_vacuity_and_negation`, `extract_spec_slice`, `check_equivalence`, `audit_project_diff`, `audit_paper_coverage`) and ships with an Official MCP Registry manifest ([server.json](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/server.json), `io.github.Inaccessible-Aleph/lean-faith`).

### Claude Code

```bash
claude mcp add lean-faith -- uvx lean-faith mcp
```

### Codex CLI (`~/.codex/config.toml`)

```toml
[mcp_servers.lean-faith]
command = "uvx"
args = ["lean-faith", "mcp"]
```

### Antigravity (`mcp_config.json`)

```json
{
  "mcpServers": {
    "lean-faith": {
      "command": "uvx",
      "args": ["lean-faith", "mcp"]
    }
  }
}
```

Pair with [skills/lean-faith/SKILL.md](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/skills/lean-faith/SKILL.md) alongside `lean-lsp-mcp` so coding agents self-check `sorry` stubs before proof search.

---

## Multi-Provider Layer 3 Usage (No Vendor Lock-In)

Layer 3 works with **zero mandatory third-party LLM SDKs** (native REST adapters for DeepSeek, Anthropic, Gemini, and OpenAI-compatible endpoints are built on Python stdlib, with `.env` fallback and optional `openai` SDK prefix caching):

```bash
# DeepSeek (Asymmetric 2-Call Hybrid: deepseek-chat translator + deepseek-reasoner judge)
export DEEPSEEK_API_KEY="sk-..."
uv run lean-faith audit Foo.lean --spec spec.md --llm \
  --provider deepseek --model deepseek-chat --judge-model deepseek-reasoner --suggest-fix

# OpenAI (fast translator + frontier judge + kernel witness lifter)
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

# Cross-provider Hybrid or 100% Local Open-Weight Models (Ollama / vLLM, 0 cloud cost)
uv run lean-faith audit Foo.lean --spec spec.md --llm --model ollama/qwen3:32b
uv run lean-faith audit Foo.lean --spec spec.md --llm \
  --provider openai-compat --base-url http://localhost:8000/v1 --model Qwen/Qwen3-32B
```

### Layer 3b Sandboxed Numerical Falsifier Security Boundaries

For noncomputable real/complex analysis definitions (`∫`, `∑'`, `cexp`, `∣[k]`), Layer 3b (`--numeric-check`, **default `false` in untrusted GitHub PR Actions**) executes LLM-generated pure-Python checks inside defense-in-depth isolation:

1. **Static AST Allowlist**: Permits only pure-math stdlib (`math`, `cmath`, `fractions`, `decimal`, `itertools`, `functools`, `statistics`, `json`, `random`); rejects file/OS/network imports, unsafe builtins, dunder escapes (`__*__`), `global`/`nonlocal`/`del`, and power-tower / giant-exponent DoS (`a ** b ** c`).
2. **Scrubbed Subprocess & OS Hard Resource Limits**: Runs `python -I -S` with `stdin=DEVNULL`, stripped environment (zero API keys / `GITHUB_TOKEN` visible), runtime `__builtins__` & `__import__` lockdown, 4,300-digit int-string cap, 64 KB stdout cap, and wall-clock timeout:

| Isolation Boundary | Linux / macOS (POSIX) | Windows (`win32`) |
| --- | --- | --- |
| Memory hard cap (256 MB) | `resource.RLIMIT_AS` | Win32 Job Object (`ProcessMemoryLimit` + `JobMemoryLimit`) |
| CPU time cap (15s) | `resource.RLIMIT_CPU` | Win32 Job Object (`PerProcessUserTimeLimit`) + wall timeout |
| Process tree kill & anti-fork | `proc.kill()` + timeout | Win32 Job Object (`ActiveProcessLimit=2` + `KILL_ON_JOB_CLOSE`) |
| File-write / FD restriction | `RLIMIT_FSIZE=0`, `RLIMIT_NOFILE=16` | AST + stripped `__builtins__` (`open` removed) + isolated tempdir _(no kernel `RLIMIT_FSIZE` on Win32)_ |

3. **2-Gate Zero-FP Audit**: Requires 2-resolution grid convergence (`N` vs `2N`) plus independent judge audit of Python-vs-Lean translation fidelity before upgrading any `ALIGNED` verdict.

---

## Complete Rule Index & Suppressions

Rule IDs keep the `LSG` (*Lean Specification Guard*) prefix for SARIF and `lean-faith.toml` backwards compatibility.

| Rule ID | Layer | Default Severity | SCI Category | What It Detects |
| --- | --- | --- | --- | --- |
| `LSG001` | L1 Static | `warn` / `info` | `I-NatSubTruncation` | `Nat.sub` without (`warn`) or with (`info`) a `Nat` order guard in premises |
| `LSG002` | L1 Static | `warn` | `I-TotalisedDivision` | Division without explicit nonzero/positivity denominator guard (`≠ 0`, `> 0`, `NeZero`) |
| `LSG003` | L1 Registry | `high` / `info` | `C-MissingBoundedness` | `sSup`/`iSup`/`sInf`/`iInf`/`tsum` without `BddAbove`/`BddBelow`/`Summable`/`Finite` (`info` on complete lattices like `ENNReal`) |
| `LSG004` | L1 Static | `high` | `S-UnusedQuantifierBinder` | Explicit non-`Prop` quantified variable never referenced anywhere in statement |
| `LSG005` | L1 Static | `warn` | `C-UnusedProofHypothesis` | Explicit `Prop` hypothesis never referenced in a completed (non-`sorry`) proof term |
| `LSG006` | L1 Static | `warn` | `S-LocalDefShadowing` | Project-local `def` shadows a standard mathematical name (e.g., `IsPrime`, `Continuous`) |
| `LSG007` | L1 Registry | `warn` | `I-DomainTruncationCoercion` | `Int.toNat`, `Real.sqrt`, `Real.log`, or `floor` without sign/positivity/`atTop`/`PNat` guard |
| `LSG008` | L1 Static | `high` | `S-NatNonnegTautology` / `S-SyntacticTautology` | Trivially true `0 ≤ e` on `Nat` or syntactic tautology (`True`, `x = x`, `P ↔ P`) |
| `LSG009` | L1 Static | `critical` | `H-UntrustedAxioms` | Transitive dependency on non-standard or compiler-trust axioms (`Lean.ofReduceBool`, custom `axiom`) |
| `LSG010` | L1 Static | `critical` / `high` | `H-CSimpAxiomSmuggling` / `H-TCBExpansion` | Project-local `@[csimp]`, `@[implemented_by]`, `@[extern]`, or `unsafe`/`partial` in transitive closure; **`critical`** if hiding `sorryAx`/untrusted axioms or co-occurring with `native_decide` |
| `LSG011` | L1 Registry | `warn` | `C-MissingDifferentiability` | `deriv`/`fderiv`/`derivWithin`/`fderivWithin` without `DifferentiableAt`/`HasDerivAt`/`ContDiff` guard |
| `LSG012` | L1 Registry | `high` | `C-MissingMultipliability` | Infinite product `tprod` without `Multipliable`/`HasProd`/`Finite` guard (returns junk `1` when divergent) |
| `LSG013` | L1 Registry | `warn` | `C-MissingIntegrability` | Bochner/interval `MeasureTheory.integral` without `Integrable`/`ContinuousOn`/`MemLp` guard |
| `LSG014` | L1 Registry | `warn` | `I-PanicDefaultValue` | Bang getters (`List.head!`, `List.get!`, `Array.get!`, `Option.get!`) without nonempty/bounds guard |
| `LSG015` | L1 Static | `high` / `warn` | `S-MisplacedAnswerMacro` / `I-EmptySetInfZeroTrap` | `formal-conjectures` misplaced `answer(...)` macro inside quantifier/implication, or `sInf {...} = 0` on `ℝ` without `Nonempty`/`BddBelow` guard |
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
| `LSG304` | L3 FaithAlign | `info` | `H-UndecidableContextGap` | Context-gap abstention (`UNDECIDABLE`) with exact `missing_context` symbols for Agent retrieval & re-audit |

### Configuration & Typical False-Positive Suppressions (`lean-faith.toml`)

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
```

---

## GitHub Action

```yaml
# .github/workflows/lean-faith.yml
- uses: Inaccessible-Aleph/lean-faith@v1.1.2
  with:
    diff-base: origin/main
    no-llm: "false"           # Set "true" for 0-token offline Layers 0–2 gating
    provider: deepseek        # openai | deepseek | anthropic | gemini | openrouter | ollama | openai-compat
    model: deepseek-chat
    judge-model: deepseek-reasoner
    suggest-fix: "true"       # Generate L0-2 verified minimal signature diffs
    post-pr-comment: "true"   # Upsert PR summary comment with fix suggestions & review cone
    numeric-check: "false"    # Keep false on untrusted external PRs
    fail-on: critical
```

**Outputs**: Terminal table, JSON, SARIF 2.1.0, GitHub PR Markdown with one-click `suggestion` blocks & Lean Compass review-cone checklist, interactive HTML dashboard (`--html-out`), and `verso-blueprint` node-grouped JSON export (`--blueprint-out`).

---

## Reproducible Benchmarks & Real-World Stress Tests

### 1. Semantic Misformalization Benchmarks (All Complete 0-Error Runs)

| Suite | Backend / Mode | Cases (0 Errors) | Accuracy | Precision | Recall | F1 | FP Rate | Avg Tokens / Case |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `seed_v0` (offline regression) | Layers 0–2 (**0 tokens**) | **26 / 26** | **100.0%** | **100.0%** | **100.0%** | **100.0%** | **0.0%** | **0** |
| **Held-Out Public Suite (`seed=2026`)** | **OpenAI** (`gpt-5.4-mini` + `gpt-5.5`) + Dep Slicer + L3b | **50 / 50** | **98.0%** | **96.3%** | **100.0%** | **98.1%** | **4.2%** | 10,386 |
| **Held-Out Public Suite (`seed=2026`)** | **DeepSeek** (`deepseek-chat` + `deepseek-reasoner`) + Dep Slicer + L3b | **50 / 50** | **90.0%** | **100.0%** | **80.8%** | **89.4%** | **0.0%** | 15,614 |
| **Full `MechMath/LeanReviewBench` (`v1.0.0`, binary)** | **DeepSeek** (`deepseek-chat` + `deepseek-reasoner`) + Lean Compass | **197 / 197** | **74.6%** | **83.7%** | **70.7%** | **76.6%** | 19.8% | 20,341 |
| **Full `MechMath/LeanReviewBench` (`v1.1.2`, 3-state overall)** | **DeepSeek** (`FaithAlign` `UNDECIDABLE` = non-flag; 19.8% abstention) | **197 / 197** | **72.6%** | **86.0%** | **63.8%** | **73.3%** | **14.8%** | 20,385 |
| ↳ **`v1.1.2` Selective on Decided Cases** _(80.2% coverage)_ | **DeepSeek** (excluding 39 `UNDECIDABLE` context-gap items) | **158 / 158** | **80.4%** | **86.0%** | **79.6%** | **82.7%** | 18.5% | — |
| _Reference: `LeanReviewBench` paper baseline_ | _GPT-6.1 Sol (proprietary frontier)_ | _197 / 197_ | _82.7%_ | — | — | _84.4%_ | — | — |

_Full 197-case `LeanReviewBench` `v1.1.2` breakdown (0 errors): enabling `FaithAlign` 3-state abstention (`UNDECIDABLE`, `39 / 197 = 19.8%`: 16 aligned, 23 misformalized) cuts overall FP rate from **19.8% → 14.8%**, raises precision from **83.7% → 86.0%**, and achieves **80.4% accuracy / 82.7% F1** on the 158 decided cases while surfacing exact `missing_context` symbols on opaque `type_of%` / unexpanded external predicates for Agent retrieval._

### 2. Real-World Large-Corpus False-Positive Stress Tests (18,025 Production Theorems · 0 Tokens)

| Production Lean 4 / Mathlib 4 Corpus | Method | Theorems | `CRITICAL` | `HIGH+` | `WARN+` | Key Signal Breakdown |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| **Lean 4.34.1 Standard Library** _(7 core modules)_ | Kernel `Extract.lean --mode olean` (`LSG001`–`LSG014`) | **2,832** | **0 (0.00%)** | **1 (0.04%)** | **118 (4.17%)** | `LSG005`: 0, `LSG009`: 0, `LSG010`: 0 _(outside `Nat.Basic`/`Nat.Div`: `WARN+ 1.26%`)_ |
| **`google-deepmind/formal-conjectures`** _(2,437 Mathlib 4 files)_ | Calibrated Guard-Aware Registry (`LSG003`/`007`/`011`–`014`) | **12,028** | **0 (0.00%)** | **104 (0.86%)** | **339 (2.82%)** | `LSG007`: 1.98%, `LSG003`: 0.86%, `LSG013`: 0.11%, `LSG011`: 0.04%, `LSG012`: 0.00% |
| **`MechMath/LeanReviewBench`** _(197 real Mathlib 4 projects)_ | Calibrated Guard-Aware Registry (`LSG003`/`007`/`011`–`014`) | **3,165** | **0 (0.00%)** | **2 (0.06%)** | **47 (1.48%)** | `LSG011`: 0.82%, `LSG007`: 0.32%, `LSG013`: 0.32%, `LSG003`: 0.06% |
| **Combined Production Corpora** | **0-Token Offline Rules** | **18,025** | **0 (0.00%)** | **107 (0.59%)** | **504 (2.80%)** | **`fail-on: critical` yields 0.00% FP across 18,025 production theorems** |

### 3. Lean Compass Asymmetric Review-Cone Compression (194 Real Lean 4 Projects · 0 Tokens)

Pruning kernel-verified theorem proof bodies while recursively retaining semantic definitions (`def`/`abbrev`/`structure`/`inductive`/`class`) collapses **35,764 project declarations into 1,967 review-cone nodes (`-94.5%` pruned; `-95.2%` on `n = 106` multi-declaration projects)** and prunes **3,012 kernel-verified theorems**:

| Real-World Lean 4 Project | Target Declaration | Project Decls → Review Cone | Pruned | Theorems Pruned | Priority Local Defs |
| --- | --- | ---: | ---: | ---: | ---: |
| `equational-theories/etp-law-coverage` | `laws_complete'` | `9,486 → 10` | **-99.9%** | 19 | 9 |
| `equational-theories/etp-endtoend` | `EndToEnd.end_to_end1` | `10,242 → 34` | **-99.7%** | 138 | 33 |
| `arklib/sumcheck-full-rbr-after` | `Sumcheck.Spec.oracleVerifier` | `867 → 18` | **-97.9%** | 112 | 17 |
| `arklib/kzg-binding-after` | `KZG.CommitmentScheme.binding` | `715 → 18` | **-97.5%** | 140 | 17 |
| `coarse-degiorgi/CDG-L94` | `CoarseDeGiorgi.Harnack.Iteration` | `371 → 28` | **-92.5%** | 82 | 27 |
| **Aggregate (194 real projects)** | — | **`35,764 → 1,967`** | **-94.5%** | **3,012** | — |

### 4. `ShadowBench` `shadow-gen` + `SA-Pass` / `SA-Pass_soft` Benchmark (30 Cases · Lean 4.34.1 + DeepSeek)

Evaluated across 30 true Lean 4 reference theorems (15 structurally distinct equivalent candidate reformulations vs. 15 subtly weakened/mutated misaligned candidates), drafting shadow sets automatically with `lean-faith shadow-gen` (`deepseek-chat`, avg **416 tokens/case**) and verifying in the Lean 4.34.1 kernel:

| Metric | Result |
| --- | --- |
| **`SA-Pass` Ground-Truth Agreement** | **30 / 30 (100.0%)** |
| **`shadow-gen` First-Try Kernel Completeness** (`T → S_i` & `∧ S_i → T`) | **28 / 30 (93.3%)** |
| **Mean `SA-Pass_soft` on Equivalent Reformulations (`n = 15`)** | **1.000** |
| **Mean `SA-Pass_soft` on Misaligned Mutants (`n = 15`)** | **0.561** |

```bash
# Reproduce all benchmarks locally
uv sync --extra bench
uv run lean-faith bench --dataset seed
uv run lean-faith bench --dataset mixed --limit 50 --seed 2026 --provider deepseek --model deepseek-chat --judge-model deepseek-reasoner
uv run lean-faith bench --dataset leanreviewbench --provider deepseek --model deepseek-chat --judge-model deepseek-reasoner --workers 16 --checkpoint lrb197.jsonl
```

---

## License

MIT — see [LICENSE](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/LICENSE). Contributions of real-world misformalization cases are warmly welcomed (see [CONTRIBUTING.md](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/CONTRIBUTING.md)).
