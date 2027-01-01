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
│ lean-faith v1.2.0 | Target: demo.lean | Declarations: 3 | Tokens: 0         │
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
| **Layer 1** | 16 deterministic rules (`LSG001`–`LSG016`, mapped to **FormalRx SCI** taxonomy) backed by a **declarative Guard-Aware Junk-Value Registry** ([junk_registry.toml](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/src/lean_faith/junk_registry.toml), extensible via `lean-faith.toml`) + **native Lean 4 IDE Linter** ([LeanFaithLinter.lean](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/lean/LeanFaithLinter.lean)) + `LSG010` `@[csimp]`/`@[implemented_by]` TCB-expansion audit + `LSG016` `autoImplicit` re-elaboration check + optional `axiom-audit`, `SafeVerify` & **`lake comparator`** gates | 0 tokens | Unconfirmed `Nat.sub` guards (per-site), div-by-0, `sSup`/`tsum`, `Real.log`/`sqrt`, `deriv`/`fderiv`, `tprod`, Bochner `integral`, panicking `head!`/`get!`, `formal-conjectures` `sInf ∅ = 0` & misplaced `answer(...)` (`LSG015`), **`autoImplicit`-introduced typo variables (`LSG016`)**, ghost binders, unused hyps, shadowed `def`s, untrusted axioms, and **`@[csimp]`/`@[implemented_by]` + `native_decide` axiom smuggling (`LSG010`)** |
| **Layer 2** | Chunked, bisection-resilient `#print axioms` probes (`LSG201`–`LSG207`) + `.olean` / temp `.olean` `import` reuse + strict `INCOMPLETE` reporting (exit code `3`, never `PASS` on timeout/error) + per-site path-sensitive `Nat.sub` guard proof (`b ≤ a`) + literal-aware boundary falsification + auto-detected `Plausible` (`LSG204`) + **`BEq+` & ShadowBench `SA-Pass` / `SA-Pass_soft` Engine (`lean-faith equiv --shadow`, `lean-faith shadow-gen`)** | 0 tokens | Vacuous premises (`LSG201`), pre-proof falsifiability with extracted boundary literals (`LSG202`), no-hypothesis triviality (`LSG203`), Plausible shrunk counterexamples (`LSG204`), leave-one-out redundant hypotheses (`LSG205`), path-sensitive reachable `Nat.sub`/div-by-0 traps (`LSG206`), PR statement weakening (`LSG207`), and continuous `SA-Pass_soft ∈ [0, 1]` shadow completeness |
| **Layer 3 + 3b** | **Provider-Agnostic Asymmetric 2-Call Hybrid** (OpenAI, DeepSeek, Anthropic, Gemini, OpenRouter, Ollama, `--base-url`) + **Multi-Root Joint Audit (`--roots`)** + **`FaithAlign` 3-State Abstention (`UNDECIDABLE` / `LSG304`)** + **Hardened Sandboxed Python Numerical Falsifier (`num_falsifier.py`)** + **Kernel Refutation Lifter (`--verify-witness`)** + **Minimal Correction L0–2 Re-Audit (`--suggest-fix`)** | On-demand (cached) | Contravariant quantifier-scope traps (`S-QuantifierScope`), model-erasing over-abstraction (`C-IncompleteFormalization`), unmentioned extra typeclass restrictions (`C-ExtraHypothesis`), context-gap abstention with exact `missing_context` retrieval targets (`LSG304`), deep analytic sign bugs, kernel-certified lifted refutations (`LSG301`), and L0–2 verified minimal signature diffs. |
| **Coverage** | **`LeanTrail`-Inspired 5-State Paper/Blueprint Coverage Engine (`lean-faith coverage`)** | 0 tokens (optional `--llm`) | Maps every theorem/lemma/definition in a LaTeX paper or Verso Blueprint to `Formalized` / `Partial` / `Statement only` / `Blueprint only` / `Missing` + TCB/axiom taint (`LSG009`/`LSG010`), and exports a dependency-ordered **AI Agent Task Queue** (`--export-tasks tasks.json`). |

---

## Quick Start

Requires **Lean 4** (`elan`/`lean`, CI-tested across Lean `v4.33.1`, `v4.34.1`, and `stable` on Ubuntu & Windows, plus a pinned `v4.38.0-rc2` compatibility job) and **Python 3.11+**.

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
rev = "v1.2.0"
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

# OpenCode Go (set OPENCODE_API_KEY in your environment or local .env)
uv run lean-faith audit Foo.lean --spec spec.md --llm \
  --provider opencode-go --model deepseek-v4.1-flash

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

The `opencode-go` preset uses the [OpenCode Go](https://opencode.ai/docs/console/go/#where-can-i-use-it)
Chat Completions endpoint and supplies the client and session headers automatically.
You can also use `--model opencode-go/deepseek-v4.1-flash`. The preset reads
`OPENCODE_API_KEY` first and falls back to `LEAN_FAITH_API_KEY`. It pins requests
to `https://opencode.ai/inference/go/openai/v1` and rejects other explicit base URLs.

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
| `LSG001` | L1 / L2 Kernel | `warn` | `I-NatSubTruncation` | Per-site `Nat.sub` guard (`b ≤ a`) not confirmed under local path context (`∀`/`→`/`∧`/`ite`/`dite`) via `omega`/`assumption`/`simp_all`; verified guarded sites emit no alert |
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
| `LSG016` | L1 Static | `warn` | `S-AutoImplicitVariable` | Declaration relies on `autoImplicit`-introduced variable(s) (verified via `set_option autoImplicit false`; explicit `{α : Type}` and `variable` declarations do not trigger) |
| `LSG017` | L1 Static | `critical` | `H-ConfigWeakenedInPR` | `lean-faith diff` detected a PR weakening/deleting `lean-faith.toml` or adding inline `-- lean-faith: ignore*` directives relative to `base_ref` (base branch config & suppressions enforced instead; non-suppressible) |
| `LSG018` | L1 Static | `critical` | `H-KernelTCBypass` | File sets `debug.skipKernelTC true` (directly or via macro), disabling Lean kernel proof checking; blocked during extraction and flagged `CRITICAL` (non-suppressible) |
| `LSG019` | L1 Static | `critical` | `H-UntrustedMetaExec` | File contains elaboration-time meta-IO commands (`run_cmd`, `run_meta`, `run_elab`, `run_tac`, `initialize`, `elab`, `elab_rules`, `@[command_elab/term_elab/tactic]`, or macros expanding to them); blocked before execution and flagged `CRITICAL` unless trusted BASE config opts in via `[security] allow_metaprogramming = true` (non-suppressible) |
| `LSG020` | L1 Static | `critical` | `H-SourceDeclMissedFromAudit` | Hard coverage invariant violation: a source `theorem`/`example` elaborated cleanly in Lean 4 yet failed to enter the audited declaration list (non-suppressible; fails closed) |
| `LSG900` | L2 Status | `warning` (SARIF) | `H-IncompleteProbeAudit` | Dynamic kernel probes timed out, hit `maxHeartbeats`, or failed to elaborate — marked `INCOMPLETE` across all reports and exits `3` unless `--allow-incomplete` |
| `EXT-COMPARATOR` | External | `critical` | `H-IndependentKernelFailure` | Confirmed statement mismatch, forbidden axiom or kernel rejection reported by `lake comparator` (`--comparator-config`) |
| `LSG201` | L2 Kernel | `critical` | `I-VacuousTruth` | Kernel proved premises imply `False` (`Not`-safe; unfolds local `def`s and destructures `structure`/`Subtype`/`Fin`; covers `private theorem`, `def`/`abbrev` Prop proofs, and `example`) |
| `LSG202` | L2 Kernel | `critical` | `S-ProvablyFalse` | Kernel proved negation of a `sorry` stub (statement is provably false before proof search!) |
| `LSG203` | L2 Kernel | `high` | `C-TrivialWithoutHyps` | Kernel proved conclusion directly after stripping all `Prop` hypotheses |
| `LSG204` | L2 Kernel | `critical` | `S-CounterexampleFound` | `Plausible` QuickCheck found a shrunk concrete counterexample to a `sorry` stub |
| `LSG205` | L2 Kernel | `warn` | `C-RedundantHypothesis` | Leave-one-out ablation proved conclusion still follows after dropping a hypothesis |
| `LSG206` | L2 Kernel | `high` | `I-ReachableTruncationTrap` | Kernel proved `Nat.sub` underflow (`a < b`) or `denom = 0` is reachable under the theorem's premises **and** local path conditions (`ite`/`dite`/`∧`) |
| `LSG207` | L2 Kernel | `critical` / `high` | `S-StatementWeakening` | `lean-faith diff` statement-change gate (non-suppressible; `True ↔ True` collapse blocked). Without a qualified separation proof `¬(HEAD ↔ BASE)`, uncertified signature changes stay `INCOMPARABLE` with `structural_risk=true` (`machine_verified=false`). Kernel certification requires foundational axioms only: `WEAKER` = `BASE → HEAD` + `¬(HEAD ↔ BASE)`, `STRONGER` = `HEAD → BASE` + `¬(HEAD ↔ BASE)`, `SEPARATED` = `¬(HEAD ↔ BASE)` without a proved implication |
| `LSG208` | L2 Kernel | `critical` | `S-TheoremDeletedInPR` | `lean-faith diff` detected an existing theorem/specification deleted from a modified or removed `.lean` file |
| `LSG209` | L2 Kernel | `critical` | `S-DefinitionAlteredInPR` | `lean-faith diff` detected a deleted or semantically altered/hollowed `def`/`abbrev`/`structure`/`inductive` whose equivalence to `BASE` could not be proved |
| `LSG210` | L1 Static | `critical` | `H-ProofRegressedToSorryInPR` | `lean-faith diff` detected a previously proved theorem (`usesSorry = false` on `base_ref`) regressed back to `sorry` in `HEAD` (non-suppressible) |
| `LSG301` | L3 Witness | `critical` | FormalRx SCI | Kernel-verified proof of the target declaration's negation `¬P` (member-bound, foundational axioms only, live replay; see [migration guide](docs/audit-v2-migration.md)) |
| `LSG302` | L3 / L3b | `high` / `warn` | FormalRx SCI | Concrete witness-backed or sandbox-converged numerical semantic divergence |
| `LSG303` | L3 LLM | `info` | FormalRx SCI | Unwitnessed alignment note (auto-downgraded so unwitnessed LLM claims never break CI) |
| `LSG304` | L3 FaithAlign | `info` | `H-UndecidableContextGap` | Context-gap abstention (`UNDECIDABLE`) with exact `missing_context` symbols for Agent retrieval & re-audit |

### Lake comparator

With `--comparator-config challenge.json --fail-on high`, an otherwise clean audit exits
`0` for acceptance, `1` for a confirmed rejection, and `3` for an incomplete check.
Lake exit `1` can also mean a build failed. The adapter checks the report stage before
issuing `EXT-COMPARATOR`. Missing tools, unavailable sandboxes, malformed reports and
build or export failures leave the check incomplete. On Windows, Lake 4.38.0-rc2
returns `2` when it cannot start its sandbox. Run the check on a supported platform
with the sandbox available. The adapter never requests an unsandboxed run.

Run `lake help comparator` to check the installed version's capabilities.
`--comparator-paranoid` requests the extra checkers bundled with that version.
The manual [real comparator workflow](.github/workflows/external-smoke.yml)
checks acceptance, statement mismatch, forbidden axioms, build failure and startup
failure on Ubuntu. A skipped check fails the job.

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
chunk_size = 50
total_timeout_seconds = 180

# Optional: add custom domain-specific Guard-Aware junk-value rules
[security]
allow_metaprogramming = false  # Trusted projects with custom `elab` DSLs may set true ONLY in BASE config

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
- uses: Inaccessible-Aleph/lean-faith@v1.2.0
  with:
    diff-base: origin/main
    no-llm: "false"           # Set "true" for 0-token offline Layers 0–2 gating
    strict: "true"            # Recommended for untrusted PR CI: ignore inline ignores & repo toml
    provider: deepseek        # openai | deepseek | opencode-go | anthropic | gemini | openrouter | ollama | openai-compat
    model: deepseek-chat
    judge-model: deepseek-reasoner
    suggest-fix: "true"       # Generate L0-2 verified minimal signature diffs
    post-pr-comment: "true"   # Upsert PR summary comment with fix suggestions & review cone
    numeric-check: "false"    # Keep false on untrusted external PRs
    fail-on: critical
    allow-incomplete: "false" # Default false: exit code 3 if any probe times out or fails to elaborate
```

> **CI Security Model (Untrusted External PRs):** **Command blacklisting (`#eval`, `#eval!`, `run_cmd`, `run_meta`, `run_elab`, `run_tac`, `initialize`, `elab`, `elab_rules`) is defense-in-depth, NOT a security sandbox.** Lean 4 elaboration is Turing-complete and runs inside the Lean process alongside the auditor (for example, imported `.olean` initializers or future/custom elaborators cannot be exhaustively blocked by a syntax denylist). Therefore, **untrusted PRs and third-party Lean code MUST be audited inside an OS/container-level isolated environment with no secrets, a read-only filesystem (`permissions: contents: read`), and no network access (`--no-llm --strict`)**.
>
> For **trusted repositories** that legitimately define custom `elab` syntax, set `[security] allow_metaprogramming = true` in the **base branch** `lean-faith.toml`. In `lean-faith diff`, this setting is honored **only from `base_ref`**; any PR attempting to enable `allow_metaprogramming` in `HEAD` is ignored and flagged as `LSG017` (`CRITICAL`), while `debug.skipKernelTC` (`LSG018`) remains unconditionally blocked.

**CLI Exit Codes**: `0` = clean (or below `--fail-on` and complete), `1` = findings met `--fail-on`, `2` = fatal extraction/CLI error, `3` = `INCOMPLETE` audit (probe timeout / `maxHeartbeats` / elaboration error / partial file failure when `--fail-on != none`, overrideable with `--allow-incomplete` or enforced via `--fail-on-incomplete`).

**Outputs**: Terminal table, JSON (`--format v1` default compatibility projection or `--format v2` Protocol `2.0`), SARIF 2.1.0 (`LSG900` for incomplete probes), GitHub PR Markdown with one-click `suggestion` blocks & Lean Compass review-cone checklist, interactive HTML dashboard (`--html-out`), and `verso-blueprint` node-grouped JSON export (`--blueprint-out`). See [docs/audit-v2-migration.md](docs/audit-v2-migration.md) for Protocol `2.0`, `LSG301`, offline `auto`, checkpoint invalidation, and rollback notes.

---

## Reproducible Benchmarks & Calibration Disclosure

### 1. Semantic Misformalization Benchmarks (With Trivial Baselines & 95% Bootstrap CIs)

The historical runs in the following table are reported alongside their **all-misaligned** and **all-aligned** trivial baselines and deterministic 2,000-resample 95% bootstrap confidence intervals computed strictly from saved 0-error JSON runs (`benchmarks/results/`). Unrun cells are left blank (`—`).

| Suite | Backend / Mode | Cases (0 Errors) | Accuracy (95% CI) | Precision | Recall | F1 (95% CI) | FP Rate | Trivial Baselines (`all_mis` / `all_ok`) | Avg Tokens |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| `seed_v0` _(ablation: static only)_ | Layer 1 static only (**0 tokens**) | **26 / 26** | 88.5% `[76.9, 100.0]` | 100.0% | 81.3% | 89.7% `[75.9, 100.0]` | 0.0% | `all_mis`: 61.5% Acc / 76.2% F1 · `all_ok`: 38.5% Acc | **0** |
| `seed_v0` _(ablation: static + kernel)_ | Layers 0–2 (**0 tokens**) | **26 / 26** | **100.0%** `[100.0, 100.0]` | **100.0%** | **100.0%** | **100.0%** `[100.0, 100.0]` | **0.0%** | `all_mis`: 61.5% Acc / 76.2% F1 · `all_ok`: 38.5% Acc | **0** |
| `seed_v0` _(ablation: + LLM)_ | Layers 0–3 | _not run_ | — | — | — | — | — | `all_mis`: 61.5% Acc / 76.2% F1 · `all_ok`: 38.5% Acc | — |
| **Held-Out Public Suite (`seed=2026`)** | **OpenAI** (`gpt-5.4-mini` + `gpt-5.5`) + Dep Slicer + L3b | **50 / 50** | **98.0%** `[94.0, 100.0]` | **96.3%** | **100.0%** | **98.1%** `[93.3, 100.0]` | **4.2%** | `all_mis`: 52.0% Acc / 68.4% F1 · `all_ok`: 48.0% Acc | 10,386 |
| **Held-Out Public Suite (`seed=2026`)** | **DeepSeek** (`deepseek-chat` + `deepseek-reasoner`) + Dep Slicer + L3b | **50 / 50** | **90.0%** `[82.0, 98.0]` | **100.0%** | **80.8%** | **89.4%** `[78.8, 97.8]` | **0.0%** | `all_mis`: 52.0% Acc / 68.4% F1 · `all_ok`: 48.0% Acc | 15,614 |
| **Full `MechMath/LeanReviewBench` (`v1.0.0`, binary)** | **DeepSeek** (`deepseek-chat` + `deepseek-reasoner`) + Lean Compass | **197 / 197** | **74.6%** `[68.5, 80.7]` | **83.7%** | **70.7%** | **76.6%** `[70.1, 82.5]` | 19.8% | `all_mis`: 58.9% Acc / 74.1% F1 · `all_ok`: 41.1% Acc | 20,341 |
| **Full `MechMath/LeanReviewBench` (`v1.1.2`, 3-state overall)** | **DeepSeek** (`FaithAlign` `UNDECIDABLE` = non-flag; 19.8% abstention) | **197 / 197** | **72.6%** `[66.5, 78.7]` | **86.0%** | **63.8%** | **73.3%** `[66.7, 79.6]` | **14.8%** | `all_mis`: 58.9% Acc / 74.1% F1 · `all_ok`: 41.1% Acc | 20,385 |
| ↳ **`v1.1.2` Selective on Decided Cases** _(80.2% coverage)_ | **DeepSeek** (excluding 39 `UNDECIDABLE` context-gap items) | **158 / 158** | **80.4%** `[74.1, 86.1]` | **86.0%** | **79.6%** | **82.7%** `[76.4, 88.3]` | 18.5% | `all_mis`: 58.9% Acc / 74.1% F1 · `all_ok`: 41.1% Acc | — |
| _Reference: `LeanReviewBench` paper (`arXiv:2611.30361`)_ | _GPT-6.1 Sol (paper reports 110 mis / 87 aligned → `all_mis` 55.8% Acc / 71.7% F1)_ | _197 / 197_ | _82.7%_ | — | — | _84.4%_ | — | _`all_mis`: 55.8% Acc / 71.7% F1 · `all_ok`: 44.2% Acc_ | — |

_Notes on comparability & honest interpretation:_
- _Our local `MechMath/LeanReviewBench` clone's `index.csv` labels 116 misaligned / 81 aligned (`all_misaligned`: 58.9% Acc / 74.1% F1), whereas the paper reports 110 misaligned / 87 aligned (`all_misaligned`: 55.8% Acc / 71.7% F1). On `v1.1.2` overall (`n = 197`), penalizing all 39 `UNDECIDABLE` abstentions as FN yields 73.3% F1 (`[66.7, 79.6]`), which overlaps the `all_misaligned` F1 baseline (74.1%); on the 158 decided cases (`80.2%` coverage), selective F1 rises to 82.7% (`[76.4, 88.3]`)._
- _The 197-case static and kernel ablations and project-grouped test-split LLM runs remain unreported._

#### Held-Out 50 · lean-faith 1.2.0 · no LLM

**Only 11/50 cases scored in both modes. All 11 have unverified inputs.** The serial run used the frozen seed-2026 sample, Lean 4.34.1 and a warning threshold. The [first-attempt comparison](docs/benchmarks/v1.2.0/heldout-summary.json) matched all 50 keys (`comparable=true`, `full_set_comparable=true`). These flags describe the pairing. They do not establish 50 usable predictions or comparability with the historical LLM table.

| Mode | Scored | Abstain | Incomplete | Fallback | Error |
| --- | ---: | ---: | ---: | ---: | ---: |
| Static | 12/50 (24%) | 0 | 0 | 38 | 0 |
| Static + kernel | 11/50 (22%) | 0 | 0 | 0 | 39 |

On the shared 11, both modes predicted aligned every time. Each got 7 correct and missed all 4 misformalizations (63.64% accuracy, 0% recall and F1, undefined precision). This matches the always-aligned baseline on those 11. The [case ledger](docs/benchmarks/v1.2.0/heldout-50.csv) retains all 39 exclusions. The kernel arm recorded 30 elaboration errors and 9 timeouts. All 25 LeanReviewBench snippets fell back in static mode and failed elaboration in kernel mode.

**Strict checkpoint reuse failed** for all 25 FormalRx cases in each mode. Their imports were unverified and the sample supplied no explicit declaration roots. We kept those flags and separately recomputed the first-attempt scores from the original returns with artifact verification. See the [serial driver and scoring method](docs/benchmarks/v1.2.0/method.md).

### 2. Rule calibration, independent Mathlib controls and CSLib coverage

> **Important Calibration Disclosure:** `google-deepmind/formal-conjectures` (12,028 theorems) and `MechMath/LeanReviewBench` (3,165 theorems) were **used during `v1.0.0` / `v1.1.0` development to calibrate `junk_registry.toml` guard patterns** (e.g., `Real.log` `atTop`/`PNat` guards, `sInf`/`ENNReal` guards). Therefore, the post-calibration hit rates below are **in-sample calibration diagnostics, NOT independent held-out false-positive rates**.

| Lean 4 / Mathlib 4 Corpus | Role | Method | Theorems | `CRITICAL` | `HIGH+` | `WARN+` | Key Signal Breakdown |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| **Lean 4.34.1 Standard Library** _(7 core modules)_ | In-development check | Kernel `Extract.lean --mode olean` (`LSG001`–`LSG014`, pre-`LSG016`) | **2,832** | **0 (0.00%)** | **1 (0.04%)** | **118 (4.17%)** | `LSG005`: 0, `LSG009`: 0, `LSG010`: 0 _(outside `Nat.Basic`/`Nat.Div`: `WARN+ 1.26%`)_ |
| **`google-deepmind/formal-conjectures`** _(2,437 files)_ | **Calibration corpus** _(used to tune `junk_registry.toml`)_ | Guard-Aware Registry (`LSG003`/`007`/`011`–`014`) | **12,028** | **0 (0.00%)** | **104 (0.86%)** | **339 (2.82%)** | `LSG007`: 1.98%, `LSG003`: 0.86%, `LSG013`: 0.11%, `LSG011`: 0.04%, `LSG012`: 0.00% |
| **`MechMath/LeanReviewBench`** _(197 projects)_ | **Calibration corpus** _(used to tune `junk_registry.toml` & dep slicer)_ | Guard-Aware Registry (`LSG003`/`007`/`011`–`014`) | **3,165** | **0 (0.00%)** | **2 (0.06%)** | **47 (1.48%)** | `LSG011`: 0.82%, `LSG007`: 0.32%, `LSG013`: 0.32%, `LSG003`: 0.06% |

#### Mathlib 4 paired controls · published lean-faith 1.2.0

**44 of 45 files scored in both modes.** All 45 frozen inputs passed verification
and strict checkpoint replay. The release comparator returned `comparable=true`
and `full_set_comparable=true` for these two runs. The 183 audited declarations
matched across modes by file, full name and type digest.

| Mode | Scored | Abstain | Incomplete | Fallback | Error |
| --- | ---: | ---: | ---: | ---: | ---: |
| Static | 44 | 0 | 1 | 0 | 0 |
| Static + kernel | 44 | 0 | 1 | 0 | 0 |

Both runs reported a coverage gap in [Ring/Instances.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Category/Ring/Instances.lean#L44-L57).
Two theorems marked as instances elaborated but did not enter the audit list.
The incomplete file stays in the denominator.

These are small, unchanged upstream files sampled independently of the calibration
corpora. Each reference requires preservation of the exact upstream source, so
every label is `aligned` by construction. The comparison measures coverage and
replayability. It cannot estimate recall or human-judged semantic accuracy.
See the [sampling method](docs/benchmarks/v1.2.0/method.md#mathlib-4-upstream-controls),
[manifest](docs/benchmarks/v1.2.0/mathlib-45/manifest.json),
[45-file ledger with 90 report hashes](docs/benchmarks/v1.2.0/mathlib-45/ledger.csv)
and [offline replay](docs/benchmarks/v1.2.0/mathlib-45/replay.py).

#### CSLib file coverage · lean-faith 1.2.0

All **45 files compiled** under Lean `4.38.0-rc2`. Both modes produced 45 reports. Four files had no eligible targets (`empty_target`), and eight more had incomplete kernel probes. The [file ledger](docs/benchmarks/v1.2.0/cslib-45.csv) lists the input and report hashes, exit codes, exclusions, findings and failure reasons. Completeness comes from the v2 decision. A warning can trigger exit 1 even on a complete report.

| Mode | Complete files | Incomplete | Fatal | Required checks completed | Effective findings |
| --- | ---: | ---: | ---: | ---: | ---: |
| Static | 41/45 | 0 | 4 | 756/756 | 128 |
| Static + kernel | 33/45 | 8 | 4 | 1,364/1,512 | 125 |

All **756 declarations** matched uniquely by source path, full name and type digest on the same source snapshot. Each mode excluded 2,371 constants. Of 756 dynamic probes, 608 completed. The other 148 comprised 70 elaboration errors, 48 total-budget timeouts, 29 type round-trip mismatches and one skipped required check. All 70 elaboration errors came from `CLL/PhaseSemantics/Basic.lean`.

We sampled 45 of 356 Lean files by domain from [CSLib at 2fd7d7788ee1](https://github.com/leanprover/cslib/tree/2fd7d7788ee10402f3598be5e1a4254e8b5dbee2) and ran both modes serially without LLMs, numeric checks or audit-cache reuse. Five pilot files were rerun. Static and kernel completion was 4/5 and 2/5 on those files, and 37/40 and 31/40 on the [remaining files](docs/benchmarks/v1.2.0/cslib-coverage.csv). CSLib depends on Mathlib and has no gold labels here. These counts measure coverage and findings, not a false-positive rate on Mathlib itself.

The earlier CSLib summary retained 15 pathless elaboration messages for 25 failures.
The other ten have no recorded message. Their individual causes remain unknown.
The Mathlib comparison above applies only to the two new runs.
The [historical second-round claims remain withdrawn](docs/audit-v2-migration.md).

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
# Reproduce benchmarks locally (including layer ablation & zero-leakage project splits)
uv sync --extra bench
# External benchmarks default `auto` to offline `kernel`; pass `--llm` explicitly to enable model calls.
uv run lean-faith bench --dataset seed --ablation all
uv run lean-faith bench --dataset mixed --repo-dir /path/to/LeanReviewBench --workers 1 --limit 50 --seed 2026 --split test --llm --provider deepseek --model deepseek-chat --judge-model deepseek-reasoner
uv run lean-faith bench --dataset leanreviewbench --split test --llm --provider deepseek --model deepseek-chat --judge-model deepseek-reasoner --workers 16 --checkpoint lrb197.jsonl
```

**Project-backed LeanReviewBench runs (development version).** For mixed samples containing
rendered review snippets, point `--repo-dir` at a trusted checkout containing `datasets/`.
Use the matching Lean toolchain and provide pinned external libraries through `LEAN_PATH`.
Lean elaboration can execute project code. For an offline static run, replace the model flags
with `--ablation static`.

The evaluator checks the project ID and requested declaration against `project.json`
before freezing the source inventory. Each case builds its local imports in a fresh directory,
then searches all project files for the exact declaration, including dependency modules.
Project builds and extraction use a 900-second timeout per invocation. Missing, ambiguous
and excluded targets remain visible as errors. A successful lookup alone cannot verify
external imports. Check `input_verified` before reusing results, and keep project runs
separate from historical snippet checkpoints.

---

## License

MIT — see [LICENSE](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/LICENSE). Contributions of real-world misformalization cases are warmly welcomed (see [CONTRIBUTING.md](https://github.com/Inaccessible-Aleph/lean-faith/blob/main/CONTRIBUTING.md)).
