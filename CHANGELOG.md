# Changelog

All notable changes to `lean-faith` are documented in this file.

## [1.2.0] - 2026-12-31

Version `1.2.0` introduces Audit Protocol `2.0` and keeps the default v1 output compatible. See the [migration guide](docs/audit-v2-migration.md) for CLI and MCP changes, verification results, and comparisons with the `bf8f641` baseline.

### Added & Changed
- Kernel probes now elaborate dependent types before removing hypotheses, preserve proof names introduced by macros, and restore omitted proof terms after checking type equivalence. This fixes seven incomplete probes in Batteries and Mathlib.
- Blind translation and judging now receive Lean's defining equations for recursive functions and the local definitions those equations use. Changes to the equations invalidate model cache entries and trigger a new comparison in diff audits.
- Windows MCP diff audits now run Git with a separate standard input so an open client connection cannot block repository discovery.
- Added the `opencode-go` provider with subscription key lookup, client identification, and stable session headers for translation, judging, and retries.
- **Unified Audit Protocol `2.0` & Single Decision Point (`audit_result.py`, `audit_policy.py`, `report_compat.py`)**: Added canonical `AuditReportV2` with `TargetResolution`, `TargetRef`, `CheckRun`, `Evidence`, `ProofReceipt`, `FindingV2`, `Policy`, and `Decision`. CLI, Markdown, SARIF, HTML, Blueprint, MCP, coverage, and benchmarks consume the same decision. Default output remains compatible `v1`; explicit `--format v2` selects Protocol `2.0`.
- **Target-Bound Negation Verification (`LSG301`) & Strict Diff Classification (`LSG207`)**: Refutations must prove `¬P` against the exact target declaration/member with foundational-only axioms (`propext`, `Classical.choice`, `Quot.sound`) and live replay. Unrelated examples, `sorryAx`, cycles, and stale snapshots are rejected. Diff equivalence separates `forward` (`Head → Base`), `backward` (`Base → Head`), and independent `separation` (`¬(Head ↔ Base)`); structural risk never fabricates `separated_proved`.
- **Cache Replay & Retention Hardening (`cache.py`, `llm_auditor.py`, `joint_roots.py`)**: Default retention is `digest_only` (no raw model prompts/outputs persisted). Explicit `replay_allowed` replays validated model artifacts with zero new model calls/tokens while re-running proof verification live on every hit. Stage response validation enforces strict majority voting, shared retry budget, and abstention (`UNDECIDABLE` / `LSG304`) vs invalid-response errors.
- **Unified Target Resolution, Git Diff Scope & Scoped `autoImplicit` (`target_resolution.py`, `git_diff.py`, `Extract.lean`)**: Exact qualified-name matching across files, directories, joint roots, spec resolver, dep slicer, external gates, coverage, and benchmarks. Git diff uses `merge-base`, NUL-delimited `--name-status -z`, snapshot verification, and config-only `LSG017` checks. `LSG016` tracks command-local `set_option autoImplicit` scope.
- **Reproducible Benchmarks & Resume (`bench_manifest.py`, `bench_checkpoint.py`, `bench_metrics.py`)**: External benchmark `auto` defaults offline to `kernel`; pass `--llm` explicitly to enable model calls. Frozen manifests, content-bound checkpoint keys, atomic append-only attempt logs, explicit retry isolation, five mutually exclusive canonical states (`error`, `fallback`, `incomplete`, `abstain`, `scored`), and paired project-bootstrap comparisons.
- **CI, Release Verification & Historical Reconciliation (`.github/workflows/ci.yml`, `.github/workflows/release.yml`, `README.md`, `docs/audit-v2-migration.md`)**: Preserved Ubuntu/Windows CI matrix, added pinned `leanprover/lean4:v4.38.0-rc2` compatibility job with offline stubs, upgraded `verify-wheel` to test bundled `Extract.lean`, 6 MCP tools, 26 seed cases, CLI exit codes (`0`/`1`/`2`), and SARIF 2.1.0 from an empty isolated directory, and withdrew unbacked round-2 `cslib` comparative claims pending paired reproducible artifacts.

## [1.1.9] - 2026-12-28

### Real-World Mathlib 4 Verification & P0/P1 Fixes (456 Files, 6,686 Declarations)
- **Cross-toolchain native `extract` binary & DLL crash fallback (`lean_runner.py`)**: Propagates each Lake project's `lean-toolchain` into `probe2-<hash>` cache directories, runs `lean --version`/`--print-prefix` in target `cwd`, and automatically falls back to `lean --run` on native loader/DLL crash exit codes (`0xC0000139` / `3221225785`) — verified out-of-the-box across Lean `4.33.0-rc1`, `4.34.1`, `4.36.0-rc2`, `4.36.0`, and `4.37.0-rc1`.
- **Lean 4 `module` system support across Layer 0, Layer 2, and `diff` (`Extract.lean`, `dynamic_probes.py`, `equiv.py`)**:
  - Replaced manual `env.find?` axiom traversal with `Lean.collectAxioms` (`exportedAxiomsExt`), dropping `CRITICAL LSG009` false positives across `brownian-motion` and `FLT` from **3,629 → 9 (-99.8%)** with **9/9 = 100.0% precision**.
  - Normalized `_private.<Module>.<idx>.` prefixes in `parse_print_axioms_hits` (eliminating `module`-mode `missing_axiom_output` `INCOMPLETE`s; `FLT/FreyCurve/Basic.lean` `10/10 → 0/10`).
  - Updated `_split_imports_and_body` to skip header `/- ... -/` comment blocks, strip `module`, normalize `public/private/meta import [all]`, balance unclosed `@[expose] public section`s, and only qualify in-file `probe.definitions` with `_LFBase.`/`_LFHead.`.
- **Lake-context BASE snapshots & per-file batched `diff_eq` (`pipeline.py`, `equiv.py`, `lean_runner.py`)**:
  - Preserved `lake_root` / `LEAN_PATH` for `diff` BASE temp snapshots (restoring `skipped_unchanged_decls` and `LSG207`/`LSG208`/`LSG209` on Lake/Mathlib repos).
  - Added 1-to-1 `(namespace, normalized type)` matching for anonymous `example@L<line>_<idx>` declarations so line shifts no longer trigger false `LSG208` while still catching real deletions and `sorry` regressions (`teorth/analysis` PR #745: `600s timeout → exit 0 in 150.9s`).
  - Added `check_diff_statement_preservation_batch` with an in-RAM `fileEnv` fast path (for declarations referencing zero in-file definitions), identical-signature `rfl` fast path, explicit universe parameter binding `.{u_1, ...}`, one-way `fwd_rel && !bwd_rel → STRONGER` classification, Mathlib-aware timeouts (`65s + 10s * n`), concurrent HEAD/BASE extraction, and Lake multi-file worker sharding (`brownian-motion` PR #529: `exit 0` in `105.2s`, `EQUIVALENT: 3` + `STRONGER: 3`).
- **Batched, deadline-bounded `Plausible` (`dynamic_probes.py`)**: Merged per-`sorry` `plausible` checks into one deadline-bounded `_run_plausible_batch` call (capped at 12 decls/file) and recorded timeouts as advisory `notes` instead of blocking `INCOMPLETE` (`teorth/analysis` 10-file sample: `7/10` 600s timeouts → `0/10`, wall time `-70.4%`).
- **Standalone `Prop`-typed `axiom` auditing (`pipeline.py`)**: Regular `audit` now flags standalone unreferenced `Prop` axioms (`FLT/Assumptions/{KnownIn1980s,Mazur,Odlyzko}.lean`: `0/3 → 3/3` caught as `LSG009 CRITICAL`) while keeping non-`Prop` domain axioms excluded.
- **Static signal precision (`Extract.lean`, `ir.py`, `junk_registry.py`, `static_rules.py`)**:
  - Stopped merging/scanning helper `localBodies` traps onto referencing theorems (`FLT` `LSG012` `18 → 0`, `teorth/analysis` `LSG007` `446 → 44`).
  - Exempted Lean 4.36+ compiler-generated `<Inductive>.ctorIdx -> ctorIdx._impl` from `LSG010` when axiom-clean (`teorth/analysis` `LSG010` `269 → 0`).
  - Checked un-unfolded types (e.g. `ENNReal := WithTop NNReal`) via kernel `Meta.synthInstance?` for `CompleteLattice` before `Meta.whnf` (`brownian-motion` `HIGH LSG003` `107 → 16`, `-85.0%`).
  - Bound `AuditReport.version` dynamically to `lean_faith.__version__` so report metadata never drifts on release bumps.

## [1.1.8] - 2026-12-27

### Coverage Invariant & Metadata-Driven Declaration Selection
- **Replaced name-based `isCompilerAuxThmName` filtering (`Extract.lean`)**: Stopped excluding user declarations by name prefixes/suffixes (`eq_*`, `match_*`, `proof_*`, `inj`, `elim`, `mk`, `below`); source-positioned (`declRangeExt`) theorems are always audited, and compiler auxiliaries are identified strictly via `Environment` metadata (`isProjectionFn`, `isConstructor`, `isAuxRecursor`, `isNoConfusion`, `isMatcherCore`, parent provenance).
- **Excluded-constants reporting & permanent `LSG020` coverage invariant (`Extract.lean`, `pipeline.py`, `ir.py`, `report.py`)**: Surface every excluded constant and its reason in `ProbeOutput.excludedConstants`, and fail closed (`LSG020 CRITICAL`) if any elaborated source `theorem`/`example` fails to enter the audit list.

## [1.1.7] - 2026-12-27

### Macro-Generated Declarations, Native MetaM Vacuity & Meta-IO Hardening
- **Environment-diff declaration collection (`Extract.lean`)**: Collected audited declarations from newly added `Environment` constants per elaborated command so macro-generated theorems (`macro "mk_main" => ...`) are audited identically in both `audit` and `diff`.
- **Native kernel `MetaM` vacuity probe (`Extract.lean`, `dynamic_probes.py`)**: Added direct `Meta.deltaExpand` + `Meta.check` vacuity checking for macro-generated / hygienic local definitions without string round-tripping.
- **Proof-trust digest (`LSG210`) & meta-IO blocking (`Extract.lean`, `ir.py`, `pipeline.py`, `config.py`)**: Added `compute_trust_digest` to catch proof regressions to `sorry` (`LSG210 CRITICAL`) or untrusted axioms without signature changes; blocked `run_elab` / `run_tac` / `elab` / `initialize` with a trusted BASE-branch `allow_metaprogramming` opt-in; recycled workers after security violations.

## [1.1.6] - 2026-12-27

### Diff Anti-Collapse, Worker IPC Isolation & Vacuity Hardening
- **Blocked `True ↔ True` diff collapse & PR-added inline ignores (`equiv.py`, `pipeline.py`, `config.py`)**: Prevented replacing a provable theorem with an unrelated provable theorem from passing `diff` as `EQUIVALENT`, and ignored PR-added `-- lean-faith: ignore` directives (`LSG017 CRITICAL`).
- **Authenticated worker IPC & file-affinity routing (`Extract.lean`, `lean_runner.py`)**: Added per-session 256-bit token + 128-bit request ID + byte-length framed `__LF_FRAME__:` IPC with isolated stdout/stdin during untrusted elaboration, Win32 Job Object kill-on-close, optional `bwrap` sandbox, and `fileEnvCache` affinity routing.
- **Blocked `run_cmd`/`run_meta` & expanded vacuity behind custom `def`/`let`/nested `structure` (`Extract.lean`, `dynamic_probes.py`)**.

## [1.1.5] - 2026-12-27

### Performance (Persistent In-RAM Kernel Worker — 25x–150x Multi-File Speedup)
- **Persistent JSONL Kernel Worker (`Extract.lean --mode worker` + `lean_runner.py` + `dynamic_probes.py`)**:
  - Eliminated repeated OS process spawns, `Init`/stdlib `.olean` reloads, and target-file re-elaboration across Layer 0 extraction, Layer 2 dynamic probes, `equiv`, and `diff`.
  - Added a **stdlib header-import `Environment` cache (`envCache`)** (re-enabling `enableInitializersExecution` before loading new headers and skipping local Lake module imports so `.olean`s never go stale) plus a **content-addressed 32-entry `fileEnvCache`** (`path|mtime_ns|size|sha256[:16]`) so Layer 2 probes elaborate directly on top of the exact `Environment` Layer 0 just produced in RAM.
  - Added a **lazy timeout-safe worker pool** per `lake_root` (`1` worker on 1-core CPUs, up to `min(3, cpu_count)` under parallel load), running under secret-scrubbed `_base_env()` with hard wall-clock timeout kill+respawn and `atexit` cleanup (opt-out via `LEAN_FAITH_NO_WORKER=1`).
  - Split lightweight `selectTargetDecls` from `runExtraction` (eliminating double `inspectDeclaration`), added `isSimpleConstType` fast-path in `ppVerifiedProbeExprStr`, removed redundant outer `grind` in `_make_vacuity_probe`, respected 1-core worker counts (`max(1, ...)`), switched default native binary cache to persistent `~/.cache/lean-faith`, and added thread-safe negative caching + `_build_tool_env()` for compiling bundled `Extract.lean`.
  - Measured impact on 26 `seed_cases` files (forced 1-core, full L0+L1+L2): **`3.04s` cold / `1.18s` warm** (`45 ms/file`, down from `83.52s` sequential on Windows and `155s` reported on 1-core); even under `lean --run` fallback: **`10.58s` cold / `1.57s` warm**; full 131-test Windows suite drops from `7m45s` → **`~1m15s`**.

## [1.1.4] - 2026-12-27

### CI-Gate Anti-Bypass & Security Hardening (P0–P2)
- **Audit `private theorem`, `def`/`abbrev`/`opaque` Prop proofs, and `example` (`Extract.lean` + `dynamic_probes.py`)**: Unwrapped `isPrivateName` via `privateToUserName` (while excluding auto-generated structure field projections via `env.isProjectionFn`), included non-instance `Prop`-typed `.defnInfo`/`.opaqueInfo` declarations, and captured `example` commands in-scope as synthetic `example@L<line>` declarations (CRLF-safe via `inputCtx.inputString`).
- **Lexer-safe inline suppressions & strict CI gate controls (`config.py` + `pipeline.py` + `cli.py` + `action.yml`)**:
  - Replaced line regex with a character-level Lean 4 lexer (`_split_lean_lines_lexer_aware`) so `-- lean-faith: ignore-file` inside single-/multi-line string literals or `/- ... -/` block comments has zero effect.
  - Added `--strict`, `--no-inline-ignore`, `--no-repo-config`, and `--allow-empty` across CLI and `action.yml`.
  - In `lean-faith diff`, PR edits weakening `lean-faith.toml` (`rules.disable`, severity downgrades, `paths.exclude`, `enable_plausible = false`) now emit **`CRITICAL LSG017`** (`H-ConfigWeakenedInPR`) and enforce `base_ref`'s trusted config.
  - Empty directories and exclude-all `paths.exclude` configs now fail with exit code `2` (never silent `0`) unless `--allow-empty` is explicitly passed.
- **Secret env scrubbing & `#eval` suppression (`lean_runner.py` + `Extract.lean`)**: Stripped sensitive env vars (`*_KEY`, `*_SECRET`, `*_TOKEN`, `*_PASSWORD`, `OPENAI_*`, `DEEPSEEK_*`, `GITHUB_TOKEN`, etc.) from every child `lean`/`lake`/`extract` subprocess, skipped `#eval` execution during extraction, neutralized `#eval` blocks in inlined probe contexts, and documented the Lean elaboration CI trust boundary in `README.md`.
- **Closed `diff` weakening, hollowed-definition, and deletion bypasses (`equiv.py` + `pipeline.py`)**:
  - **`LSG207` (`CRITICAL`)**: `check_diff_statement_preservation` compares `BASE` (`_LFBase`) vs `HEAD` (`_LFHead`) using each side's own definitions with separate `rfl` round-trip gates (zero `sorryAx` leakage), plus pointwise premise-strengthening, conclusion-weakening, and relevant-proof checks — catching weakened **true** theorems at default `--fail-on critical`.
  - **`LSG208` (`CRITICAL`)**: Detects deleted/renamed-away theorems in modified and deleted `.lean` files (`--diff-filter=AMDR`).
  - **`LSG209` (`CRITICAL`)**: Detects deleted or semantically altered/hollowed `def`/`abbrev`/`structure`/`inductive`/`axiom` declarations (including definition-only files).
- **Blocked `set_option debug.skipKernelTC true` (`LSG018`, `CRITICAL`, non-suppressible)**: Detects and strips `debug.skipKernelTC` (including `... in ...` and macro-mutated scopes) during extraction, blocking forged `False` → `2 + 2 = 5` proofs.
- **Vacuity behind custom `def`, `structure`, nested `structure`, `Subtype`, and `Fin 0` (`dynamic_probes.py`)**: Unfolds local `def`s and destructures 1-/2-level `structure` fields, `Subtype`, `Fin`, and `Empty` binders inside Layer 2 vacuity and falsifiability probes.
- **Bundled `seed_cases` for out-of-repo `lean-faith bench` (`pyproject.toml` + `cli.py`)**: Packaged `benchmarks/seed_cases` into the wheel (`lean_faith/_seed_cases`) with automatic resolution from CWD, editable checkout, or installed wheel.

## [1.1.3] - 2026-12-27

### Reliability & Core Audit Guarantees (P0)
- **Fixed GitHub Action invocation (`action.yml`)**: Replaced invalid `uv run --from "${{ github.action_path }}"` (exit code 2 on `uv 0.13.x`) with `uv tool run --from "${{ github.action_path }}"`, defaulted empty `target` to `.`, set `enable-cache: false` on `astral-sh/setup-uv` to eliminate spurious cache-glob warnings in pure-Lean repos, and added an end-to-end `action-smoke` composite-action CI job (`uses: ./`, `no-llm: "true"`, `post-pr-comment: "false"`) in `.github/workflows/ci.yml`.
- **Two-Layer Kernel Round-Trip Safety Net & Full Type Preservation (`Extract.lean` + `dynamic_probes.py` + `pipeline.py` + `equiv.py`)**:
  - Enabled `pp.numericTypes true`, `pp.coercions.types true`, `pp.letVarTypes true`, `pp.funBinderTypes true`, and `pp.match false` in `probePpOpts` — fixing all three P0 type-loss bugs where `(2 : Int) - 3 < 0` / `UInt8` / `Fin` defaulted to `Nat` (false `CRITICAL LSG201`, missed `LSG202` on `(2 : Int) - 3 = 0`, and false `EQUIVALENT` on `diff` from `(2 : Int) - 3 ≠ 0` to `(2 : Nat) - 3 ≠ 0`).
  - **Layer A (Extraction-time `isDefEq` round-trip + auto-explicit fallback)**: `Extract.lean` re-parses and re-elaborates `probeType` and peeled binders in-process with `autoImplicit := false`, checking `Meta.isDefEq` against the true kernel `Expr` and automatically falling back to `pp.explicit true` / `pp.all true` whenever pretty syntax drops any type (e.g., `([] : List Int) = []`, `(none : Option UInt8) = none`).
  - **Layer B (Layer 2 kernel `rfl` definitional-equality gate)**: Every audited declaration in Layer 2 runs separate `(_lf_typeof @decl.{lvls}) = (probeType) := rfl` and peeled-type `rfl` assertions (zero `sorryAx` leakage into `_lf_vac`/`_lf_neg`); any mismatch immediately discards derived whole-statement verdicts and marks the declaration `INCOMPLETE (roundtrip_type_mismatch)`.
  - Updated `arith_witness.py`, `static_rules.py`, `dynamic_probes.py`, and `equiv.py` to handle typed literals `(5 : Nat)` / `(-10 : Int)` / `Fin (5 : Nat)`, added `UInt8`/`UInt*`/`Int*` boundary witnesses and `(revert _lf_h; decide)` for ground decidable `Int`/`UInt8`/`Fin` statements, and switched `diff` equivalence snapshots to verified `probeType`.
- **Capture-avoiding binder alpha-renaming, coercion-safe `probeType`, & `match` branch guards (`Extract.lean` + `dynamic_probes.py`)**: Alpha-renames shadowed binders (`a` → `a__lf1`) across `peelForallsNotSafe`, `scanExpr`, `Nat.casesOn`, and `Meta.getMatcherInfo?` match alternatives so inner shadowed variables can never capture outer guards. Renders `probeType`, binder domains, conclusion, and path conditions with `pp.match false` and `pp.coercions.types true` (fixing a `Fin 5` coercion re-elaboration false positive on `5 - i.val > 0`), injects `Fin.isLt` / `Subtype.property` hints for `Nat.sub`/`Div` guard probes, extracts pattern equalities (`n = k.succ`), and tracks `Or` right-branch negation (`¬ P`).
- **Per-site path-sensitive `Div` guard verification (`LSG002` & `LSG206`)**: Extended `DivSignal` with per-site `pathConds`, `localBinders`, and context-aware deduplication (`seenDiv`), verifying `denom ≠ 0` per site in Layer 2 (`omega`/`assumption`/`simp_all`) for `Nat`/`Int` and using path-sensitive syntactic checks for non-`Nat`/`Int` / `--no-probes` runs. Fixes `LSG002` and `machine_verified=True` `LSG206` false positives on `if b ≠ 0 then a / b ...`, `match b | 0 => ... | _ + 1 => a / b`, `a / (b + 1)`, transitive bounds, and `b < 0` on `Int`, while still catching shadowed unguarded division.
- **Never treat incomplete or skipped probes as `PASS`**: Added balanced declaration chunking (default 50 decls/chunk, configurable via `--probe-chunk-size` / `lean-faith.toml`), 1-core-friendly worker scaling (`min(4, cpu_count)`), timeout bisection down to singletons, partial `#print axioms` harvesting, total probe time budget (`--probe-total-timeout`), temp `.olean` precompilation reuse for standalone multi-chunk files (with automatic inline fallback when files define `private` declarations and stale `.olean` mtime invalidation in `resolve_compiled_module_name`), and per-probe line-range Lean error / `maxHeartbeats` detection. `--no-probes` renders `STATIC-ONLY` (never `PASS`) and applies sound per-site syntactic guard recognition for `Nat.sub` and `Div`.
- Added `probe_status` (`complete` / `incomplete` / `skipped`) and `incomplete_probes` across IR, Terminal, Markdown, JSON, SARIF (`LSG900` for incomplete probes, `LSG901` for elaboration errors), HTML, Blueprint JSON, `coverage` reports, and MCP outputs.
- Added `--fail-on-incomplete / --allow-incomplete` (default fail with distinct exit code `3` whenever `--fail-on != none`, synced in `action.yml`), refused caching incomplete/skipped verdicts in `VerdictCache`, and tightened `equiv.py` so partial timeouts/missing `#print axioms` always return `ERROR` (and replaced non-core tactic `tauto` with `contradiction`).
- **Per-site path-sensitive `Nat.sub` guard verification (`LSG001` & `LSG206`)**: Replaced the whole-declaration `hasNatOrderGuard` boolean with path-sensitive `scanExpr` tracking (`∀`/`→`, `P ∧ Q`, `P ∨ Q`, `ite`/`dite`, `Nat.casesOn`, and `match` branches) and context-aware deduplication (`seenNatSub`), verifying `b ≤ a` per site in Layer 2 via `omega`/`assumption`/`simp_all` and preserving dependent proof-term binders inside `LSG206` existential reachability goals.

### Detection, Performance & Cross-Module Hardening (P1–P2)
- **Fast (< 1ms) exact Lean-semantics Python arithmetic witness engine (`arith_witness.py`) + memoized axiom extraction + monotonicity-gated ablation**: Accelerates Layer 2 `LSG202` falsification and `LSG206` reachability using exact Lean 4 `Nat.sub` truncation (including mixed `Nat`/`Int` statements) and `Int` Euclidean `/`/`%` semantics — catching hard `k`-variable sum-constrained (`a + b + c < 40 → a * b * c < 1000`), difference-constrained (`a < b + 10 → a ≤ b`), modular (`n % 7 ≠ 3`), huge-literal (`> 10^6`), 5+ variable, mixed-sign `Int`, and large-bound reachability traps (`a > 50, b > 100`). Combined with shared transitive axiom memoization in `Extract.lean` and a sound monotonicity gate (`auto_gate`) for leave-one-out ablation on large files (`> 15` decls), 300-theorem end-to-end runtime drops from `190s` → **`29.6s` multi-core / `53.1s` simulated 1-core** with `0` incomplete probes.
- **Expanded non-numeric & polymorphic `LSG202` falsification**: Added boundary witnesses for `List`, `Option`, `Array`, `Prod (×)`, `Sum (⊕)`, `String`, `Char`, `Unit`, `Fin N`, custom nullary enum inductives (`BinderInfoIR.enumConstructors`), and polymorphic `{α : Type}` (`(α := Nat)`) declarations.
- **Cross-module hardening**:
  - Filtered compiler-generated auxiliary theorems (`*.sizeOf_spec`, `*.inj`, `*.injEq`, `*.noConfusion*`, `*.congr_simp`, `*.congr_eq`, `*.eq_*`) via `declRangeExt` (zero `LSG008` FPs across 415 theorems in `Init.Data.Option.Lemmas`).
  - Fixed `equiv.py` `_strip_leading_decl_wrapper` for typed binders (`theorem foo (n : Nat) : ...`) and Unicode declaration names, and skipped `.olean` import when `context_file` defines `private` declarations.
  - Fixed `dep_slicer.py` `_strip_theorem_proof_body` (skips strings, comments, `⦃⦄`) and `mutual ... end` scope tracking.
  - Fixed `providers.py` `extract_json_object` with `JSONDecoder.raw_decode` so braced math prose (`{x | x > 0}`) never breaks JSON parsing.
  - Fixed `config.py` `parse_inline_suppressions` for Unicode theorem names, multi-line `/-- ... -/` docstrings, and `namespace` isolation (`Foo.shared` no longer suppresses `Bar.shared`).
  - Fixed `witness_lifter.py` `_axioms_are_pure` (requires explicit `#print axioms`), Unicode witness assignments, namespace `open`, `probeType`, interleaved `Prop` placeholders, and `example` axiom checking.
  - Hardened `num_falsifier.py` AST sandbox against huge bit-shift (`<<`), `pow()` literal exponent, and sequence repetition DoS.
  - Fixed `pipeline.py` `_audit_joint_roots` probe-summary merging and per-root inline suppression matching.
  - Upgraded `lean/LeanFaithLinter.lean` with live IDE `LSG008`/`LSG009`/`LSG010` checks.
- **New rule `LSG016` (`warn`, `S-AutoImplicitVariable`)**: Detects `autoImplicit`-introduced variables (including multiple/Unicode vars) via column-accurate single-header dual-pass re-elaboration with `set_option autoImplicit false` (fast-skipped when file already disables `autoImplicit`; zero false positives on explicit `{α : Type}` and `variable` declarations).
- **Comparable benchmarks (`bench.py` & `README.md`)**: Added `all_misaligned` / `all_aligned` trivial baselines, per-error-category recall, deterministic 95% bootstrap CIs, project-grouped `--split dev|test|all` preventing project leakage, `--ablation static|kernel|llm|all`, and explicit calibration-corpus disclosure in `README.md`.

## [1.1.2] - 2026-12-25

### Benchmarks & Verification
- Replaced one-sided FP extrapolation on `LeanReviewBench` with a **full 197/197 `v1.1.2` evaluation (0 errors)** reporting both overall metrics (**86.0% Prec / 14.8% FPR / 72.6% Acc**, 19.8% `UNDECIDABLE` abstention) and selective metrics on decided cases (**80.4% Acc / 86.0% Prec / 79.6% Rec / 82.7% F1**, `n = 158`).
- Added a **30-case `ShadowBench` `shadow-gen` + `SA-Pass` / `SA-Pass_soft` empirical benchmark** achieving **30/30 (100.0%)** `SA-Pass` ground-truth agreement, **28/30 (93.3%)** first-try Lean 4 kernel completeness (`416` avg tokens/case), and `1.000` vs `0.561` mean `SA-Pass_soft` separation.

### Distribution & Ecosystem
- Added **Official MCP Registry** manifest (`server.json`, namespace `io.github.Inaccessible-Aleph/lean-faith`) + PyPI `mcp-name` verification marker in `README.md`, and promoted `mcp>=1.2.0` to core dependencies so `uvx lean-faith mcp` works zero-config out of the box.
- Added `lean/lakefile.toml` + `lean/lean-toolchain` so any Lean 4 / Mathlib 4 project can depend on `LeanFaithLinter` directly via `lake` (`subDir = "lean"`).
- Upgraded all GitHub Actions in `.github/workflows/` and `action.yml` to native Node.js 24 versions (`checkout@v7`, `cache@v6`, `upload-artifact@v7`, `download-artifact@v8`, `setup-uv@v10`) — eliminating all Node 20 deprecation warnings.
- Clarified `action.yml` top-level PR summary comment wording (`fix suggestions & review cone`) and wired `release.yml` to publish structured release notes automatically from `CHANGELOG.md`.

## [1.1.1] - 2026-12-25

- First official **PyPI** release via GitHub Actions OIDC Trusted Publishing with PEP 740 provenance attestations (`uvx lean-faith audit Foo.lean`, `pip install lean-faith`).
- Updated `README.md` primary install & MCP commands to PyPI (`uvx lean-faith`) with absolute GitHub source links.

## [1.1.0] - 2026-12-25

- **Multi-Root Joint Audit (`--roots`)**: Merge related declarations & shared Lean Compass review cones into a single joint Layer 3 verdict.
- **`FaithAlign` 3-State Abstention (`UNDECIDABLE` / `LSG304`)**: Report exact `missing_context` symbols when opaque external definitions prevent faithful judgment.
- **`LeanTrail` 5-State Paper/Blueprint Coverage (`lean-faith coverage`)**: Classify every paper/Blueprint item (`Formalized`, `Partial`, `Statement only`, `Blueprint only`, `Missing`) enriched with `LSG009`/`LSG010` TCB taint and export topological Agent task queues (`--export-tasks`).
- **ShadowBench `SA-Pass_soft` + `lean-faith shadow-gen`**: Continuous `[0, 1]` shadow score + LLM shadow drafting with Lean 4 kernel completeness verification.
- **Native Lean 4 IDE Linter (`lean/LeanFaithLinter.lean`)**: Zero-Mathlib VS Code Infoview live warnings for `LSG001`/`002`/`003`/`007`/`011`/`012`/`014`.
- **`formal-conjectures` Rules (`LSG015`)** + Unicode `ℝ≥0∞` complete-lattice exemption.

## [1.0.0] - 2026-12-25

- Real-world false-positive stress test across **18,025 production theorems** (Lean 4.34.1 stdlib + `google-deepmind/formal-conjectures` + 197 `LeanReviewBench` projects): `0.00% CRITICAL` FP.
- Full 197-case `LeanReviewBench` benchmark (0 errors) + 50-case cross-provider Held-Out Public Suite (`OpenAI` & `DeepSeek`).
- Upgraded `lean-faith equiv --shadow` to full ShadowBench `SA-Pass` semantics.

## [0.9.1] - 2026-12-25

- **Lean Compass Asymmetric Review-Cone Slicer** (`-94.5%` pruned across 194 real projects, 3,012 kernel-verified theorems pruned).
- Deep `verso-blueprint` integration (`lake exe vbp query metadata` + `--blueprint-out` node-grouped JSON export).

## [0.9.0] - 2026-12-24

- `LSG010` TCB expansion & `@[csimp]`/`@[implemented_by]`/`@[extern]`/`unsafe` axiom-smuggling audit + `lake comparator`/`nanoda` independent Rust kernel gate.
- Declarative Guard-Aware Junk-Value Registry (`junk_registry.toml`, `LSG011`–`LSG014`, user-extensible `[[junk_values]]`).
- Kernel witness refutation lifting (`witness_lifter.py`, `LSG301`) + `--suggest-fix` minimal correction with L0–2 re-audit.

## [0.8.2] - 2026-12-24

- Hardened Layer 3b Windows sandbox with Win32 Job Object hard resource limits (256 MB memory, 15s CPU, anti-fork, `KILL_ON_JOB_CLOSE`).
- Hardened `release.yml` with least-privilege OIDC permissions and isolated `verify-wheel` job.
