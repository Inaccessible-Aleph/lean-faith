# Changelog

All notable changes to `lean-faith` are documented in this file.

## [Unreleased]

### Reliability & Core Audit Guarantees (P0)
- **Never treat incomplete probes or errors as `PASS`**: Added declaration chunking (default 20 decls/chunk, configurable via `--probe-chunk-size` / `lean-faith.toml`), timeout bisection down to singletons, partial `#print axioms` harvesting, total probe time budget (`--probe-total-timeout`), temp `.olean` precompilation reuse for standalone multi-chunk files, and per-probe line-range Lean error / `maxHeartbeats` detection.
- Added `probe_status` (`complete` / `incomplete` / `skipped`) and `incomplete_probes` across IR, Terminal, Markdown, JSON, SARIF (`LSG900`), HTML, Blueprint JSON, and MCP outputs.
- Added `--fail-on-incomplete / --allow-incomplete` (default fail with distinct exit code `3` whenever `--fail-on != none`, synced in `action.yml`), refused caching incomplete/skipped verdicts in `VerdictCache`, and tightened `equiv.py` so partial timeouts/missing `#print axioms` always return `ERROR`.
- **Per-site path-sensitive `Nat.sub` guard verification (`LSG001` & `LSG206`)**: Replaced the whole-declaration `hasNatOrderGuard` boolean with path-sensitive `scanExpr` tracking (`∀`/`→`, `P ∧ Q`, `ite`/`dite` then & else branches) and context-aware deduplication (`seenNatSub`), verifying `b ≤ a` per site in Layer 2 via `omega`/`assumption`/`simp_all` and including path conditions in `LSG206` reachability goals.

### Detection & Benchmarks (P1–P2)
- **Expanded falsification boundary values (`LSG202`)**: Extracted integer/natural literals `c` from premises and conclusion (`c - 1`, `c`, `c + 1`, non-negative for `Nat`), deterministically prioritized `0`/`1` under the 27-combination cap, and fixed `refine absurd (_lf_h ...) ?_ <;>` backtracking for hypotheses-guarded statements.
- **New rule `LSG016` (`warn`, `S-AutoImplicitVariable`)**: Detects `autoImplicit`-introduced variables via single-header dual-pass re-elaboration with `set_option autoImplicit false` (zero false positives on explicit `{α : Type}` and `variable` declarations; supports inline ignore and `lean-faith.toml`).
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
