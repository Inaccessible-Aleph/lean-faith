# Reproducing the 1.2.0 tables

Both suites use the [published wheel](https://pypi.org/project/lean-faith/1.2.0/) on Windows with Python 3.12.10. SHA-256 `22271ce875f15ea8dc5e4b7ef24a783b880f06af330aed6722282bcb3372c7f9`. The installed package files were checked against the wheel. Local fixes were excluded. One process ran each case in sequence, with one Lean thread and no LLM calls.

## CSLib

The [45-file ledger](cslib-45.csv) fixes both sample order and source SHA-256 (Git blob contents, without line-ending conversion). To recover the selection from [CSLib](https://github.com/leanprover/cslib/tree/2fd7d7788ee10402f3598be5e1a4254e8b5dbee2), group the 356 Lean files under `Cslib/` by first subdirectory. Rank paths in each group by SHA-256 of UTF-8 `lf120-cslib-01`, a single LF, then the repository-relative POSIX path. Break ties by path. Take the first six per group or all if fewer. Include the one file directly under `Cslib/`. The SHA-256 of the 45 lexically sorted paths, each followed by LF, is `b1ca1f513d008cf8e2215f5b3e9c319d8d0f8eb8614aa07bff96a9a192834dae`.

The frozen checkout used Lean 4.38.0-rc2 and nine locked dependencies including Mathlib `b1ee8bcf24e20512d62217107815a6c0c632dcd4`. Existing Lean build products were available. Each file was independently compiled with `lake env lean -o OUTPUT FILE` before both audits. The static arm ran first on odd file numbers and second on even numbers. The outer limit was 600 seconds per command. For the static arm add `--no-probes` to the command below. Use a distinct output for each run.

```sh
lean-faith audit FILE --format v2 --no-llm --no-cache --no-numeric-check --fail-on warn --quiet --json-out REPORT
```

The [coverage table](cslib-coverage.csv) counts each file once per mode. The 40 and 5 file rows partition the sample by prior pilot exposure. Each effective finding counts once per report, so one declaration may contribute multiple findings. Required checks exclude disabled probes. The kernel arm includes static checks. A complete report can contain findings and an incomplete report can still hit the policy threshold.

After nine files, the runner recorded a separate timeout on `lean --version` and exited with code 75. A new process validated and skipped 27 records, repeated the version check and completed the remaining 108 records. A second restart skipped all 135. The injected fault is outside the table. Two read-only replays rebuilt the same summary using the release validator and policy. Copies with a missing report, duplicate slot, changed source digest or dangling evidence reference were rejected.

The old 1.1.9 summary contains 15 identical, pathless elaboration messages for 25 reported failures. The other ten failures have no retained message. The only explicit list of 15 paths is attached to the separate kernel sample. The ten domain counts agree with the new selection, but matching counts do not identify individual files. Neither the historical checkout nor the retained summary links a failed attempt to a path and stderr. The 25 individual causes remain unknown. This run tracks a new selection from the same commit.

## Mathlib 4 upstream controls

The [frozen manifest](mathlib-45/manifest.json) and [ordered case records](mathlib-45/cases.jsonl)
cover a separate upstream control set. The source is
[mathlib4 at d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Each reference requires the upstream source to remain byte-identical. All controls
are therefore assigned `aligned` by construction. No human assessed their mathematical
intent. Do not interpret the engine's confusion metrics as semantic performance.

The sampler inspected Git blobs between 651 and 2,200 bytes under Algebra,
Analysis, Combinatorics, Data, LinearAlgebra, Logic, MeasureTheory, Order and
Topology. Paths containing `Tactic` or `Crypto` were excluded. Sort repository-relative
paths by SHA-256 of UTF-8 `lf120-mathlib-control-v1`, LF and the path.
Take the first 45 files with a line matching `^(?:@\[[^\]]+\] )?(?:theorem|lemma) \w`,
excluding files containing the words `sorry`, `admit`, `unsafe`, `run_cmd`,
`initialize`, `axiom` or the commands `#eval`, `#check`, `#print`. This deliberately
selects small files with named statements. The [ledger](mathlib-45/ledger.csv)
links original paths to exact source and report hashes.

The serial driver used the unmodified release wheel, the pinned Lake dependencies,
the `all` split, seed 2026, and `warn`. Both modes used the same whole-file text as
the frozen source. The release mixed runner writes this text to `BenchCase.lean`.
The ledger therefore uses the case ID for the original path. Workers were recycled
every five cases. No model was enabled. The engine's `input_verified` field covers
the file and its locked imports. It does not independently certify compiled libraries.

To replay the five-state comparison, install the published 1.2.0 wheel in an isolated
environment and run the following from this repository with the unpacked evidence.

```sh
python -I docs/benchmarks/v1.2.0/mathlib-45/replay.py /path/to/unpacked-evidence
```

The script checks the frozen files and all report hashes, requires strict checkpoint
reuse and verifies the comparison against the original experiment keys. Keep the
evidence directory unchanged. The archive contains machine-specific paths and is
retained locally.

The verified archive is `mathlib-45-120-1489f592-verified.zip` (SHA-256
`58aa617cbbaf9a50b395f73f57a7f5084cc7e357ecf4f4c2d6c184799ee4e9cb`).
Its 615 entries include the published wheel, source blobs, per-arm raw reports,
attempt receipts, checkpoints, public tables, a replay script and `SHA256SUMS`.
The [summary](mathlib-45/summary.json) reports the five terminal states without
using the control labels to estimate semantic accuracy.

Case 43 is the only incomplete case in both arms. Its two `incomplete_error` messages
refer to the same source lines, 44 and 55. Both reports classify
`CommRingCat.isLocalHom_comp` and `isLocalHom_of_isIso` as `typeclass_instance`
exclusions and also flag those elaborated theorems as absent from the audit list.
The coverage guard and the exclusion list disagree. Both original reports and their
scores are preserved.

## Held-Out 50

The [pair ledger](heldout-50.csv) uses the unchanged `heldout_50_seed2026.json` sample, split `all`, seed 2026, threshold `warn`. The [summary](heldout-summary.json) records input and case digests and experiment identities. Lean 4.34.1 used locally built Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The eight-case preflight had separate manifests and checkpoints.

The release mixed runner passes `workers=None` during manifest construction. To enforce serial execution, an external driver called the installed `prepare_benchmark_cases`, `build_bench_manifest` with `workers=1`, `_evaluate_external_benchmark_item` and `ExperimentAttemptStore.commit_attempt` directly. The driver kept the original slices and labels. It recorded raw v2 reports separately from digest-only checkpoint artifacts.

**Checkpoint reuse failed.** The release function `summarize_canonical_run_from_checkpoint(strict=True)` rejects the 25 FormalRx inputs per arm marked unverified and non-reusable. The frozen sample has no explicit declaration root for these rows. The input flags were preserved. No cases were replaced.

**First-attempt scoring** used the original per-case returns. The offline driver checked each receipt and the matching unique committed artifact, verified its digest, and supplied the artifact reference and hash to `build_canonical_bench_run`. It then called `summarize_canonical_run(strict=True, require_artifact_provenance=True)`. The comparison used `compare_canonical_runs(require_artifact_provenance=True)`. Left is static, right is static plus kernel. Shared rows require both outcomes to be scored. Deltas are right minus left on the shared rows only. A null metric has no defined denominator. The positive class is misformalized. An unverified input remains in the ledger even if the tool returns a score. File coverage on CSLib has no equivalent gold labels.

Raw source snapshots, commands, reports, checkpoint artifacts and replay scripts are retained in a local archive. These public tables omit host paths and source text.
