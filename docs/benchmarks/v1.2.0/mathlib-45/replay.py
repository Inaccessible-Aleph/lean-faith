"""Check a local, unpacked Mathlib control archive with the published 1.2.0 package."""

import csv
import hashlib
import json
import sys
from collections import Counter
from importlib.metadata import version
from pathlib import Path

from lean_faith.bench_manifest import compute_cases_digest
from lean_faith.bench_metrics import compare_canonical_runs, summarize_canonical_run_from_checkpoint


def replay(root: Path) -> None:
    if version("lean-faith") != "1.2.0" or not __debug__:
        raise SystemExit("Use lean-faith 1.2.0 and enable Python assertions")
    public = Path(__file__).parent
    data = root / "held/formal"
    for name in ("manifest.json", "cases.jsonl"):
        assert (public / name).read_bytes() == (data / "frozen" / name).read_bytes()
    manifest = json.loads((public / "manifest.json").read_bytes())
    cases = [json.loads(line) for line in (public / "cases.jsonl").read_bytes().splitlines()]
    with (public / "ledger.csv").open(encoding="utf-8") as stream:
        ledger = list(csv.DictReader(stream))
    digest = compute_cases_digest(cases)
    assert digest == manifest["cases_digest"] and len(cases) == len(ledger) == 45
    runs = []
    for mode in ("static", "kernel"):
        experiment = json.loads((data / f"{mode}-path.json").read_bytes())
        run, summary = summarize_canonical_run_from_checkpoint(
            data / experiment, ordered_case_records=cases, expected_mode=mode,
            expected_experiment_key=manifest["experiments"][mode]["experiment_key"],
            expected_cases_digest=digest, dataset=manifest["dataset"], dataset_kind="mixed",
            flag_threshold="warn", strict=True, bootstrap_seed=2026,
        )
        assert summary.summary_allowed and not run.rejected_reuse
        for i, (case, row, result) in enumerate(zip(cases, ledger, run.results, strict=True), 1):
            assert case["pair_key"] == row["pair_key"] == result.pair_key
            assert case["input_verified"] and case["reusable"]
            assert row[mode] == result.terminal_status
            report = data / "raw" / mode / f"{i:02}" / "audit-0.json"
            assert hashlib.sha256(report.read_bytes()).hexdigest() == row[f"{mode}_sha256"]
        print(mode, Counter(r.terminal_status for r in run.results))
        runs.append(run)
    comparison = compare_canonical_runs(
        *runs, ordered_case_records=cases, left_cases_digest=digest, right_cases_digest=digest,
        left_experiment_key=runs[0].experiment_key, right_experiment_key=runs[1].experiment_key,
        left_flag_threshold="warn", right_flag_threshold="warn", require_artifact_provenance=True,
        seed=2026,
    )
    assert comparison.comparable and comparison.full_set_comparable
    assert comparison.overlap["common_count"] == 45
    print("Common scored", comparison.common_scored_comparison["n_common_scored"])


if __name__ == "__main__":
    replay(Path(sys.argv[1]))
