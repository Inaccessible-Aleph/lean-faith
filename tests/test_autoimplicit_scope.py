"""C3 tests: scope-accurate `autoImplicit` detection and LSG016 observation contract."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from lean_faith.ir import Severity
from lean_faith.lean_runner import (
    _checkout_worker,
    extract_file_ir,
    file_cache_key,
    worker_enabled,
)
from lean_faith.pipeline import AuditConfig, audit_file
from lean_faith.static_rules import static_findings_to_check_batch

CLEAN = "theorem target (n : Nat) : n < n+1 := by omega\n"

pytestmark = [pytest.mark.slow, pytest.mark.skipif(
    shutil.which("lean") is None,
    reason="Lean 4 (`lean`) binary not available on PATH",
)]


@pytest.fixture
def source(tmp_path: Path) -> Path:
    p = tmp_path / "Test.lean"
    p.write_text(CLEAN, encoding="utf-8")
    return p


def _lsg016_by_decl(report) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for res in report.results:
        hits = [f.evidence or "" for f in res.findings if f.rule_id == "LSG016"]
        if hits:
            out[res.decl_name] = hits
    return out


def _lsg016_vars_from_probe(probe_output) -> dict[str, list[str]]:
    return {
        d.declName: list(d.astSignals.autoImplicitVars)
        for d in probe_output.declarations
        if d.astSignals.autoImplicitVars
    }


def test_autoimplicit_scope(source: Path) -> None:
    """Migrated R17-16 regression from bf8f641 review attachments."""
    source.write_text(
        "section\nset_option autoImplicit false\nend\n"
        "theorem value_typo (n : Nat) : n + m = m + n := Nat.add_comm n m\n",
        encoding="utf-8",
    )
    r = audit_file(source, AuditConfig(run_probes=False))
    assert not r.errors, r.errors
    assert any(f.rule_id == "LSG016" for d in r.results for f in d.findings)
    hits = _lsg016_by_decl(r)
    assert "value_typo" in hits
    assert any("m" in ev for ev in hits["value_typo"])


def test_comments_and_strings_do_not_disable_autoimplicit(tmp_path: Path) -> None:
    f = tmp_path / "CommentsAndStrings.lean"
    f.write_text(
        "-- set_option autoImplicit false\n"
        "/-\n"
        "set_option autoImplicit false\n"
        "-/\n"
        'def docNote : String := "set_option autoImplicit false"\n'
        "/-- Doc mentions set_option autoImplicit false -/\n"
        "theorem typo_after_comments (n : Nat) : n + m = m + n := Nat.add_comm n m\n",
        encoding="utf-8",
    )
    r = audit_file(f, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    assert not r.errors, r.errors
    hits = _lsg016_by_decl(r)
    assert hits == {"typo_after_comments": ["m"]}


def test_closed_section_restores_parent_scope_for_non_target_and_target_decls(tmp_path: Path) -> None:
    """Closing a `set_option autoImplicit false` section must not corrupt the outer `true` scope."""
    f = tmp_path / "SectionRestore.lean"
    f.write_text(
        "section\n"
        "set_option autoImplicit false\n"
        "theorem clean_in_off {α : Type} (x : α) : x = x := rfl\n"
        "end\n"
        "inductive UsesOuterAuto (x : α) : Type where\n"
        "  | mk\n"
        "theorem typo_after_end (n : Nat) : n + m = m + n := Nat.add_comm n m\n",
        encoding="utf-8",
    )
    r = audit_file(f, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    assert not r.errors, r.errors
    hits = _lsg016_by_decl(r)
    assert "clean_in_off" not in hits
    assert hits == {"typo_after_end": ["m"]}


def test_nested_scopes_and_parent_option_preservation(tmp_path: Path) -> None:
    f = tmp_path / "NestedScopes.lean"
    f.write_text(
        "set_option autoImplicit false\n"
        "theorem outer_off_before {α : Type} (x : α) : x = x := rfl\n"
        "section\n"
        "  section\n"
        "  set_option autoImplicit true\n"
        "  theorem inner_on (n : Nat) : n + m = m + n := Nat.add_comm n m\n"
        "  end\n"
        "  theorem middle_off_after {α : Type} (x : α) : x = x := rfl\n"
        "end\n"
        "theorem outer_off_after {α : Type} (x : α) : x = x := rfl\n",
        encoding="utf-8",
    )
    r = audit_file(f, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    assert not r.errors, r.errors
    hits = _lsg016_by_decl(r)
    assert hits == {"inner_on": ["m"]}


def test_local_in_disable_and_reenable(tmp_path: Path) -> None:
    f = tmp_path / "LocalIn.lean"
    f.write_text(
        "namespace Helper\n"
        "def idVal (x : Nat) : Nat := x\n"
        "end Helper\n"
        "set_option autoImplicit false in\n"
        "theorem local_off {α : Type} (x : α) : x = x := rfl\n"
        "theorem after_local_off (n : Nat) : n + a = a + n := Nat.add_comm n a\n"
        "set_option autoImplicit false\n"
        "set_option autoImplicit true in\n"
        "theorem local_on (n : Nat) : n + b = b + n := Nat.add_comm n b\n"
        "open Helper in\n"
        "set_option autoImplicit true in\n"
        "theorem nested_open_local_on (n : Nat) : idVal n + c = c + idVal n := Nat.add_comm (idVal n) c\n"
        "set_option autoImplicit false in\n"
        "set_option autoImplicit true in\n"
        "theorem chained_in_on (n : Nat) : n + d = d + n := Nat.add_comm n d\n"
        "theorem after_local_on {α : Type} (x : α) : x = x := rfl\n",
        encoding="utf-8",
    )
    r = audit_file(f, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    assert not r.errors, r.errors
    hits = _lsg016_by_decl(r)
    assert hits == {
        "after_local_off": ["a"],
        "local_on": ["b"],
        "nested_open_local_on": ["c"],
        "chained_in_on": ["d"],
    }


def test_file_level_disable_and_negative_typeclass_cases(tmp_path: Path) -> None:
    f_off = tmp_path / "FileOff.lean"
    f_off.write_text(
        "set_option autoImplicit false\n"
        "theorem clean_explicit {α : Type} (x : α) : x = x := rfl\n"
        "variable (k : Nat)\n"
        "theorem clean_var : k = k := rfl\n",
        encoding="utf-8",
    )
    r_off = audit_file(f_off, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    assert not r_off.errors, r_off.errors
    assert _lsg016_by_decl(r_off) == {}

    f_tc = tmp_path / "TypeclassNeg.lean"
    f_tc.write_text(
        "class HasOp (α : Type u) where\n"
        "  op : α → α\n"
        "theorem clean_tc [HasOp α] (x : α) : HasOp.op x = HasOp.op x := rfl\n"
        "theorem clean_explicit {α : Type} (x : α) : x = x := rfl\n"
        "variable (k : Nat)\n"
        "theorem clean_var : k = k := rfl\n"
        "theorem real_typo (n : Nat) : n + m = m + n := Nat.add_comm n m\n",
        encoding="utf-8",
    )
    r_tc = audit_file(f_tc, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    assert not r_tc.errors, r_tc.errors
    assert _lsg016_by_decl(r_tc) == {"real_typo": ["m"]}


def test_alternating_options_same_file_and_same_line(tmp_path: Path) -> None:
    f = tmp_path / "Alternating.lean"
    f.write_text(
        "theorem on1 (n : Nat) : n + m1 = m1 + n := Nat.add_comm n m1\n"
        "set_option autoImplicit false\n"
        "theorem off1 {α : Type} (x : α) : x = x := rfl\n"
        "set_option autoImplicit true\n"
        "theorem on2 (n : Nat) : n + m2 = m2 + n := Nat.add_comm n m2\n"
        "set_option autoImplicit false in\n"
        "theorem off2 {α : Type} (x : α) : x = x := rfl\n"
        "theorem on3 (n : Nat) : n + m3 = m3 + n := Nat.add_comm n m3\n"
        "section set_option autoImplicit false end "
        "theorem same_line_typo (n : Nat) : n + m4 = m4 + n := Nat.add_comm n m4\n",
        encoding="utf-8",
    )
    r = audit_file(f, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    assert not r.errors, r.errors
    assert _lsg016_by_decl(r) == {
        "on1": ["m1"],
        "on2": ["m2"],
        "on3": ["m3"],
        "same_line_typo": ["m4"],
    }


def test_worker_consecutive_requests_no_leak(tmp_path: Path) -> None:
    if not worker_enabled():
        pytest.skip("Persistent Lean worker disabled")

    f_off = tmp_path / "WOff.lean"
    f_off.write_text(
        "set_option autoImplicit false\n"
        "theorem off_ok {α : Type} (x : α) : x = x := rfl\n",
        encoding="utf-8",
    )
    f_sec = tmp_path / "WSec.lean"
    f_sec.write_text(
        "section\nset_option autoImplicit false\nend\n"
        "theorem sec_typo (n : Nat) : n + m = m + n := Nat.add_comm n m\n",
        encoding="utf-8",
    )
    f_alt = tmp_path / "WAlt.lean"
    f_alt.write_text(
        "theorem a_on (n : Nat) : n + x1 = x1 + n := Nat.add_comm n x1\n"
        "set_option autoImplicit false\n"
        "theorem a_off {α : Type} (x : α) : x = x := rfl\n"
        "set_option autoImplicit true in\n"
        "theorem a_local_on (n : Nat) : n + x2 = x2 + n := Nat.add_comm n x2\n",
        encoding="utf-8",
    )
    f_clean = tmp_path / "WClean.lean"
    f_clean.write_text(
        "class Box (α : Type u) where val : α\n"
        "theorem box_ok [Box α] : (Box.val : α) = Box.val := rfl\n",
        encoding="utf-8",
    )

    with _checkout_worker(None) as worker:
        assert worker is not None, "Expected persistent Lean worker"
        results = []
        for path in (f_off, f_sec, f_alt, f_clean, f_sec):
            resp, _elapsed_ms, timed_out = worker.request(
                {
                    "op": "extract",
                    "file": str(path.resolve()),
                    "fileKey": file_cache_key(path),
                    "extraStdlib": [],
                    "allowMetaExec": False,
                },
                timeout_s=60.0,
            )
            assert not timed_out, path.name
            assert resp is not None and resp.get("ok"), (path.name, resp)
            decls = {
                d["declName"]: d["astSignals"]["autoImplicitVars"]
                for d in resp["declarations"]
                if d.get("astSignals", {}).get("autoImplicitVars")
            }
            results.append(decls)

    assert results == [
        {},
        {"sec_typo": ["m"]},
        {"a_on": ["x1"], "a_local_on": ["x2"]},
        {},
        {"sec_typo": ["m"]},
    ]


def test_lsg016_maps_to_observed_without_proof_receipt(source: Path) -> None:
    source.write_text(
        "section\nset_option autoImplicit false\nend\n"
        "theorem value_typo (n : Nat) : n + m = m + n := Nat.add_comm n m\n",
        encoding="utf-8",
    )
    r = audit_file(source, AuditConfig(run_probes=False, run_llm=False, enable_plausible=False))
    assert not r.errors, r.errors
    res = next(d for d in r.results if d.decl_name == "value_typo")
    lsg016 = [f for f in res.findings if f.rule_id == "LSG016"]
    assert len(lsg016) == 1 and lsg016[0].severity == Severity.WARN

    po = extract_file_ir(source)
    assert po.ok
    assert _lsg016_vars_from_probe(po) == {"value_typo": ["m"]}

    batch = static_findings_to_check_batch(
        check_id="chk:static:test",
        target_id="decl:value_typo",
        findings=lsg016,
        context_digest="sha256:" + "0" * 64,
    )
    assert len(batch.evidence) == 1
    ev = batch.evidence[0]
    assert ev.verification == "observed"
    assert ev.proof is None
