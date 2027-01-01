"""Unit tests for IR, fingerprinting, de-aliasing, static rules, cache, reports, and witness gate."""

from __future__ import annotations

import json
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import pytest

from lean_faith.cache import VerdictCache
from lean_faith.ir import (
    AstSignals,
    AuditReport,
    BinderInfoIR,
    DeclIR,
    DivSignal,
    LLMVerdict,
    LocalDefIR,
    Severity,
    compute_fingerprint,
    render_dealiased_declaration,
)
from lean_faith.llm_auditor import run_llm_audit
from lean_faith.report import render_markdown, render_sarif
from lean_faith.spec_resolver import resolve_spec
from lean_faith.static_rules import evaluate_static_rules


def test_fingerprint_is_proof_body_immune() -> None:
    d1 = DeclIR(declName="Foo.bar", kind="theorem", usesSorry=True, prettyType="∀ n : Nat, n = n")
    d2 = DeclIR(declName="Foo.bar", kind="theorem", usesSorry=False, prettyType="∀  n : Nat,\n n = n")
    assert compute_fingerprint(d1, "Every n equals n") == compute_fingerprint(d2, "Every n equals n")
    assert compute_fingerprint(d1, "Spec A") != compute_fingerprint(d1, "Spec B")


def test_dealiasing_masks_local_def_names() -> None:
    decl = DeclIR(
        declName="Demo.thm",
        kind="theorem",
        prettyType="∀ n : Nat, IsPrime n → n ≥ 2",
        localDefs=[
            LocalDefIR(
                name="Demo.IsPrime",
                alias="LocalDef_1",
                kind="def",
                prettyType="Nat → Prop",
                prettyBody="fun n => n ≥ 2",
                shadowsStandard=True,
            )
        ],
    )
    sig, defs = render_dealiased_declaration(decl, dealias=True)
    assert "IsPrime" not in sig
    assert "LocalDef_1" in sig
    assert defs[0].startswith("def LocalDef_1 :")


def test_static_rules_suppress_complete_lattice_and_nonzero_literal() -> None:
    decl = DeclIR(
        declName="Demo.safe",
        kind="theorem",
        prettyType="∀ (s : Set ENNReal) (n : Nat), sSup s = sSup s ∧ n / 2 ≤ n",
        astSignals=AstSignals(
            divExprs=[
                DivSignal(
                    domainType="Nat",
                    denomPretty="2",
                    isNonzeroLiteral=True,
                    exprPretty="n / 2",
                )
            ],
            unboundedSupInf=["sSup"],
            hasSupBoundHyp=False,
        ),
    )
    findings = evaluate_static_rules(decl)
    assert all(f.rule_id != "LSG002" for f in findings)
    sup_findings = [f for f in findings if f.rule_id == "LSG003"]
    assert len(sup_findings) == 1
    assert sup_findings[0].severity == Severity.INFO


def test_static_rules_catch_unbounded_real_ssup() -> None:
    decl = DeclIR(
        declName="Demo.bad_sup",
        kind="theorem",
        prettyType="∀ (s : Set Real), sSup s ≤ 1",
        astSignals=AstSignals(unboundedSupInf=["sSup"], hasSupBoundHyp=False),
    )
    findings = evaluate_static_rules(decl)
    assert any(f.rule_id == "LSG003" and f.severity == Severity.HIGH for f in findings)


def test_static_rules_skip_unused_proof_hyps_when_sorry() -> None:
    decl = DeclIR(
        declName="Demo.stub",
        kind="theorem",
        usesSorry=True,
        prettyType="∀ (n : Nat), n > 0 → n > 0",
        binders=[
            BinderInfoIR(name="n", prettyType="Nat", isProp=False, isInstance=False, binderKind="default"),
            BinderInfoIR(name="h", prettyType="n > 0", isProp=True, isInstance=False, binderKind="default"),
        ],
        astSignals=AstSignals(unusedProofHyps=["h"]),
    )
    findings = evaluate_static_rules(decl)
    assert all(f.rule_id != "LSG005" for f in findings)


def test_spec_resolver_priority_chain(tmp_path: Path) -> None:
    lean_file = tmp_path / "Foo.lean"
    lean_file.write_text("", encoding="utf-8")
    spec_file = tmp_path / "spec.md"
    spec_file.write_text("## my_thm\nEvery positive integer is at least 1.\n", encoding="utf-8")

    decl = DeclIR(
        declName="Pkg.my_thm",
        kind="theorem",
        prettyType="∀ n, n > 0 → n ≥ 1",
        docstring="Docstring fallback",
    )
    text, src = resolve_spec(decl, lean_file, explicit_spec_path=spec_file)
    assert text == "Every positive integer is at least 1."
    assert src == "spec:spec.md#section"

    # Fallback to docstring when no explicit spec exists
    text2, src2 = resolve_spec(decl, lean_file)
    assert text2 == "Docstring fallback"
    assert src2 == "docstring"

    # Blueprint LaTeX block matching
    bp_dir = tmp_path / "blueprint"
    bp_dir.mkdir()
    (bp_dir / "main.tex").write_text(
        r"\begin{theorem}\label{t1}\lean{Pkg.my_thm}If $n > 0$ then $n \ge 1$.\end{theorem}",
        encoding="utf-8",
    )
    text3, src3 = resolve_spec(decl, lean_file)
    assert "If $n > 0$" in (text3 or "")
    assert src3 == "blueprint:main.tex"


def test_verdict_cache_roundtrip(tmp_path: Path) -> None:
    cache = VerdictCache(tmp_path / "cache")
    v = LLMVerdict(
        ran=True,
        model="gpt-4.1-mini",
        blind_translation="For all n, n = n.",
        verdict="ALIGNED",
        prompt_tokens=500,
        completion_tokens=100,
    )
    cache.put("sha256:abc", v)
    loaded = VerdictCache(tmp_path / "cache").get("sha256:abc")
    assert loaded is not None
    assert loaded.cached is True
    assert loaded.prompt_tokens == 0
    assert loaded.verdict == "ALIGNED"


def test_llm_auditor_downgrades_unwitnessed_claim(tmp_path: Path) -> None:
    lean_file = tmp_path / "Demo.lean"
    lean_file.write_text("theorem t (n : Nat) : n = n := rfl\n", encoding="utf-8")
    decl = DeclIR(declName="t", kind="theorem", prettyType="∀ n : Nat, n = n")

    responses = [
        ({"blind_translation": "For every natural number n, n equals n."}, 120, 40),
        (
            {
                "verdict": "MISFORMALIZED",
                "sci_category": "S-StyleNit",
                "summary": "Vague stylistic concern without counterexample.",
                "diverging_witness": {"object_description": ""},
            },
            200,
            60,
        ),
    ]

    with (
        patch("lean_faith.llm_auditor._call_openai_json", side_effect=responses),
        patch.dict("sys.modules", {"openai": SimpleNamespace(OpenAI=lambda **_: object())}),
    ):
        verdict, findings = run_llm_audit(
            decl=decl,
            file_path=lean_file,
            spec_text="Every natural number equals itself.",
            prior_findings=[],
            api_key="test-key",
        )

    assert verdict.verdict == "MISFORMALIZED"
    assert len(findings) == 1
    assert findings[0].rule_id == "LSG303"
    assert findings[0].severity == Severity.INFO


def test_sarif_and_markdown_rendering() -> None:
    report = AuditReport(target="Demo.lean", lean_version="4.34.1")
    md = render_markdown(report)
    assert "lean-faith" in md
    sarif = json.loads(render_sarif(report))
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["tool"]["driver"]["name"] == "lean-faith"


def test_cascading_router_and_snake_case_blueprint_slicing(tmp_path: Path) -> None:
    from lean_faith.bench import _slice_informal_spec
    from lean_faith.llm_auditor import _should_escalate

    # snake_case normalization finds `\lean{linearized_metric_carleson}` for `LinearizedMetricCarleson`
    big_tex = ("filler " * 2000) + (
        r"\begin{theorem}\label{t}\lean{linearized_metric_carleson}"
        "Linearized metric Carleson bound holds."
        r"\end{theorem}"
    ) + (" tail" * 2000)
    sliced = _slice_informal_spec(big_tex, "LinearizedMetricCarleson", max_chars=500)
    assert "Linearized metric Carleson bound holds." in sliced
    assert len(sliced) <= 500

    # Cascading router escalates on clause contradiction or flagged verdict, skips clean short ALIGNED
    short_decl = DeclIR(declName="simple", kind="theorem", prettyType="∀ n : Nat, n = n")
    assert _should_escalate(short_decl, "ALIGNED", {"clause_checks": [{"status": "MATCH"}]}, "gpt-5.5", "gpt-5.4-mini") is False
    assert _should_escalate(short_decl, "ALIGNED", {"clause_checks": [{"status": "MISMATCH"}]}, "gpt-5.5", "gpt-5.4-mini") is True
    assert _should_escalate(short_decl, "MISFORMALIZED", {}, "gpt-5.5", "gpt-5.4-mini") is True
    assert _should_escalate(short_decl, "MISFORMALIZED", {}, None, "gpt-5.4-mini") is False


def test_compact_lean_for_llm_preserves_defs_strips_helper_proofs() -> None:
    from lean_faith.ir import compact_lean_for_llm

    raw = """
import Mathlib.A
import Mathlib.B
import Mathlib.C
import Mathlib.D
import Mathlib.E
import Mathlib.F

/-- A docstring that leaks intent -/
def MyHelper (n : Nat) : Prop := n ≥ 2

theorem aux_lemma (n : Nat) : n + 0 = n := by
  have h1 := rfl
  simp [h1]

theorem target_thm (n : Nat) : MyHelper n → n ≥ 2 := sorry
"""
    comp = compact_lean_for_llm(raw, strip_docstrings=True)
    assert "leaks intent" not in comp
    assert "+1 more" in comp
    assert "def MyHelper (n : Nat) : Prop := n ≥ 2" in comp
    assert ":= <proof>" in comp
    assert "have h1 := rfl" not in comp
    assert "theorem target_thm" in comp


def test_project_dep_closure_slicer_ignores_unrelated_files(tmp_path: Path) -> None:
    from lean_faith.dep_slicer import extract_project_dep_closure

    formal = tmp_path / "formal"
    (formal / "dep").mkdir(parents=True)
    # Unrelated file mentioning "binding" in a comment (must NOT hijack target match!)
    (formal / "dep" / "Noise.lean").write_text(
        "/-- Comment mentioning binding -/\ndef UnrelatedNoise : Nat := 12345\n",
        encoding="utf-8",
    )
    # Real definition referenced by target
    (formal / "dep" / "CoreDef.lean").write_text(
        "namespace KZG\ndef HelperPoly (n : Nat) : Nat := n + 1\nend KZG\n",
        encoding="utf-8",
    )
    (formal / "Main.lean").write_text(
        "namespace KZG.CommitmentScheme\ntheorem binding (n : Nat) : HelperPoly n > 0 := by omega\nend KZG.CommitmentScheme\n",
        encoding="utf-8",
    )

    out = extract_project_dep_closure(formal, tmp_path, "KZG.CommitmentScheme.binding", max_chars=4000)
    assert out is not None
    assert "theorem binding" in out
    assert "def HelperPoly" in out
    assert "UnrelatedNoise" not in out


def test_dep_slicer_preserves_multiline_variables_unicode_and_primes(tmp_path: Path) -> None:
    from lean_faith.dep_slicer import extract_project_dep_closure

    formal = tmp_path / "formal"
    (formal / "dep" / "Pkg").mkdir(parents=True)

    # Unrelated file with a colliding single-letter `F` and stdlib-like `init`
    (formal / "dep" / "Other").mkdir(parents=True)
    (formal / "dep" / "Other" / "Junk.lean").write_text(
        "def F : Nat := 999\ndef init : Nat := 0\n",
        encoding="utf-8",
    )

    # Deep Unicode + trailing-prime definition chain (> 4 hops)
    (formal / "dep" / "Pkg" / "Psi.lean").write_text(
        "def h : Nat := 128\ndef ψI : Nat := h\ndef ψT' : Nat := ψI\n",
        encoding="utf-8",
    )
    (formal / "dep" / "Pkg" / "Core.lean").write_text(
        "import Pkg.Psi\n"
        "def J₁' (x : Nat) : Nat := ψT' + x\n"
        "def b' (x : Nat) : Nat := J₁' x\n"
        "def Eπ (x : Nat) : Nat := b' x\n",
        encoding="utf-8",
    )
    (formal / "Main.lean").write_text(
        "import Pkg.Core\n"
        "variable {G G' : Type*} [AddCommGroup G]\n"
        "  [Module (ZMod 2) G] [Module (ZMod 2) G']\n"
        "theorem target_thm (x : Nat) (init := 0) : Eπ x = 128 + x := sorry\n",
        encoding="utf-8",
    )

    out = extract_project_dep_closure(formal, tmp_path, "target_thm", max_chars=8000, max_depth=10)
    assert out is not None
    # Multiline variable continuation preserved
    assert "[Module (ZMod 2) G] [Module (ZMod 2) G']" in out
    # Full Unicode + subscript + trailing-prime transitive closure preserved
    for sym in ("def Eπ", "def b'", "def J₁'", "def ψT'", "def ψI", "def h"):
        assert sym in out, f"Missing {sym} in:\n{out}"
    # Unimported colliding `F` and named-arg `init` excluded
    assert "def F : Nat" not in out
    assert "def init : Nat" not in out


def test_dep_slicer_section_scoping_and_variable_type_closure(tmp_path: Path) -> None:
    from lean_faith.dep_slicer import extract_project_dep_closure

    formal = tmp_path / "formal"
    (formal / "dep").mkdir(parents=True)
    (formal / "dep" / "Packing.lean").write_text(
        "structure MyPacking (d : Nat) where\n  radius : Nat\n",
        encoding="utf-8",
    )
    (formal / "Main.lean").write_text(
        "import Packing\n"
        "variable {d : Nat} (hne : d > 0)\n"
        "section ClosedHelper\n"
        "variable (leaked_var : Nat)\n"
        "end ClosedHelper\n"
        "section TargetSec\n"
        "variable {P : MyPacking d}\n"
        "include hne in\n"
        "theorem main_thm : P.radius ≥ 0 := sorry\n"
        "end TargetSec\n",
        encoding="utf-8",
    )

    out = extract_project_dep_closure(formal, tmp_path, "main_thm", max_chars=4000)
    assert out is not None
    # Top-level variable preserved, closed-section variable NOT leaked, variable type pulled into closure
    assert "variable {d : Nat} (hne : d > 0)" in out
    assert "leaked_var" not in out
    assert "structure MyPacking" in out


@pytest.mark.slow
def test_numeric_falsifier_sandbox_guard_and_execution() -> None:
    from lean_faith.num_falsifier import (
        execute_sandboxed_python,
        should_run_numeric_check,
        validate_python_sandbox_ast,
    )

    # Trigger gate requires analytic constructs AND >= 3 local defs
    simple_code = "theorem foo (n : Nat) : n + 0 = n := sorry"
    assert should_run_numeric_check(simple_code) is False

    analytic_chain = (
        "def f1 (x : ℝ) := Real.exp x\n"
        "def f2 (x : ℝ) := ∫ t in (0 : ℝ)..1, f1 t\n"
        "def f3 (x : ℝ) := f2 x + 1\n"
        "theorem bad : f3 0 = 0 := sorry\n"
    )
    assert should_run_numeric_check(analytic_chain) is True

    # Sandbox AST guard blocks unsafe imports, builtins, dunder escapes, and power-tower DoS
    for unsafe_script in [
        "import os\nprint(os.getcwd())",
        "import subprocess\nsubprocess.run(['dir'])",
        "open('secret.txt', 'w').write('x')",
        "print(().__class__.__bases__)",
        "eval('1+1')",
        "x = 2 ** 3 ** 4",
        "x = 2 ** 50000",
        "global x",
    ]:
        ok, _ = validate_python_sandbox_ast(unsafe_script)
        assert ok is False

    # Safe pure-Python numerical script executes cleanly inside locked-down `-I -S` sandbox
    safe_script = (
        "import json, math\n"
        "lhs = sum(math.exp(i / 200.0) / 200.0 for i in range(200)) + 1.0\n"
        "print(json.dumps({'verdict': 'FALSIFIED', 'converged': True, 'residual': abs(lhs - 0.0)}))\n"
    )
    parsed, err = execute_sandboxed_python(safe_script, timeout_s=5.0)
    assert err == ""
    assert parsed is not None
    assert parsed["verdict"] == "FALSIFIED"
    assert parsed["converged"] is True
    assert parsed["residual"] > 2.0

    # Hard memory cap (256 MB via Win32 Job Object on Windows / RLIMIT_AS on POSIX) rejects OOM bomb
    oom_script = (
        "import json\n"
        "big = [0] * 50_000_000\n"
        "print(json.dumps({'verdict': 'CONSISTENT', 'len': len(big)}))\n"
    )
    oom_parsed, oom_err = execute_sandboxed_python(oom_script, timeout_s=10.0)
    assert oom_parsed is None
    assert oom_err != ""

    # Hard wall-clock timeout kills infinite loops cleanly
    hang_script = "while True:\n    pass\n"
    hang_parsed, hang_err = execute_sandboxed_python(hang_script, timeout_s=1.0)
    assert hang_parsed is None
    assert "timed out" in hang_err.lower()


def test_multi_provider_inference_and_json_extraction() -> None:
    from lean_faith.providers import (
        ProviderLLMClient,
        call_provider_json,
        extract_json_object,
        infer_provider,
    )

    assert infer_provider("gpt-5.4-mini") == ("openai", "gpt-5.4-mini")
    assert infer_provider("claude-sonnet-4-5") == ("anthropic", "claude-sonnet-4-5")
    assert infer_provider("gemini-2.5-pro") == ("gemini", "gemini-2.5-pro")
    assert infer_provider("deepseek-reasoner") == ("deepseek", "deepseek-reasoner")
    assert infer_provider("ollama/qwen3:32b") == ("ollama", "qwen3:32b")
    assert infer_provider("my-local-model", base_url="http://localhost:8000/v1") == (
        "openai-compat",
        "my-local-model",
    )

    # Robust JSON extraction through `<think>` tags and markdown fences
    raw = '<think>internal reasoning</think>\n```json\n{"verdict": "ALIGNED", "confidence": 0.95}\n```'
    assert extract_json_object(raw) == {"verdict": "ALIGNED", "confidence": 0.95}

    # Ollama works with zero API keys configured
    client_ol, norm_ol = ProviderLLMClient.create("ollama/qwen3:32b")
    assert client_ol.provider == "ollama"
    assert norm_ol == "qwen3:32b"

    # Mock native Anthropic Messages API & Gemini native REST API (header auth, never query string)
    client_ant, _ = ProviderLLMClient.create("claude-sonnet-4-5", api_key="test-ant-key")
    with patch(
        "lean_faith.providers._http_post_json",
        return_value={
            "content": [{"type": "text", "text": '```json\n{"verdict": "ALIGNED"}\n```'}],
            "usage": {"input_tokens": 111, "output_tokens": 22},
        },
    ) as mock_post:
        out, in_t, out_t = call_provider_json(client_ant, "claude-sonnet-4-5", "sys", "usr")
        assert out == {"verdict": "ALIGNED"}
        assert (in_t, out_t) == (111, 22)
        called_url, called_headers = mock_post.call_args[0][0], mock_post.call_args[0][1]
        assert called_url.endswith("/messages")
        assert called_headers["x-api-key"] == "test-ant-key"

    client_gem, _ = ProviderLLMClient.create("gemini-2.5-pro", api_key="test-gem-key")
    with patch(
        "lean_faith.providers._http_post_json",
        return_value={
            "candidates": [{"content": {"parts": [{"text": '{"verdict": "MISFORMALIZED"}'}]}}],
            "usageMetadata": {"promptTokenCount": 200, "candidatesTokenCount": 40},
        },
    ) as mock_post:
        out, in_t, out_t = call_provider_json(client_gem, "gemini-2.5-pro", "sys", "usr")
        assert out == {"verdict": "MISFORMALIZED"}
        assert (in_t, out_t) == (200, 40)
        called_url, called_headers = mock_post.call_args[0][0], mock_post.call_args[0][1]
        assert "key=" not in called_url
        assert called_headers["x-goog-api-key"] == "test-gem-key"


def test_ir_shared_constants_match_pipeline_and_preserve_v1_contract() -> None:
    from lean_faith.ir import FOUNDATIONAL_AXIOMS, NON_SUPPRESSIBLE_RULES, DynamicProbeSummary
    from lean_faith.pipeline import _NON_SUPPRESSIBLE_RULES

    assert frozenset({"propext", "Classical.choice", "Quot.sound"}) == FOUNDATIONAL_AXIOMS
    assert NON_SUPPRESSIBLE_RULES == _NON_SUPPRESSIBLE_RULES

    summary = DynamicProbeSummary(ran=True, probe_status="incomplete", incomplete_reasons=["timeout"])
    assert summary.model_dump()["incomplete_reasons"] == ["timeout"]
    rep = AuditReport(target="Sample.lean")
    assert "schema_version" not in rep.model_dump()
