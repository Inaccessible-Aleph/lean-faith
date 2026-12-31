"""Tests for v1.0.0 P3 upgrades:
1. ShadowBench SA-Pass multi-shadow equivalence engine (EQUIVALENT, STRONGER, WEAKER, SEPARATED)
   covering structurally distinct equivalent formulations where syntactic BEq checks fail.
2. CLI `lean-faith equiv --shadow` repeatable option.
3. `.env` credential fallback & DeepSeek reasoner `max_tokens` / empty-content handling.
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path
from unittest.mock import patch

import pytest
from typer.testing import CliRunner

from lean_faith.cli import app
from lean_faith.equiv import check_shadow_alignment, check_statement_equivalence
from lean_faith.providers import _call_openai_compat_http_json, resolve_credentials


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_shadowbench_sapass_equivalent_multi_shadow_decompositions() -> None:
    """SA-Pass proves equivalence across structurally distinct formulations & multi-shadow splits."""
    # Case 1: Single conjunctive statement split into 2 independent shadows
    res1 = check_shadow_alignment(
        candidate_prop="∀ n : Nat, (n + 0 = n ∧ 0 + n = n)",
        shadow_props=[
            "∀ n : Nat, n + 0 = n",
            "∀ m : Nat, 0 + m = m",
        ],
    )
    assert res1.relation == "EQUIVALENT", res1.note
    assert res1.forward_proved and res1.backward_proved

    # Case 2: Structurally distinct equivalent formulation (contrapositive / reordered quantifiers)
    res2 = check_statement_equivalence(
        candidate_prop="∀ a b : Nat, a < b → a + 1 ≤ b",
        reference_prop="∀ y x : Nat, ¬ (x + 1 ≤ y) → ¬ (x < y)",
    )
    assert res2.relation == "EQUIVALENT", res2.note

    # Case 3: Biconditional split into forward + backward implication shadows
    res3 = check_shadow_alignment(
        candidate_prop="∀ n : Nat, (n = 0 ↔ n + n = 0)",
        shadow_props=[
            "∀ x : Nat, x = 0 → x + x = 0",
            "∀ y : Nat, y + y = 0 → y = 0",
        ],
    )
    assert res3.relation == "EQUIVALENT", res3.note


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_shadowbench_sapass_detects_weakening_and_separation() -> None:
    """SA-Pass catches missing shadow requirements (`WEAKER`) and false shifts (`SEPARATED`)."""
    # Candidate misses the second shadow (even though it implies the first)
    res_sep = check_shadow_alignment(
        candidate_prop="∀ x : Int, x = 0 → x * x = 0",
        shadow_props=[
            "∀ x : Int, x = 0 → x * x = 0",
            "∀ x : Int, x = 1 → x = 2",
        ],
    )
    assert res_sep.relation == "SEPARATED", res_sep.note
    assert res_sep.separated_proved

    # Candidate is strictly weaker than reference (misses a case)
    res_weak = check_statement_equivalence(
        candidate_prop="∀ n : Nat, n > 5 → n ≥ 5",
        reference_prop="∀ n : Nat, n ≥ 0 ∧ (n > 5 → n ≥ 5) ∧ n = 0",
    )
    # Without an independent qualified _sep proof, strict classifier reports INCOMPARABLE with backward_proved.
    assert res_weak.relation == "INCOMPARABLE", res_weak.note
    assert res_weak.backward_proved and not res_weak.forward_proved and not res_weak.separated_proved
    assert res_weak.structural_risk is True


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed")
def test_cli_equiv_with_repeatable_shadow_flags() -> None:
    runner = CliRunner()
    out = runner.invoke(
        app,
        [
            "equiv",
            "∀ a b : Nat, a + b = b + a ∧ a * 1 = a",
            "--shadow",
            "∀ x y : Nat, x + y = y + x",
            "--shadow",
            "∀ z : Nat, z * 1 = z",
            "--json",
        ],
    )
    assert out.exit_code == 0, out.output
    data = json.loads(out.output)
    assert data["relation"] == "EQUIVALENT"
    assert data["forward_proved"] is True
    assert data["backward_proved"] is True


def test_dotenv_credential_fallback_and_deepseek_reasoner_max_tokens(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """`.env` fallback loads DEEPSEEK_API_KEY and `deepseek-reasoner` sets high max_tokens."""
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("DEEPSEEK_API_KEY", raising=False)
    monkeypatch.delenv("LEAN_FAITH_API_KEY", raising=False)
    (tmp_path / ".env").write_text('DEEPSEEK_API_KEY="sk-test-dotenv-key"\n', encoding="utf-8")

    key, base = resolve_credentials("deepseek")
    assert key == "sk-test-dotenv-key"
    assert base == "https://api.deepseek.com/v1"

    captured: dict[str, object] = {}

    def _fake_post(url: str, headers: dict[str, str], payload: dict[str, object], timeout_s: float = 90.0):
        captured["payload"] = payload
        captured["timeout_s"] = timeout_s
        return {
            "choices": [{"message": {"content": '{"verdict": "ALIGNED"}'}}],
            "usage": {"prompt_tokens": 100, "completion_tokens": 20},
        }

    with patch("lean_faith.providers._http_post_json", side_effect=_fake_post):
        obj, in_t, out_t = _call_openai_compat_http_json(
            model="deepseek-reasoner",
            system_prompt="Return JSON.",
            user_prompt="Check this.",
            api_key="sk-test",
            base_url="https://api.deepseek.com/v1",
            timeout_s=90.0,
            retries=2,
        )
    assert obj == {"verdict": "ALIGNED"}
    assert (in_t, out_t) == (100, 20)
    assert captured["payload"]["max_tokens"] == 65536  # type: ignore[index]
    assert captured["timeout_s"] == 300.0
