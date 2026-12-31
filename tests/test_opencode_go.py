"""Offline transport contracts for OpenCode Go and the generic compatibility client."""

import json
from unittest.mock import MagicMock, patch

import pytest

from lean_faith import __version__
from lean_faith.providers import ProviderLLMClient, call_provider_json, infer_provider

GO = "https://opencode.ai/inference/go/openai/v1"
MODEL = "deepseek-v4.1-flash"


@pytest.fixture(autouse=True)
def isolated_env(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    for key in ("OPENAI_BASE_URL", "LEAN_FAITH_BASE_URL", "LEAN_FAITH_API_KEY", "OPENCODE_API_KEY"):
        monkeypatch.delenv(key, raising=False)
    monkeypatch.setenv("OPENAI_API_KEY", "other-openai")
    monkeypatch.setenv("DEEPSEEK_API_KEY", "other-deepseek")


@pytest.mark.parametrize(
    ("provider", "model", "url"),
    [
        ("opencode-go", MODEL, None),
        (None, "opencode-go/" + MODEL, None),
        ("auto", "opencode-go:" + MODEL, None),
        ("auto", MODEL, GO + "/"),
        ("openai-compat", MODEL, GO),
        ("openai", MODEL, GO),
    ],
)
def test_go_routing_and_key_selection(provider, model, url, monkeypatch):
    monkeypatch.setenv("OPENCODE_API_KEY", "test-go")
    assert infer_provider(model, provider, url) == ("opencode-go", MODEL)
    client, normalized = ProviderLLMClient.create(model, provider=provider, base_url=url)
    assert normalized == MODEL
    assert client.base_url == GO
    assert client.api_key == "test-go"
    assert client.openai_client is None


def test_go_chat_session_stable_for_retries_and_stages(monkeypatch):
    monkeypatch.setenv("OPENCODE_API_KEY", "test-go")
    response = MagicMock()
    response.__enter__.return_value.read.return_value = json.dumps(
        {
            "choices": [{"message": {"content": '{"ok":true}'}}],
            "usage": {"prompt_tokens": 10, "completion_tokens": 3},
        }
    ).encode()
    client, model = ProviderLLMClient.create(MODEL, provider="opencode-go")
    other, _ = ProviderLLMClient.create(MODEL, provider="opencode-go")
    with (
        patch("urllib.request.urlopen", side_effect=[OSError("retry"), response, response, response]) as send,
        patch("lean_faith.providers.time.sleep"),
    ):
        for current in (client, client, other):
            assert call_provider_json(current, model, "system", "user", retries=2) == ({"ok": True}, 10, 3)
    sessions = []
    for call in send.call_args_list:
        req = call.args[0]
        assert req.full_url == GO + "/chat/completions"
        assert json.loads(req.data)["model"] == MODEL
        headers = {k.lower(): v for k, v in req.header_items()}
        assert headers["authorization"] == "Bearer test-go"
        assert headers["user-agent"].startswith(f"lean-faith/{__version__}")
        assert not {"authorization", "x-opencode-session"} & {h.lower() for h in req.headers}
        sessions.append(headers["x-opencode-session"])
    assert sessions[0] and sessions[0] == sessions[1] == sessions[2] != sessions[3]


def test_go_key_is_scoped_to_official_endpoint(monkeypatch):
    monkeypatch.setenv("OPENCODE_API_KEY", "test-go")
    monkeypatch.setenv("LEAN_FAITH_BASE_URL", "https://other.example/v1")
    client, _ = ProviderLLMClient.create(MODEL, provider="opencode-go")
    assert client.base_url == GO
    with pytest.raises(ValueError, match="opencode-go"):
        ProviderLLMClient.create(MODEL, provider="opencode-go", base_url="https://other.example/v1")
    assert infer_provider(MODEL, base_url=GO + "/other") == ("deepseek", MODEL)
    third, _ = ProviderLLMClient.create("model", provider="openai-compat", base_url="https://other.example/v1")
    assert third.api_key == "other-openai"
    with patch("lean_faith.providers._http_post_json", return_value={
        "choices": [{"message": {"content": "{}"}}]
    }) as post:
        call_provider_json(third, "model", "system", "user")
    assert "x-opencode-session" not in {key.lower() for key in post.call_args.args[1]}


def test_go_dotenv_uses_same_route_as_cli(tmp_path):
    (tmp_path / ".env").write_text(
        f"LEAN_FAITH_BASE_URL={GO}/\nOPENCODE_API_KEY=test-go\n", encoding="utf-8"
    )
    client, _ = ProviderLLMClient.create(MODEL)
    assert (client.provider, client.api_key, client.base_url) == ("opencode-go", "test-go", GO)


def test_go_endpoint_from_env_and_explicit_url_precedence(monkeypatch):
    monkeypatch.setenv("OPENCODE_API_KEY", "test-go")
    monkeypatch.setenv("OPENAI_BASE_URL", GO)
    client, _ = ProviderLLMClient.create(MODEL)
    assert (client.provider, client.api_key, client.base_url) == ("opencode-go", "test-go", GO)
    direct, _ = ProviderLLMClient.create(MODEL, base_url="https://api.deepseek.com/v1")
    assert (direct.provider, direct.api_key) == ("deepseek", "other-deepseek")


def test_go_missing_key_and_compatibility_fallback(monkeypatch):
    with pytest.raises(RuntimeError, match="OPENCODE_API_KEY"):
        ProviderLLMClient.create(MODEL, provider="opencode-go")
    monkeypatch.setenv("LEAN_FAITH_API_KEY", "test-legacy")
    client, _ = ProviderLLMClient.create(MODEL, provider="openai-compat", base_url=GO)
    assert client.api_key == "test-legacy"
    assert client.provider == "opencode-go"
