"""Provider-agnostic LLM client for Layer 3 / Layer 3b JSON calls.

Supports OpenAI (Responses API + Chat Completions), Anthropic (native Messages API),
Google Gemini (native REST `generateContent` with JSON mode), DeepSeek, OpenCode Go, OpenRouter,
Ollama, and any OpenAI-compatible endpoint (vLLM, SGLang, LM Studio, LiteLLM, Azure,
Together, Qwen/DashScope, Moonshot/Kimi) — with ZERO mandatory third-party SDK dependencies
(uses `openai` SDK when installed for OpenAI Responses API, and pure stdlib `urllib`
everywhere else so `uvx lean-faith` works cleanly out of the box).
"""

from __future__ import annotations

import json
import os
import re
import time
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any
from uuid import uuid4

from lean_faith import __version__

_OPENCODE_GO_BASE = "https://opencode.ai/inference/go/openai/v1"


@dataclass(frozen=True)
class ProviderPreset:
    name: str
    protocol: str  # "openai" | "openai-compat" | "anthropic" | "gemini"
    env_keys: tuple[str, ...]
    default_base_url: str
    requires_api_key: bool = True


PROVIDER_PRESETS: dict[str, ProviderPreset] = {
    "openai": ProviderPreset(
        name="openai",
        protocol="openai",
        env_keys=("OPENAI_API_KEY", "LEAN_FAITH_API_KEY"),
        default_base_url="https://api.openai.com/v1",
    ),
    "openai-compat": ProviderPreset(
        name="openai-compat",
        protocol="openai-compat",
        env_keys=("LEAN_FAITH_API_KEY", "OPENAI_API_KEY"),
        default_base_url="https://api.openai.com/v1",
        requires_api_key=False,
    ),
    "anthropic": ProviderPreset(
        name="anthropic",
        protocol="anthropic",
        env_keys=("ANTHROPIC_API_KEY", "LEAN_FAITH_API_KEY"),
        default_base_url="https://api.anthropic.com/v1",
    ),
    "gemini": ProviderPreset(
        name="gemini",
        protocol="gemini",
        env_keys=("GEMINI_API_KEY", "GOOGLE_API_KEY", "LEAN_FAITH_API_KEY"),
        default_base_url="https://generativelanguage.googleapis.com/v1beta",
    ),
    "deepseek": ProviderPreset(
        name="deepseek",
        protocol="openai-compat",
        env_keys=("DEEPSEEK_API_KEY", "LEAN_FAITH_API_KEY"),
        default_base_url="https://api.deepseek.com/v1",
    ),
    "opencode-go": ProviderPreset(
        name="opencode-go",
        protocol="openai-compat",
        env_keys=("OPENCODE_API_KEY", "LEAN_FAITH_API_KEY"),
        default_base_url=_OPENCODE_GO_BASE,
    ),
    "openrouter": ProviderPreset(
        name="openrouter",
        protocol="openai-compat",
        env_keys=("OPENROUTER_API_KEY", "LEAN_FAITH_API_KEY"),
        default_base_url="https://openrouter.ai/api/v1",
    ),
    "ollama": ProviderPreset(
        name="ollama",
        protocol="openai-compat",
        env_keys=("OLLAMA_API_KEY", "LEAN_FAITH_API_KEY"),
        default_base_url="http://localhost:11434/v1",
        requires_api_key=False,
    ),
}

_THINK_TAG_RE = re.compile(r"<think>.*?</think>", re.DOTALL | re.IGNORECASE)
_CODE_FENCE_RE = re.compile(r"```(?:json)?\s*(\{.*?\})\s*```", re.DOTALL | re.IGNORECASE)


def infer_provider(
    model: str,
    explicit_provider: str | None = None,
    base_url: str | None = None,
) -> tuple[str, str]:
    """Resolve `(provider_name, normalized_model_name)` from explicit flags, model prefix, or URL."""
    clean_model = model.strip()
    # The Go catalogue uses upstream names such as deepseek-*. Route its exact
    # endpoint before inferring an upstream provider or selecting the OpenAI SDK.
    prov = (explicit_provider or "").strip().lower()
    resolved_base = base_url or _base_url_override() or os.environ.get("OPENAI_BASE_URL")
    if (
        prov in ("", "auto", "openai", "openai-compat")
        and (resolved_base or "").rstrip("/") == _OPENCODE_GO_BASE
    ) or (
        prov in ("", "auto") and clean_model.lower().startswith(("opencode-go/", "opencode-go:"))
    ):
        prov = "opencode-go"
    if prov not in ("", "auto"):
        if prov not in PROVIDER_PRESETS:
            supported = ", ".join(sorted(PROVIDER_PRESETS))
            raise ValueError(f"Unsupported LLM provider '{prov}'. Choose from: {supported}")
        for prefix in (f"{prov}/", f"{prov}:"):
            if clean_model.lower().startswith(prefix):
                clean_model = clean_model[len(prefix) :]
        return prov, clean_model

    low = clean_model.lower()
    if low.startswith(("ollama/", "ollama:")):
        return "ollama", clean_model[7:]
    if low.startswith("openrouter/"):
        return "openrouter", clean_model[len("openrouter/") :]
    if low.startswith("claude-"):
        return "anthropic", clean_model
    if low.startswith("gemini-"):
        return "gemini", clean_model
    if low.startswith("deepseek-"):
        return "deepseek", clean_model

    if resolved_base:
        low_base = resolved_base.lower()
        if "11434" in low_base or "ollama" in low_base:
            return "ollama", clean_model
        if "anthropic.com" in low_base:
            return "anthropic", clean_model
        if "generativelanguage.googleapis.com" in low_base and "/openai" not in low_base:
            return "gemini", clean_model
        if "openrouter.ai" in low_base:
            return "openrouter", clean_model
        if "deepseek.com" in low_base:
            return "deepseek", clean_model
        if "api.openai.com" not in low_base:
            return "openai-compat", clean_model

    if "/" in clean_model and os.environ.get("OPENROUTER_API_KEY"):
        return "openrouter", clean_model
    return "openai", clean_model


def _read_dotenv_value(env_name: str) -> str | None:
    """Read a single key from a local `.env` file as a fallback (never mutates global env)."""
    dotenv_path = Path(".env")
    if not dotenv_path.is_file():
        return None
    try:
        for raw_line in dotenv_path.read_text(encoding="utf-8", errors="replace").splitlines():
            line = raw_line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            if line.startswith("export "):
                line = line[len("export ") :].strip()
            k, v = line.split("=", 1)
            if k.strip() == env_name:
                val = v.strip().strip('"').strip("'")
                if val:
                    return val
    except OSError:
        return None
    return None


def _base_url_override() -> str | None:
    return os.environ.get("LEAN_FAITH_BASE_URL") or _read_dotenv_value("LEAN_FAITH_BASE_URL")


def resolve_credentials(
    provider: str,
    api_key: str | None = None,
    base_url: str | None = None,
) -> tuple[str, str]:
    """Resolve `(api_key, base_url)` for the selected provider without leaking secrets."""
    preset = PROVIDER_PRESETS[provider]
    if provider == "opencode-go":
        # Never forward a subscription key to a generic base URL from the environment.
        if base_url and base_url.rstrip("/") != _OPENCODE_GO_BASE:
            raise ValueError("opencode-go requires the official OpenCode Go endpoint")
        base_url = _OPENCODE_GO_BASE
    resolved_key = api_key
    if not resolved_key:
        for env_name in preset.env_keys:
            val = os.environ.get(env_name) or _read_dotenv_value(env_name)
            if val:
                resolved_key = val
                break

    if not resolved_key:
        if preset.requires_api_key:
            env_hint = " or ".join(preset.env_keys)
            raise RuntimeError(
                f"API key missing for provider '{provider}'. Set {env_hint} (env var or .env), "
                "switch providers via `--provider`, or pass `--no-llm` for 0-token offline mode."
            )
        resolved_key = "local-no-key"

    resolved_base = (
        base_url
        or _base_url_override()
        or (os.environ.get("OPENAI_BASE_URL") if provider in ("openai", "openai-compat") else None)
        or preset.default_base_url
    ).rstrip("/")
    return resolved_key, resolved_base


def extract_json_object(raw_text: str) -> dict[str, Any]:
    """Extract a JSON object robustly from raw text, markdown fences, `<think>`, or braced math prose."""
    text = _THINK_TAG_RE.sub("", raw_text or "").strip()
    if not text:
        return {}
    try:
        parsed = json.loads(text)
        if isinstance(parsed, dict):
            return parsed
    except json.JSONDecodeError:
        pass

    fence_match = _CODE_FENCE_RE.search(text)
    if fence_match:
        try:
            parsed = json.loads(fence_match.group(1))
            if isinstance(parsed, dict):
                return parsed
        except json.JSONDecodeError:
            pass

    decoder = json.JSONDecoder()
    pos = 0
    best_obj: dict[str, Any] | None = None
    while True:
        idx = text.find("{", pos)
        if idx == -1:
            break
        try:
            obj, end = decoder.raw_decode(text, idx)
            if isinstance(obj, dict):
                best_obj = obj
                pos = end
                continue
        except json.JSONDecodeError:
            pass
        pos = idx + 1
    if best_obj is not None:
        return best_obj
    raise ValueError(f"Model response did not contain a valid JSON object: {text[:240]}")


def _http_post_json(
    url: str,
    headers: dict[str, str],
    payload: dict[str, Any],
    timeout_s: float = 90.0,
) -> dict[str, Any]:
    body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request(url, data=body, method="POST")
    # Keep Go subscription credentials and conversation metadata on the initial request.
    is_go = url == f"{_OPENCODE_GO_BASE}/chat/completions"
    for name, value in headers.items():
        if is_go and name.lower() in {"authorization", "x-opencode-session"}:
            req.add_unredirected_header(name, value)
        else:
            req.add_header(name, value)
    try:
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            return json.loads(raw)
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")[:500]
        raise RuntimeError(f"HTTP {exc.code} from {url}: {err_body}") from exc


def _call_anthropic_json(
    model: str,
    system_prompt: str,
    user_prompt: str,
    api_key: str,
    base_url: str,
    timeout_s: float,
    retries: int,
    attempt_counter: list[int] | None = None,
    usage_acc: list[int] | None = None,
) -> tuple[dict[str, Any], int, int]:
    url = f"{base_url}/messages"
    headers = {
        "x-api-key": api_key,
        "anthropic-version": "2023-06-01",
        "content-type": "application/json",
    }
    prompt_with_json = (
        user_prompt
        if "json" in user_prompt.lower()
        else f"{user_prompt}\n\nReturn ONLY a single valid JSON object with no surrounding prose."
    )
    payload = {
        "model": model,
        "max_tokens": 4096,
        "system": system_prompt,
        "messages": [{"role": "user", "content": prompt_with_json}],
    }
    last_exc: Exception | None = None
    for attempt in range(max(1, int(retries))):
        if attempt_counter is not None:
            attempt_counter[0] += 1
        try:
            data = _http_post_json(url, headers, payload, timeout_s=timeout_s)
            blocks = data.get("content") or []
            text = "\n".join(
                str(b.get("text", ""))
                for b in blocks
                if isinstance(b, dict) and b.get("type") == "text"
            )
            usage = data.get("usage") or {}
            in_tok = max(0, int(usage.get("input_tokens", 0) or 0))
            out_tok = max(0, int(usage.get("output_tokens", 0) or 0))
            if usage_acc is not None:
                usage_acc[0] += in_tok
                usage_acc[1] += out_tok
            return extract_json_object(text), in_tok, out_tok
        except Exception as exc:
            last_exc = exc
            if attempt + 1 < retries:
                time.sleep(2.0 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


def _call_gemini_json(
    model: str,
    system_prompt: str,
    user_prompt: str,
    api_key: str,
    base_url: str,
    timeout_s: float,
    retries: int,
    attempt_counter: list[int] | None = None,
    usage_acc: list[int] | None = None,
) -> tuple[dict[str, Any], int, int]:
    # Pass API key strictly via header (never URL query parameter)
    url = f"{base_url}/models/{model}:generateContent"
    headers = {
        "x-goog-api-key": api_key,
        "content-type": "application/json",
    }
    payload = {
        "systemInstruction": {"parts": [{"text": system_prompt}]},
        "contents": [{"role": "user", "parts": [{"text": user_prompt}]}],
        "generationConfig": {"responseMimeType": "application/json"},
    }
    last_exc: Exception | None = None
    for attempt in range(max(1, int(retries))):
        if attempt_counter is not None:
            attempt_counter[0] += 1
        try:
            data = _http_post_json(url, headers, payload, timeout_s=timeout_s)
            cands = data.get("candidates") or []
            parts = ((cands[0].get("content") or {}).get("parts") or []) if cands else []
            text = "\n".join(
                str(p.get("text", ""))
                for p in parts
                if isinstance(p, dict) and "text" in p and not p.get("thought")
            )
            usage = data.get("usageMetadata") or {}
            in_tok = max(0, int(usage.get("promptTokenCount", 0) or 0))
            out_tok = max(0, int(usage.get("candidatesTokenCount", 0) or 0) + int(
                usage.get("thoughtsTokenCount", 0) or 0
            ))
            if usage_acc is not None:
                usage_acc[0] += in_tok
                usage_acc[1] += out_tok
            return extract_json_object(text), in_tok, out_tok
        except Exception as exc:
            last_exc = exc
            if attempt + 1 < retries:
                time.sleep(2.0 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


def _call_openai_compat_http_json(
    model: str,
    system_prompt: str,
    user_prompt: str,
    api_key: str,
    base_url: str,
    timeout_s: float,
    retries: int,
    attempt_counter: list[int] | None = None,
    usage_acc: list[int] | None = None,
    session_id: str | None = None,
) -> tuple[dict[str, Any], int, int]:
    url = f"{base_url}/chat/completions"
    headers = {
        "Authorization": f"Bearer {api_key}",
        "Content-Type": "application/json",
    }
    if base_url == _OPENCODE_GO_BASE:
        headers["User-Agent"] = f"lean-faith/{__version__} (Lean 4 semantic code audit)"
        headers["x-opencode-session"] = session_id or str(uuid4())
    prompt_with_json = (
        user_prompt
        if "json" in user_prompt.lower()
        else f"{user_prompt}\n\nReturn your answer as strict JSON."
    )
    use_json_mode = True
    is_reasoning_model = "reasoner" in model.lower() or "r1" in model.lower()
    effective_timeout = max(timeout_s, 300.0) if is_reasoning_model else timeout_s
    last_exc: Exception | None = None
    for attempt in range(max(1, int(retries))):
        payload: dict[str, Any] = {
            "model": model,
            "messages": [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": prompt_with_json},
            ],
        }
        if is_reasoning_model:
            # DeepSeek reasoner shares max_tokens across reasoning_content + final JSON output (up to 64K)
            payload["max_tokens"] = 65536
        if use_json_mode:
            payload["response_format"] = {"type": "json_object"}
        if attempt_counter is not None:
            attempt_counter[0] += 1
        try:
            data = _http_post_json(url, headers, payload, timeout_s=effective_timeout)
            usage = data.get("usage") or {}
            in_tok = max(0, int(usage.get("prompt_tokens", 0) or 0))
            out_tok = max(0, int(usage.get("completion_tokens", 0) or 0))
            if usage_acc is not None:
                usage_acc[0] += in_tok
                usage_acc[1] += out_tok
            choices = data.get("choices") or []
            msg = choices[0].get("message") if choices else {}
            raw_content = str((msg or {}).get("content") or "").strip()
            if not raw_content:
                # DeepSeek JSON mode can return blank content if reasoning exhausts budget or misses format;
                # drop response_format on retry and let extract_json_object parse the response cleanly.
                if use_json_mode:
                    use_json_mode = False
                raise ValueError("Model returned empty content (possible reasoning truncation)")
            return extract_json_object(raw_content), in_tok, out_tok
        except Exception as exc:
            last_exc = exc
            # Gracefully degrade if a local OpenAI-compatible server rejects `response_format`
            if use_json_mode and "HTTP 400" in str(exc):
                use_json_mode = False
                continue
            if attempt + 1 < retries:
                time.sleep(2.0 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


@dataclass
class ProviderLLMClient:
    """Lightweight handle bundling provider configuration and optional OpenAI SDK client."""

    provider: str
    api_key: str
    base_url: str
    openai_client: Any | None = None
    # One conversation spans translation, judging, and any transport retries.
    session_id: str = field(default_factory=lambda: str(uuid4()), repr=False, compare=False)

    @classmethod
    def create(
        cls,
        model: str,
        provider: str | None = None,
        api_key: str | None = None,
        base_url: str | None = None,
        timeout_s: float = 90.0,
        max_retries: int | None = None,
    ) -> tuple[ProviderLLMClient, str]:
        resolved_provider, normalized_model = infer_provider(
            model, explicit_provider=provider, base_url=base_url
        )
        resolved_key, resolved_base = resolve_credentials(
            resolved_provider, api_key=api_key, base_url=base_url
        )
        oa_client = None
        if resolved_provider == "openai":
            try:
                from openai import OpenAI

                oa_kwargs: dict[str, Any] = {
                    "api_key": resolved_key,
                    "timeout": timeout_s,
                    "max_retries": 3 if max_retries is None else max(0, int(max_retries)),
                }
                if resolved_base != PROVIDER_PRESETS["openai"].default_base_url:
                    oa_kwargs["base_url"] = resolved_base
                oa_client = OpenAI(**oa_kwargs)
            except ImportError:
                oa_client = None
        return (
            cls(
                provider=resolved_provider,
                api_key=resolved_key,
                base_url=resolved_base,
                openai_client=oa_client,
            ),
            normalized_model,
        )


def call_provider_json(
    client: Any,
    model: str,
    system_prompt: str,
    user_prompt: str,
    retries: int = 3,
    timeout_s: float = 90.0,
    reasoning_effort: str | None = None,
    *,
    transport_mode: str = "auto",
    attempt_counter: list[int] | None = None,
    usage_acc: list[int] | None = None,
) -> tuple[dict[str, Any], int, int]:
    """Dispatch a structured JSON LLM call through any configured provider.

    ``retries`` bounds the total number of actual transport requests attempted
    (including any Responses API -> Chat Completions fallback).
    """
    if isinstance(client, ProviderLLMClient):
        proto = PROVIDER_PRESETS[client.provider].protocol
        if proto == "anthropic":
            return _call_anthropic_json(
                model=model,
                system_prompt=system_prompt,
                user_prompt=user_prompt,
                api_key=client.api_key,
                base_url=client.base_url,
                timeout_s=timeout_s,
                retries=retries,
                attempt_counter=attempt_counter,
                usage_acc=usage_acc,
            )
        if proto == "gemini":
            return _call_gemini_json(
                model=model,
                system_prompt=system_prompt,
                user_prompt=user_prompt,
                api_key=client.api_key,
                base_url=client.base_url,
                timeout_s=timeout_s,
                retries=retries,
                attempt_counter=attempt_counter,
                usage_acc=usage_acc,
            )
        if proto == "openai-compat" or client.openai_client is None:
            return _call_openai_compat_http_json(
                model=model,
                system_prompt=system_prompt,
                user_prompt=user_prompt,
                api_key=client.api_key,
                base_url=client.base_url,
                timeout_s=timeout_s,
                retries=retries,
                attempt_counter=attempt_counter,
                usage_acc=usage_acc,
                session_id=client.session_id,
            )
        sdk_client = client.openai_client
    else:
        sdk_client = client

    # Native OpenAI SDK path: share a single request budget across Responses API & Chat fallback.
    responses_input = (
        user_prompt
        if "json" in user_prompt.lower()
        else f"{user_prompt}\n\nReturn your answer as strict JSON."
    )
    has_responses = hasattr(sdk_client, "responses") and not os.environ.get(
        "LEAN_FAITH_USE_CHAT_API"
    )
    has_chat = hasattr(sdk_client, "chat")
    if transport_mode == "responses":
        try_order = ["responses"]
    elif transport_mode == "chat":
        try_order = ["chat"]
    elif has_responses and has_chat:
        try_order = ["responses", "chat"]
    elif has_responses:
        try_order = ["responses"]
    else:
        try_order = ["chat"]

    budget = max(1, int(retries))
    last_exc: Exception | None = None
    prev_mode: str | None = None
    for attempt in range(budget):
        mode = try_order[min(attempt, len(try_order) - 1)]
        if attempt_counter is not None:
            attempt_counter[0] += 1
        try:
            if mode == "responses":
                req_kwargs: dict[str, Any] = {
                    "model": model,
                    "instructions": system_prompt,
                    "input": responses_input,
                    "text": {"format": {"type": "json_object"}},
                }
                if reasoning_effort:
                    req_kwargs["reasoning"] = {"effort": reasoning_effort}
                resp = sdk_client.responses.create(**req_kwargs)
                raw_text = resp.output_text
                usage = getattr(resp, "usage", None)
                in_tok = max(0, int(getattr(usage, "input_tokens", 0) or 0))
                out_tok = max(0, int(getattr(usage, "output_tokens", 0) or 0))
            else:
                resp = sdk_client.chat.completions.create(
                    model=model,
                    response_format={"type": "json_object"},
                    messages=[
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": responses_input},
                    ],
                )
                raw_text = resp.choices[0].message.content or "{}"
                usage = getattr(resp, "usage", None)
                in_tok = max(0, int(getattr(usage, "prompt_tokens", 0) or 0))
                out_tok = max(0, int(getattr(usage, "completion_tokens", 0) or 0))
            if usage_acc is not None:
                usage_acc[0] += in_tok
                usage_acc[1] += out_tok
            return extract_json_object(raw_text), in_tok, out_tok
        except Exception as exc:
            last_exc = exc
            if attempt + 1 < budget:
                next_mode = try_order[min(attempt + 1, len(try_order) - 1)]
                if prev_mode is None and next_mode != mode:
                    # Immediate fallback from Responses API to Chat Completions without backoff sleep.
                    prev_mode = mode
                    continue
                time.sleep(2.0 * (attempt + 1))
            prev_mode = mode

    assert last_exc is not None
    raise last_exc
