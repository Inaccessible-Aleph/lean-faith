"""Proof-body-immune persistent cache for Layer 3 LLM audit verdicts."""

from __future__ import annotations

import json
import threading
from pathlib import Path

from lean_faith.ir import LLMVerdict


class VerdictCache:
    """Thread-safe JSON file cache keyed by declaration semantic fingerprint."""

    def __init__(self, cache_dir: Path | None = None) -> None:
        self.cache_dir = cache_dir or Path(".lean-faith-cache")
        self.cache_file = self.cache_dir / "verdicts.json"
        self._lock = threading.Lock()
        self._data: dict[str, dict] = {}
        self._load()

    def _load(self) -> None:
        if not self.cache_file.exists():
            self._data = {}
            return
        try:
            raw = json.loads(self.cache_file.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                self._data = raw
        except (OSError, json.JSONDecodeError):
            self._data = {}

    def get(self, fingerprint: str) -> LLMVerdict | None:
        with self._lock:
            entry = self._data.get(fingerprint)
        if not entry:
            return None
        try:
            verdict = LLMVerdict.model_validate(entry)
            verdict.cached = True
            verdict.prompt_tokens = 0
            verdict.completion_tokens = 0
            return verdict
        except Exception:
            return None

    def put(self, fingerprint: str, verdict: LLMVerdict, *, complete: bool = True) -> None:
        """Persist a completed LLM verdict; never cache incomplete, skipped, or unspecified runs."""
        if not complete or not verdict.ran or verdict.verdict in ("SKIPPED", "UNSPECIFIED"):
            return
        with self._lock:
            self.cache_dir.mkdir(parents=True, exist_ok=True)
            self._data[fingerprint] = verdict.model_dump()
            self.cache_file.write_text(
                json.dumps(self._data, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
