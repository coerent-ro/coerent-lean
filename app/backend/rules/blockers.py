# ABOUTME: Loads canonical bilingual blocker texts from blockers.json aligned with RoFiscal.Core.Blocker.
# ABOUTME: Resolves single, composite, and multi-fact missing blockers without leaking Lean identifiers.

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

_BLOCKERS_PATH = Path(__file__).with_name("blockers.json")
_BLOCKERS: dict[str, dict[str, dict[str, str]]] = json.loads(
    _BLOCKERS_PATH.read_text(encoding="utf-8")
)

_ID_FIELDS: dict[str, tuple[str, ...]] = {
    "unresolvedRef": ("ref_id",),
    "conflict": ("clause_a", "clause_b"),
    "disputed": ("interp_id",),
    "outOfScope": ("scope_id",),
}


def _strip_lead(text: str, prefixes: tuple[str, ...]) -> str:
    for prefix in prefixes:
        if text.startswith(prefix):
            rest = text[len(prefix) :].strip()
            return rest[:1].upper() + rest[1:] if rest else rest
    return text


def _join_missing(entries: list[dict[str, str]]) -> dict[str, str]:
    en_parts = [entries[0]["en"]]
    ro_parts = [entries[0]["ro"]]
    for item in entries[1:]:
        en_parts.append(_strip_lead(item["en"], ("Blocked:", "Blocked.")))
        ro_parts.append(_strip_lead(item["ro"], ("Blocat:", "Blocat.")))
    return {"en": " ".join(en_parts), "ro": " ".join(ro_parts)}


def blocker_key(blocker: dict[str, Any]) -> str | None:
    """Return the canonical lookup key inside its kind table, or None for missing/coverage kinds."""
    kind = blocker.get("kind")
    fields = _ID_FIELDS.get(kind or "")
    if not fields:
        return None
    values = [blocker.get(field) for field in fields]
    if any(value is None for value in values):
        return None
    return ":".join(str(value) for value in values)


def describe_blocker_text(blocker: dict[str, Any]) -> dict[str, str]:
    """Return bilingual {'en', 'ro'} prose for any non-coverage RoFiscal.Core.Blocker dict."""
    kind = blocker.get("kind")
    fallbacks = _BLOCKERS["fallback"]
    if kind == "missing":
        keys = list(dict.fromkeys(blocker.get("keys") or ()))
        if not keys:
            return fallbacks["missing"]
        missing_table = _BLOCKERS["missing"]
        if len(keys) == 1:
            return missing_table.get(keys[0]) or fallbacks["missing"]
        composite = _BLOCKERS.get("missing_combinations", {}).get("+".join(keys))
        if composite is not None:
            return composite
        matched: list[dict[str, str]] = []
        seen: set[tuple[str, str]] = set()
        for key in keys:
            entry = missing_table.get(key)
            if entry is not None:
                sig = (entry["en"], entry["ro"])
                if sig not in seen:
                    seen.add(sig)
                    matched.append(entry)
        if not matched:
            return fallbacks["missing"]
        if len(matched) == 1:
            return matched[0]
        return _join_missing(matched)

    key = blocker_key(blocker)
    if key is not None:
        entry = _BLOCKERS.get(kind, {}).get(key)
        if entry is not None:
            return entry
    return fallbacks.get(kind) or fallbacks["default"]
