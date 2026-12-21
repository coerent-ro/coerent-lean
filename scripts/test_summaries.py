# ABOUTME: Validates app/backend/rules/summaries.json against the Lean rule contract.
# ABOUTME: Guards against duplicate keys, unknown calculation IDs, and malformed summary field specs.
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from app.backend.rules.contract import NAMES

SUMMARIES_PATH = ROOT / "app/backend/rules/summaries.json"
ALLOWED_SPEC_KEYS = frozenset({"fields", "by_status"})


def _load_without_duplicate_keys(raw_text: str) -> dict:
    def check_pairs(pairs: list[tuple[str, object]]) -> dict:
        out: dict = {}
        for key, value in pairs:
            if key in out:
                raise ValueError(f"Duplicate JSON key: {key!r}")
            out[key] = value
        return out

    data = json.loads(raw_text, object_pairs_hook=check_pairs)
    if not isinstance(data, dict):
        raise ValueError("Top-level summaries.json value must be a JSON object")
    return data


def _validate_field_list(owner: str, value: object) -> None:
    if not isinstance(value, list) or not value:
        raise ValueError(f"{owner}: field list must be a non-empty list")
    seen: set[str] = set()
    for item in value:
        if not isinstance(item, str) or not item.strip():
            raise ValueError(f"{owner}: field entry must be a non-empty string, got {item!r}")
        if item in seen:
            raise ValueError(f"{owner}: duplicate field {item!r}")
        seen.add(item)


def validate_summaries(raw_text: str, valid_names: set[str] | frozenset[str] | dict[str, str]) -> dict:
    data = _load_without_duplicate_keys(raw_text)
    if not data:
        raise ValueError("summaries.json must not be empty")
    for calc_id, spec in data.items():
        if calc_id not in valid_names:
            raise ValueError(f"Unknown calculation ID in summaries.json: {calc_id!r}")
        if not isinstance(spec, dict):
            raise ValueError(f"{calc_id}: spec must be a JSON object")
        extra = set(spec) - ALLOWED_SPEC_KEYS
        if extra:
            raise ValueError(f"{calc_id}: unexpected spec keys {sorted(extra)}")
        if "fields" not in spec:
            raise ValueError(f"{calc_id}: missing required 'fields' list")
        _validate_field_list(f"{calc_id}.fields", spec["fields"])
        if "by_status" in spec:
            by_status = spec["by_status"]
            if not isinstance(by_status, dict) or not by_status:
                raise ValueError(f"{calc_id}.by_status: must be a non-empty JSON object")
            for status, fields in by_status.items():
                if not isinstance(status, str) or not status.strip():
                    raise ValueError(f"{calc_id}.by_status: invalid status key {status!r}")
                _validate_field_list(f"{calc_id}.by_status[{status!r}]", fields)
    return data


class SummariesTests(unittest.TestCase):
    def test_summaries_json_is_valid_against_contract(self) -> None:
        raw = SUMMARIES_PATH.read_text(encoding="utf-8")
        data = validate_summaries(raw, NAMES)
        self.assertGreaterEqual(len(data), 577)

    def test_rejects_duplicate_keys_unknown_ids_and_invalid_shapes(self) -> None:
        sample_id = next(iter(NAMES))
        with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
            validate_summaries(
                f'{{"{sample_id}": {{"fields": ["a"]}}, "{sample_id}": {{"fields": ["b"]}}}}',
                NAMES,
            )
        with self.assertRaisesRegex(ValueError, "Unknown calculation ID"):
            validate_summaries('{"nonexistent_rule_id": {"fields": ["status"]}}', NAMES)
        with self.assertRaisesRegex(ValueError, "non-empty list"):
            validate_summaries(f'{{"{sample_id}": {{"fields": []}}}}', NAMES)
        with self.assertRaisesRegex(ValueError, "unexpected spec keys"):
            validate_summaries(f'{{"{sample_id}": {{"fields": ["status"], "extra": 1}}}}', NAMES)
        with self.assertRaisesRegex(ValueError, "by_status"):
            validate_summaries(f'{{"{sample_id}": {{"fields": ["status"], "by_status": {{}}}}}}', NAMES)


if __name__ == "__main__":
    unittest.main()
