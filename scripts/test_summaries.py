# ABOUTME: Validates app/backend/rules/summaries.json against the Lean rule contract and types.json.
# ABOUTME: Guards against duplicate keys, unknown calculation IDs, mismatched status_field selectors, and invalid output paths.
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from app.backend.rules.contract import (
    BNR,
    DATES,
    NAMES,
    RATIO,
    VERDICT,
    WORK_CALENDAR,
    choices,
    output,
    parts,
    public_enum_tag,
)

SUMMARIES_PATH = ROOT / "app/backend/rules/summaries.json"
ALLOWED_SPEC_KEYS = frozenset({"fields", "by_status", "status_field"})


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


def _walk_output_positions(pos):
    head = parts(pos.ty)[0]
    if head in ("Proof", "Function", WORK_CALENDAR):
        return
    if head in ("List", "Option", VERDICT):
        yield pos
        yield from _walk_output_positions(pos.inner())
        return
    yield pos
    if head.rsplit(".", 1)[-1] in DATES or head in (RATIO, BNR) or head.endswith(".CivilMonth"):
        return
    for ctor in choices(pos.ty):
        for child in pos.children(ctor):
            if child.ty != pos.ty:
                yield from _walk_output_positions(child)


def _output_schema_info(calc_id: str) -> dict[str, object]:
    root_pos = output(calc_id)
    all_keys = {pos.key for pos in _walk_output_positions(root_pos)}
    top = root_pos
    while parts(top.ty)[0] in (VERDICT, "Option"):
        top = top.inner()
    ctors = choices(top.ty)
    tagged = bool(ctors) and not (len(ctors) == 1 and next(iter(ctors)).endswith(".mk"))
    ctor_keys: dict[str, set[str]] = {}
    struct_status_values: dict[str, set[str]] = {}
    if tagged:
        for ctor in ctors:
            tag = public_enum_tag(ctor)
            keys = {top.key}
            for child in top.children(ctor):
                if child.ty != "Proof":
                    keys |= {p.key for p in _walk_output_positions(child)}
            ctor_keys[tag] = keys
    elif ctors:
        mk_ctor = next(iter(ctors))
        for child in top.children(mk_ctor):
            if child.ty == "Proof":
                continue
            inner = child
            while parts(inner.ty)[0] in (VERDICT, "Option"):
                inner = inner.inner()
            child_ctors = choices(inner.ty)
            if child_ctors and not (len(child_ctors) == 1 and next(iter(child_ctors)).endswith(".mk")):
                struct_status_values[child.key] = {public_enum_tag(c) for c in child_ctors}
    return {
        "all_keys": all_keys,
        "tagged": tagged,
        "ctor_keys": ctor_keys,
        "struct_status_values": struct_status_values,
    }


def _resolve_field_key(field_name: str) -> str:
    return "answer" if field_name == "answer" else f"answer_{field_name}"


def validate_summaries(
    raw_text: str,
    valid_names: set[str] | frozenset[str] | dict[str, str],
    *,
    check_output_schema: bool = True,
) -> dict:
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
        if "status_field" in spec:
            sf = spec["status_field"]
            if not isinstance(sf, str) or not sf.strip():
                raise ValueError(f"{calc_id}.status_field: must be a non-empty string, got {sf!r}")
        if "by_status" in spec:
            by_status = spec["by_status"]
            if not isinstance(by_status, dict) or not by_status:
                raise ValueError(f"{calc_id}.by_status: must be a non-empty JSON object")
            for status, fields in by_status.items():
                if not isinstance(status, str) or not status.strip():
                    raise ValueError(f"{calc_id}.by_status: invalid status key {status!r}")
                _validate_field_list(f"{calc_id}.by_status[{status!r}]", fields)
        if check_output_schema:
            schema = _output_schema_info(calc_id)
            all_keys = schema["all_keys"]
            tagged = schema["tagged"]
            ctor_keys = schema["ctor_keys"]
            struct_status_values = schema["struct_status_values"]
            for fld in spec["fields"]:
                key = _resolve_field_key(fld)
                if key not in all_keys:
                    raise ValueError(
                        f"{calc_id}.fields: field {fld!r} (resolved {key!r}) not in output type"
                    )
            if "status_field" in spec or "by_status" in spec:
                status_field = spec.get("status_field", "answer_status")
                if tagged:
                    if status_field != "answer":
                        raise ValueError(
                            f"{calc_id}: tagged-variant output requires status_field 'answer', got {status_field!r}"
                        )
                    valid_statuses = set(ctor_keys)
                else:
                    if status_field not in struct_status_values:
                        raise ValueError(
                            f"{calc_id}: status_field {status_field!r} is not an enum field on output struct"
                        )
                    valid_statuses = struct_status_values[status_field]
                for status, fields in spec.get("by_status", {}).items():
                    if status not in valid_statuses:
                        raise ValueError(
                            f"{calc_id}.by_status[{status!r}]: unknown status value (valid: {sorted(valid_statuses)})"
                        )
                    branch_keys = ctor_keys[status] if tagged else all_keys
                    for fld in fields:
                        key = _resolve_field_key(fld)
                        if key not in branch_keys:
                            raise ValueError(
                                f"{calc_id}.by_status[{status!r}]: field {fld!r} (resolved {key!r}) not in output branch"
                            )
    return data


class SummariesTests(unittest.TestCase):
    def test_summaries_json_is_valid_against_contract(self) -> None:
        raw = SUMMARIES_PATH.read_text(encoding="utf-8")
        data = validate_summaries(raw, NAMES, check_output_schema=True)
        self.assertGreaterEqual(len(data), 697)

    def test_rejects_duplicate_keys_unknown_ids_and_invalid_shapes(self) -> None:
        sample_id = next(iter(NAMES))
        with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
            validate_summaries(
                f'{{"{sample_id}": {{"fields": ["a"]}}, "{sample_id}": {{"fields": ["b"]}}}}',
                NAMES,
                check_output_schema=False,
            )
        with self.assertRaisesRegex(ValueError, "Unknown calculation ID"):
            validate_summaries(
                '{"nonexistent_rule_id": {"fields": ["status"]}}',
                NAMES,
                check_output_schema=False,
            )
        with self.assertRaisesRegex(ValueError, "non-empty list"):
            validate_summaries(
                f'{{"{sample_id}": {{"fields": []}}}}',
                NAMES,
                check_output_schema=False,
            )
        with self.assertRaisesRegex(ValueError, "unexpected spec keys"):
            validate_summaries(
                f'{{"{sample_id}": {{"fields": ["status"], "extra": 1}}}}',
                NAMES,
                check_output_schema=False,
            )
        with self.assertRaisesRegex(ValueError, "by_status"):
            validate_summaries(
                f'{{"{sample_id}": {{"fields": ["status"], "by_status": {{}}}}}}',
                NAMES,
                check_output_schema=False,
            )

    def test_rejects_mismatched_status_field_and_invalid_output_paths(self) -> None:
        # Tagged-variant rule missing status_field: "answer" must fail.
        with self.assertRaisesRegex(ValueError, "tagged-variant output requires status_field 'answer'"):
            validate_summaries(
                '{"art24_parent_sub": {"fields": ["answer"], "by_status": {"no_art24_relief": ["answer"]}}}',
                NAMES,
                check_output_schema=True,
            )
        # Tagged-variant rule using "status" instead of "answer" must fail.
        with self.assertRaisesRegex(ValueError, "not in output type"):
            validate_summaries(
                '{"art24_parent_sub": {"status_field": "answer", "fields": ["status"]}}',
                NAMES,
                check_output_schema=True,
            )
        # Unknown by_status tag must fail.
        with self.assertRaisesRegex(ValueError, "unknown status value"):
            validate_summaries(
                '{"art24_parent_sub": {"status_field": "answer", "fields": ["answer"], "by_status": {"nonexistent_tag": ["answer"]}}}',
                NAMES,
                check_output_schema=True,
            )
        # Field belonging to a different constructor branch must fail.
        with self.assertRaisesRegex(ValueError, "not in output branch"):
            validate_summaries(
                '{"art24_parent_sub": {"status_field": "answer", "fields": ["answer"], "by_status": {"no_art24_relief": ["answer", "taxed_then_retro_exempt_original_taxed_fiscal_year"]}}}',
                NAMES,
                check_output_schema=True,
            )


if __name__ == "__main__":
    unittest.main()
