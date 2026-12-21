# ABOUTME: Exports proof signatures, model input schemas and bilingual calculation data as JSON.
# ABOUTME: Reads the compiled rule catalog and the same law directories and schema builders as model clients.
"""Export the reviewed legal inputs for one revision without contacting any external service."""

import argparse
import json
from pathlib import Path

from app.backend.counties import county_directory
from app.backend.engine_inputs import CALCULATION_SELECTORS, ENGINE_INPUT_MODELS
from app.backend.field_text import ENGINES, LABELS, OPTIONS, RULE_LABELS, RULE_OPTIONS
from app.backend.law_sources import VALID_LAW_SOURCES, VERIFIED_TOPIC_ARTICLES
from app.backend.model_inputs import AMENDED, AMENDMENT, SNAPSHOT, model_input_schema
from app.backend.rules.cards import card, route_label
from app.backend.rules.contract import CTORS, NAMES, RULES, words
from app.backend.treaty_texts import treaty_directory


def rule_inputs(rule: str) -> dict:
    declaration = NAMES[rule]
    return {
        "declaration": declaration,
        "signature": RULES[declaration],
        "positions": [
            {"key": field.key, "reference": field.ref, "type": field.ty, "unit": field.unit} for field in words(rule)
        ],
        "route": route_label(rule),
        "card": {lang: card(rule, lang) for lang in ("en", "ro")},
        "schema": model_input_schema("fiscal_rule", rule),
        "labels": RULE_LABELS[rule],
        "options": RULE_OPTIONS[rule],
    }


def model_inputs() -> dict:
    return {
        "law": {
            "snapshot": SNAPSHOT,
            "amendment": AMENDMENT,
            "effective_date": AMENDED,
            "sources": sorted(VALID_LAW_SOURCES),
            "topics": VERIFIED_TOPIC_ARTICLES,
            "county_norms": county_directory(),
            "treaties": treaty_directory(),
        },
        "selectors": sorted(CALCULATION_SELECTORS),
        "engines": {
            engine: {"label": ENGINES[engine], "schema": model_input_schema(engine)} for engine in ENGINE_INPUT_MODELS
        },
        "rules": {rule: rule_inputs(rule) for rule in NAMES},
        "constructors": CTORS,
        "labels": LABELS,
        "options": OPTIONS,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="Path to the JSON export")
    parser.add_argument("--check", action="store_true", help="Compare the export without writing it")
    args = parser.parse_args()
    data = model_inputs()
    # Declaration and field order are part of the model input.
    encoded = (json.dumps(data, ensure_ascii=False, separators=(",", ":"), allow_nan=False) + "\n").encode()
    if args.check:
        if not args.output.is_file() or args.output.read_bytes() != encoded:
            raise SystemExit(f"Missing or stale model inputs in {args.output}")
    else:
        args.output.write_bytes(encoded)
    print(f"{len(data['engines'])} engines, {len(data['rules'])} rules, {len(data['constructors'])} Lean types")


if __name__ == "__main__":
    main()
