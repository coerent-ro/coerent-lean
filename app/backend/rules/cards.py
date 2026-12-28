# ABOUTME: Gives agents bilingual descriptions of the reviewed fiscal calculations and their typed positions.
# ABOUTME: Uses the same rule identities and guidance for search results, detailed tools and the prompt index.

from __future__ import annotations

import json
import re
from functools import cache

from .arguments import FIXED_ARGUMENTS, REPEATED
from .contract import HERE, NAMES, RULE_SOURCES, output, words

_GUIDANCE = json.loads((HERE / "cards.json").read_text(encoding="utf-8"))


@cache
def _positions(rule: str, language: str) -> tuple[tuple[str, ...], tuple[str, ...]]:
    """Keep record headings and nested positions, including conditional branches and lists."""
    given, returned = [], []
    answer = output(rule).path
    for field in words(rule):
        if field.path in REPEATED or field.ref in FIXED_ARGUMENTS:
            continue
        target = returned if field.path == answer or field.path.startswith(answer + "_") else given
        target.append(field.label[language])
    return tuple(given), tuple(returned)


def card_sources(rule: str, canonical_input: dict | None = None) -> tuple[tuple[str, str], ...]:
    """Keep both texts on the card and use a declared income year or event date to select the proof reference."""
    entry = _GUIDANCE[rule]
    refs = RULE_SOURCES.get(rule) or tuple(("fiscal_code", n) for n in entry.get("articles", ()))
    key = entry.get("source_year_input")
    if not key or not canonical_input or canonical_input.get(key) is None:
        return refs
    # Only canonical years, TaxYear enum identifiers and ISO dates select a version.
    value = str(canonical_input[key])
    year = re.fullmatch(r"y?([0-9]{4})", value) or re.fullmatch(r"([0-9]{4})-[0-9]{2}-[0-9]{2}", value)
    if year is None:
        return refs
    year_end = f"{year[1]}-12-31"
    omit = set()
    for source, designation in refs:
        article, _, day = designation.partition(".")
        if source == "fiscal_code" and day.endswith("-12-31") and (source, article) in refs:
            omit.add((source, article if day == year_end else designation))
    return tuple(ref for ref in refs if ref not in omit)


def card(rule: str, language: str = "en") -> dict:
    """Describe the calculation. Inputs include conditional options, not a required-field checklist."""
    if language not in {"en", "ro"}:
        raise ValueError(f"Unknown rule card language: {language}")
    entry = _GUIDANCE[rule]
    given, returned = _positions(rule, language)
    return {
        "rule": rule,
        "declaration": NAMES[rule],
        **({"requested_outputs": entry["requested_outputs"]} if "requested_outputs" in entry else {}),
        **entry[language],
        "related": entry["related"],
        "inputs": list(given),
        "outputs": list(returned),
        "sources": [{"source": source, "designation": ref} for source, ref in card_sources(rule)],
    }


def card_tier(rule: str) -> str | None:
    """Return optional routing tier metadata (for example 'primary') declared on the card."""
    return _GUIDANCE[rule].get("tier")


def card_area(rule: str) -> str | None:
    """Return optional stable coverage-area override declared on the card."""
    return _GUIDANCE[rule].get("area")


def card_route_article(rule: str) -> str | None:
    """Return optional Fiscal Code routing article hint declared on the card."""
    return _GUIDANCE[rule].get("route_article")


@cache
def route_label(rule: str) -> str:
    """Provide the selection criteria before routing. The chosen rule supplies its complete schema."""
    entry = _GUIDANCE[rule]
    en = entry["en"]
    return (
        f"{en['name']} · {en['purpose']} | Inputs: {en['evidence']} | "
        f"Outside scope: {en['excludes']} | Related: {entry['related']}"
    )
