# ABOUTME: Gives agents bilingual descriptions of the reviewed fiscal calculations and their typed positions.
# ABOUTME: Uses the same rule identities and guidance for search results, detailed tools and the prompt index.

from __future__ import annotations

import json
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


def card(rule: str, language: str = "en") -> dict:
    """Describe the calculation. Inputs include conditional options, not a required-field checklist."""
    if language not in {"en", "ro"}:
        raise ValueError(f"Unknown rule card language: {language}")
    entry = _GUIDANCE[rule]
    given, returned = _positions(rule, language)
    sources = RULE_SOURCES.get(rule, ())
    if rule == "evalArt68ProfessionalAttire":
        # The proof display further narrows these references using the confirmed context.
        sources = (*sources, ("legea_51_1995", "46"), ("legea_36_1995", "72"))
    elif not sources:
        sources = [("fiscal_code", article) for article in entry.get("articles", ())]
    return {
        "rule": rule,
        "declaration": NAMES[rule],
        **entry[language],
        "related": entry["related"],
        "inputs": list(given),
        "outputs": list(returned),
        "sources": [{"source": source, "designation": ref} for source, ref in sources],
    }


@cache
def route_label(rule: str) -> str:
    """Provide the selection criteria before routing. The chosen rule supplies its complete schema."""
    entry = _GUIDANCE[rule]
    en = entry["en"]
    return (
        f"{en['name']} · {en['purpose']} | Inputs: {en['evidence']} | "
        f"Outside scope: {en['excludes']} | Related: {entry['related']}"
    )
