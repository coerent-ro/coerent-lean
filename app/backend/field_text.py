# ABOUTME: Loads the bilingual label table: field names, engine names, option labels, question texts and fixed texts.
# ABOUTME: The display module words every input, option and result from this one table.

import json
import logging
import re
from pathlib import Path

from app.backend.counties import county_directory
from app.backend.municipal import CITIES
from app.backend.rules.contract import NAMES, options, title, words

_TABLE = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf-8"))
# Names of inputs and result fields, and the words for the statuses a proof reports.
LABELS: dict[str, dict[str, str]] = _TABLE["labels"]
ENGINES: dict[str, dict[str, str]] = _TABLE["engines"]
# The label of each value a field accepts, written for that field.
OPTIONS: dict[str, dict[str, dict[str, str]]] = _TABLE["options"]
OPTIONS["debt_exclusions"] = {
    key: OPTIONS["rescheduling_bars"][key]
    for key in ("revoked_plan", "excise", "unpaid_state_aid", "withholding", "gambling")
}
OPTIONS["debt_exclusions"]["other_excluded_debt"] = {
    "en": "Other excluded amount under Art. 184(6)(b)-(d) or Art. 209^1(6)(b)-(e)",
    "ro": "Altă sumă exclusă prin art. 184 alin. (6) lit. b)-d) sau art. 209^1 alin. (6) lit. b)-e)",
}
OPTIONS["property_city"] = {
    city: {"ro": row["display_name"], "en": row["display_name"]} for city, row in CITIES.items()
}
QUESTIONS: dict[str, dict[str, str]] = _TABLE["questions"]
# Fixed sentences, headings and statuses the server writes around the fields; a `{name}` marks a gap it fills.
TEXTS: dict[str, dict[str, str]] = _TABLE["texts"]


def _same_everywhere() -> dict[str, dict[str, str]]:
    seen: dict[str, list[dict[str, str]]] = {}
    for values in OPTIONS.values():
        for value, text in values.items():
            # Numeric codes name choices within their own field. The same digits elsewhere can be quantities.
            if value.isdecimal():
                continue
            seen.setdefault(value, []).append(text)
    return {value: texts[0] for value, texts in seen.items() if all(text == texts[0] for text in texts)}


Text = dict[str, str]

# Option values that read the same for every field that takes them; a result that echoes such a value uses it.
VALUE_LABELS: dict[str, Text] = _same_everywhere()
OPTIONS["norm_county"] = {
    code: {"ro": info["county"], "en": info["county"]} for code, info in county_directory().items()
}
OPTIONS["rule"] = {name: title(name) for name in NAMES}
# Per-calculation labels and option sets keyed by rule selector, avoiding cross-rule overwrites on shared keys.
RULE_LABELS: dict[str, dict[str, Text]] = {}
RULE_OPTIONS: dict[str, dict[str, dict[str, Text]]] = {}
for rule in NAMES:
    rule_labels = RULE_LABELS.setdefault(rule, {})
    rule_options = RULE_OPTIONS.setdefault(rule, {})
    for position in words(rule):
        rule_labels[position.key] = position.label
        if variants := options(position):
            rule_options[position.key] = variants


logger = logging.getLogger("rofiscal.display")

# Keys and values that were shown without a written label. Tests read it; a release keeps it empty.
FALLBACKS: set[tuple[str, str]] = set()

_ACRONYMS = re.compile(
    r"\b(pfa|cas|cass|d212|imca|vat|eu|ro|bnr|ecb|cpf|sme|rd|ytd|fy|hg|opanaf|srl|cim|dtt|cit|pit|saft|oug|caen)\b", re.I
)


def tidy_label(kind: str, key: str) -> Text:
    """Readable words for an identifier that has no written label, in place of the identifier itself."""
    if (kind, key) not in FALLBACKS:
        FALLBACKS.add((kind, key))
        logger.warning("no written label for %s %r", kind, key)
    words = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", key).replace("_", " ").strip().lower()
    words = _ACRONYMS.sub(lambda m: m.group(0).upper(), words)
    text = words[:1].upper() + words[1:]
    return {"en": text, "ro": text}


def field_options(key: str, *, rule: str | None = None) -> dict[str, Text]:
    """The option labels for `key`, scoped to `rule` for catalog calculations so engine options never leak."""
    if rule and rule in RULE_OPTIONS:
        if key == "rule":
            return OPTIONS["rule"]
        scoped = RULE_OPTIONS[rule]
        if found := scoped.get(key):
            return found
        if "." in key:
            unindexed = ".".join(part.partition("[")[0] for part in key.split("."))
            if found := scoped.get(unindexed):
                return found
        return {}
    return OPTIONS.get(key, {})


def name_label(key: str, *, rule: str | None = None) -> Text:
    """The label of an input or result field. A path such as `dividends[0].gross_lei` reads "Dividends 1 · Gross"."""
    scoped = RULE_LABELS.get(rule) if rule else None
    if "." not in key and "[" not in key:
        return (scoped.get(key) if scoped else None) or LABELS.get(key) or tidy_label("name", key)
    if scoped:
        if key in scoped:
            return scoped[key]
        if "." in key:
            unindexed = ".".join(part.partition("[")[0] for part in key.split("."))
            if unindexed in scoped:
                return scoped[unindexed]
    parts = []
    for part in key.split("."):
        name, _, index = part.partition("[")
        text = (scoped.get(name) if scoped else None) or LABELS.get(name) or tidy_label("name", name)
        number = f" {int(index.rstrip(']')) + 1}" if index else ""
        parts.append({lang: text[lang] + number for lang in ("en", "ro")})
    return {lang: " · ".join(part[lang] for part in parts) for lang in ("en", "ro")}
