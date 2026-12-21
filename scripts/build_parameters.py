# ABOUTME: Writes the dated legal parameters in data/parameters/*.json as Lean schedules and as one review sheet.
# ABOUTME: With --check it writes nothing and fails when a generated file differs from the data.
"""Run from the repository root.

    python -m scripts.build_parameters           # write lean-poc/RoFiscal/Parameters and reports/parameters.md
    python -m scripts.build_parameters --check   # fail on drift

Each file in data/parameters holds one family:

    {"module": "Payroll",
     "parameters": [
       {"name": "minimumGrossWage",
        "title": {"en": "...", "ro": "..."},
        "unit": "lei",
        "steps": [{"from": "2025-01-01", "value": "4050", "act": "HG nr. 1506/2024", "provision": "art. 1",
                   "evidence": [{"file": "law_texts/hg_1506_2024.json", "quote": "la suma de 4.050 lei lunar"}]}]}]}

A step applies from its date until the next step starts. A step with "value": null says that the law
holds no value from that day, for a value repealed without a successor. A parameter with such a step is
written to Lean as a schedule of optional values, so a rule reads `some v` or `none`, each with its act.
"in_force_before_coverage": true on the earliest step says that the law set the value earlier than the
step's date, which is only the first day the model covers. The review sheet then reads "in force before"
on that row. The Lean schedule is the same with or without the mark. The step's evidence quotes the stored
words that date the value before that day.
"note": {"en": ..., "ro": ...} on a step says what the stored texts do not settle about it, for example a
period between two texts. The review sheet prints it under the table.
"published_before" marks a value that an act publishes period by period: it is the first day without a
published value. Units: lei (written to Lean in bani), lei3 (an amount in lei with three decimals, written
to Lean in thousandths of a leu), eur, percent, count, rate4 (an exchange rate with four decimals) and date.

"evidence" lists the stored law text behind a step: a file under data/processed and words quoted from
one text field of it, which carry the value or the start date. Every step needs at least one entry. Every
run reads each file and fails when a quote does not occur in it after runs of whitespace are reduced to
one space on both sides.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from datetime import date
from decimal import Decimal
from fractions import Fraction
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/parameters"
LAW = ROOT / "data/processed"
LEAN = ROOT / "lean-poc/RoFiscal"
SHEET = ROOT / "reports/parameters.md"

LEAN_TYPE = {"lei": "Nat", "lei3": "Nat", "eur": "Nat", "percent": "Rate", "count": "Nat", "rate4": "Nat", "date": "Day"}
UNIT_TITLE = {
    "lei": "lei",
    "lei3": "lei",
    "eur": "EUR",
    "percent": "%",
    "count": "",
    "rate4": "lei / EUR",
    "date": "",
}


def lean_day(text: str) -> str:
    day = date.fromisoformat(text)
    return f"ymd {day.year} {day.month} {day.day}"


def lean_value(unit: str, text: str) -> str:
    if unit == "date":
        return f"({lean_day(text)})"
    number = Decimal(text)
    if unit == "percent":
        rate = Fraction(number) / 100
        return f"{{ num := {rate.numerator}, den := {rate.denominator}, den_pos := by decide }}"
    scale = {"lei": 100, "lei3": 1000, "rate4": 10000, "eur": 1, "count": 1}[unit]
    scaled = number * scale
    if scaled != scaled.to_integral_value() or scaled < 0:
        raise ValueError(f"{text!r} is not a whole non-negative number of the smallest {unit} unit")
    return str(int(scaled))


def lean_string(text: str) -> str:
    return json.dumps(text, ensure_ascii=False)


def normalised(text: str) -> str:
    return " ".join(text.split())


def text_fields(node) -> list[str]:
    if isinstance(node, str):
        return [normalised(node)]
    if isinstance(node, dict):
        node = list(node.values())
    if isinstance(node, list):
        return [text for child in node for text in text_fields(child)]
    return []


@cache
def law_text(name: str) -> str:
    """Every text field of a data/processed file, normalised and joined so that no quote spans two fields."""
    path = (LAW / name).resolve()
    if not path.is_relative_to(LAW.resolve()) or not path.is_file():
        raise ValueError(f"{name} is not a file under data/processed")
    raw = path.read_text(encoding="utf-8")
    loaded = [json.loads(line) for line in raw.splitlines() if line.strip()] if path.suffix == ".jsonl" else json.loads(raw)
    return "\0".join(text_fields(loaded))


def check_evidence(where: str, step: dict) -> None:
    if not step.get("evidence"):
        raise ValueError(f"{where}: the step from {step['from']} needs evidence from the stored law text")
    for entry in step["evidence"]:
        quote = normalised(entry["quote"])
        if not quote:
            raise ValueError(f"{where}: the step from {step['from']} has an empty quote from {entry['file']}")
        if quote not in law_text(entry["file"]):
            raise ValueError(f"{where}: the step from {step['from']} quotes words not found in {entry['file']}: {quote!r}")


def families() -> list[dict]:
    loaded = [json.loads(path.read_text(encoding="utf-8")) | {"file": path.name} for path in sorted(DATA.glob("*.json"))]
    names: set[str] = set()
    for family in loaded:
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", family["module"]):
            raise ValueError(f"{family['file']}: module {family['module']!r} is not a Lean module name")
        for parameter in family["parameters"]:
            name = parameter["name"]
            where = f"{family['file']}: {name}"
            if not re.fullmatch(r"[a-z][A-Za-z0-9]*", name) or name in names:
                raise ValueError(f"{where}: the name must be a unique Lean identifier in lower camel case")
            names.add(name)
            if parameter["unit"] not in LEAN_TYPE:
                raise ValueError(f"{where}: unknown unit {parameter['unit']!r}")
            for language in ("en", "ro"):
                if not parameter["title"].get(language, "").strip():
                    raise ValueError(f"{where}: the title needs a {language} text")
            steps = parameter["steps"]
            if not steps:
                raise ValueError(f"{where}: at least one step is required")
            starts = [date.fromisoformat(step["from"]) for step in steps]
            if starts != sorted(set(starts)):
                raise ValueError(f"{where}: the steps must start on distinct days, earliest first")
            if steps[0]["value"] is None:
                raise ValueError(f"{where}: the earliest step needs a value")
            for step in steps:
                if "in_force_before_coverage" in step and (step is not steps[0] or step["in_force_before_coverage"] is not True):
                    raise ValueError(f"{where}: only the earliest step can carry in_force_before_coverage, and only as true")
                if not step["act"].strip() or not step["provision"].strip():
                    raise ValueError(f"{where}: the step from {step['from']} needs its act and provision")
                if step["value"] is not None:
                    lean_value(parameter["unit"], step["value"])
                if "note" in step and not all(step["note"].get(language, "").strip() for language in ("en", "ro")):
                    raise ValueError(f"{where}: the note of the step from {step['from']} needs an en and a ro text")
                check_evidence(where, step)
            limit = parameter.get("published_before")
            if limit and date.fromisoformat(limit) <= starts[-1]:
                raise ValueError(f"{where}: published_before must be later than the last step")
    return loaded


def ends(parameter: dict) -> bool:
    return any(step["value"] is None for step in parameter["steps"])


def lean_step(parameter: dict, step: dict) -> str:
    value = "none" if step["value"] is None else lean_value(parameter["unit"], step["value"])
    if ends(parameter) and step["value"] is not None:
        value = f"some {value}"
    return (
        f"{{ first := {lean_day(step['from'])}, value := {value}, "
        f"source := ⟨{lean_string(step['act'])}, {lean_string(step['provision'])}⟩ }}"
    )


def lean_module(family: dict) -> str:
    lines = [
        f"-- ABOUTME: Dated legal parameters of the {family['module']} family, with the act that set each value.",
        f"-- ABOUTME: Generated by scripts/build_parameters.py from data/parameters/{family['file']}. Edit the data, not this file.",
        "",
        "import RoFiscal.Core.Dated",
        "import RoFiscal.Core.Money",
        "",
        f"namespace RoFiscal.Parameters.{family['module']}",
        "",
        "open RoFiscal.Core",
    ]
    for parameter in family["parameters"]:
        name, unit, steps = parameter["name"], parameter["unit"], parameter["steps"]
        value_type = f"(Option {LEAN_TYPE[unit]})" if ends(parameter) else LEAN_TYPE[unit]
        lines += [
            "",
            f"/-- {parameter['title']['en']} -/",
            f"def {name} : Schedule {value_type} :=",
            f"  {{ name := {lean_string(name)}",
            f"    earliest := {lean_step(parameter, steps[0])}",
        ]
        if steps[1:]:
            lines.append("    later := [")
            lines += [f"      {lean_step(parameter, step)}{',' if step is not steps[-1] else ''}" for step in steps[1:]]
            lines.append("    ]")
        else:
            lines.append("    later := []")
        if parameter.get("published_before"):
            lines.append(f"    publishedBefore := some ({lean_day(parameter['published_before'])})")
        lines[-1] += " }"
        lines += ["", f"theorem {name}_wellFormed : {name}.wellFormed = true := by decide +kernel"]
    lines += ["", f"end RoFiscal.Parameters.{family['module']}", ""]
    return "\n".join(lines)


def lean_root(loaded: list[dict]) -> str:
    lines = [
        "-- ABOUTME: Every dated legal parameter, one module per family.",
        "-- ABOUTME: Generated by scripts/build_parameters.py from data/parameters. Edit the data, not this file.",
        "",
    ]
    lines += [f"import RoFiscal.Parameters.{family['module']}" for family in loaded]
    return "\n".join(lines) + "\n"


def shown(unit: str, text: str | None) -> str:
    if text is None:
        return "no value / nicio valoare"
    return f"{text} {UNIT_TITLE[unit]}".strip()


def starts(step: dict) -> str:
    if step.get("in_force_before_coverage"):
        return f"in force before {step['from']} / în vigoare înainte de {step['from']}"
    return step["from"]


def evidence_files(step: dict) -> str:
    stems = dict.fromkeys(Path(entry["file"]).stem for entry in step["evidence"])
    return ", ".join(f"`{stem}`" for stem in stems)


def sheet(loaded: list[dict]) -> str:
    lines = [
        "# Dated legal parameters / Parametri legali cu dată",
        "",
        "Generated by `scripts/build_parameters.py` from `data/parameters`. Each value applies from its date until "
        "the next row of the same parameter starts. \"No value\" means the law holds none from that date. A first row "
        "that reads \"in force before\" holds a value the law set earlier: its date is the first day the model covers, "
        "not the day the law began. The evidence column names the file under `data/processed` whose text the generator "
        "checked for the quoted words.",
        "",
        "Generat de `scripts/build_parameters.py` din `data/parameters`. Fiecare valoare se aplică de la data ei până "
        "la data rândului următor al aceluiași parametru. „Nicio valoare” înseamnă că legea nu prevede niciuna de la "
        "acea dată. Un prim rând cu mențiunea „în vigoare înainte de” conține o valoare stabilită de lege mai devreme: "
        "data lui este prima zi acoperită de model, nu ziua de la care se aplică legea. Coloana de dovezi numește "
        "fișierul din `data/processed` în al cărui text generatorul a verificat cuvintele citate.",
    ]
    for family in loaded:
        lines += ["", f"## {family['module']}"]
        for parameter in family["parameters"]:
            lines += [
                "",
                f"### {parameter['title']['en']} / {parameter['title']['ro']}",
                "",
                f"`{parameter['name']}`",
                "",
                "| From / De la | Value / Valoare | Act | Provision / Prevedere | Evidence / Dovadă |",
                "| --- | --- | --- | --- | --- |",
            ]
            lines += [
                f"| {starts(step)} | {shown(parameter['unit'], step['value'])} | {step['act']} | {step['provision']} "
                f"| {evidence_files(step)} |"
                for step in parameter["steps"]
            ]
            lines += [
                line
                for step in parameter["steps"] if "note" in step
                for line in ("", f"From {step['from']}: {step['note']['en']} / De la {step['from']}: {step['note']['ro']}")
            ]
            if parameter.get("published_before"):
                lines += [
                    "",
                    f"No value is published from {parameter['published_before']}. / "
                    f"Nicio valoare publicată începând cu {parameter['published_before']}.",
                ]
    return "\n".join(lines) + "\n"


def outputs() -> dict[Path, str]:
    loaded = families()
    files = {LEAN / "Parameters" / f"{family['module']}.lean": lean_module(family) for family in loaded}
    files[LEAN / "Parameters.lean"] = lean_root(loaded)
    files[SHEET] = sheet(loaded)
    return files


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        files = outputs()
    except ValueError as error:
        print(f"error: {error}")
        return 1
    stale = [path for path, text in files.items() if not path.exists() or path.read_text(encoding="utf-8") != text]
    extra = [
        path
        for path in (LEAN / "Parameters").glob("*.lean")
        if path not in files and "Generated by scripts/build_parameters.py" in path.read_text(encoding="utf-8")
    ]
    if args.check:
        for path in stale + extra:
            print(f"out of date: {path.relative_to(ROOT)}")
        return 1 if stale or extra else 0
    for path in stale:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(files[path], encoding="utf-8")
    for path in extra:
        path.unlink()
    print(f"{sum(len(family['parameters']) for family in families())} parameters, {len(stale)} files written")
    return 0


if __name__ == "__main__":
    sys.exit(main())
