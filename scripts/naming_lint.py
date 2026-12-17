# ABOUTME: Reports Lean and catalog names that break the rules in NAMING.md, one count per rule.
# ABOUTME: Exits 0 unless --strict is given and a rule has findings outside the exceptions file.
"""Run from the repository root.

    python -m scripts.naming_lint            # report
    python -m scripts.naming_lint --strict   # fail when any rule has findings
    python -m scripts.naming_lint --json     # machine-readable counts

An exception is one line `rule<TAB>name` in scripts/naming_exceptions.tsv.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = next(p for p in (ROOT / "lean", ROOT / "lean-poc") if p.is_dir())
RULES = ROOT / "app/backend/rules"
EXCEPTIONS = Path(__file__).with_name("naming_exceptions.tsv")

DECLARATION = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
    r"(def|structure|inductive|abbrev|theorem|lemma)\s+([A-Za-z_][\w.']*)",
    re.M,
)
RAT_BANI_FIELD = re.compile(r"\b(\w*Bani)\s*:\s*Rat\b")
DATE_STRUCTURE = re.compile(r"^structure\s+(\w+)[^\n]*\n((?:[ \t]+[^\n]*\n)+)", re.M)
DATE_FIELDS = [re.compile(rf"^\s*\(?\s*({names})\s*:", re.M) for names in ("year|y", "month|m", "day|d")]
GOLD_AS_SUBJECT = re.compile(r"313|SpecialVat|VATSpecial|Art83_98|Art96")
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)

MODEL_WORDS = r"Opus|Astra\d*|Neon|Carbon"
PROCESS_WORDS = re.compile(
    rf"(?i)({MODEL_WORDS}|audit|lane_[a-z]\b|blocker\d|regression|\breg_|wave|tier\d|phase\d|round\d|_v\d\b)"
)
ACT_NUMBER = re.compile(r"(?i)(oug|og|hg|legea|law|l|opanaf|omfp|reg|dir)_?\d+_(19|20)\d\d")
YEAR = re.compile(r"20(2[4-9]|3\d)")
OTHER_VERB = re.compile(r"^(resolve|check|compute|apply|classify|assess|determine|ask)(?=[A-Z_])")
RETIRED_TYPE_SUFFIX = re.compile(r"(Inputs?|Outcome|Decision|Assessment|Output|Report|Type|State)$")
DATE_HELPER = re.compile(r"^(isLeapYear|isLeap|dayToYmd|civilFromDay|daysInMonth)$")


def lean_files():
    return sorted(p for p in (LEAN / "RoFiscal").rglob("*.lean"))


def declarations(path):
    source = COMMENT.sub("", path.read_text(encoding="utf-8"))
    for kind, name in DECLARATION.findall(source):
        yield kind, name.rsplit(".", 1)[-1]


def catalog_ids():
    ids = []
    for filename in ("entries.tsv", "exports.tsv"):
        with (RULES / filename).open(encoding="utf-8", newline="") as file:
            for row in csv.DictReader(file, delimiter="\t"):
                if row["coverage"] == "catalog":
                    ids.append(row["declaration"].rsplit(".", 1)[-1])
    return ids


def time_scoped(name):
    return bool(YEAR.search(ACT_NUMBER.sub("", name)))


def findings():
    found = defaultdict(list)
    for path in lean_files():
        relative = path.relative_to(LEAN).as_posix()
        stem = path.stem
        if re.search(r"/L[123]/", "/" + relative):
            found["module-in-numbered-layer"].append(relative)
        if "_Gold" in stem:
            found["module-name-gold"].append(relative)
        if re.search(MODEL_WORDS, stem) or re.search(r"/Batch[A-Z]/", "/" + relative):
            found["module-name-process-word"].append(relative)
        if time_scoped(stem):
            found["module-name-year"].append(relative)
        in_core = relative.startswith("RoFiscal/Core/")
        for kind, name in declarations(path):
            where = f"{relative}: {name}"
            if kind == "def" and OTHER_VERB.search(name):
                found["function-verb"].append(where)
            if kind in ("structure", "inductive") and RETIRED_TYPE_SUFFIX.search(name):
                found["type-suffix"].append(where)
            if kind == "def" and DATE_HELPER.search(name) and not in_core:
                found["private-date-helper"].append(where)
            if kind in ("theorem", "lemma"):
                if PROCESS_WORDS.search(name):
                    found["theorem-process-word"].append(where)
            elif "Gold" in name and not GOLD_AS_SUBJECT.search(stem):
                found["declaration-gold"].append(where)
            if kind not in ("theorem", "lemma") and time_scoped(name):
                found["declaration-year"].append(where)
            if "_sup" in name and re.search(r"_sup\d+_?", name):
                found["superscript-notation"].append(where)
        source = COMMENT.sub("", path.read_text(encoding="utf-8"))
        for field in RAT_BANI_FIELD.findall(source):
            if not field.endswith("ExactBani"):
                found["bani-name-typed-rat"].append(f"{relative}: {field}")
        if not in_core:
            for name, body in DATE_STRUCTURE.findall(source):
                if all(fields.search(body) for fields in DATE_FIELDS):
                    found["private-date-type"].append(f"{relative}: {name}")
    for name in catalog_ids():
        if re.search(r"_sup\d+_?", name) or re.search(r"Art\d+_\d", name):
            found["public-id-article-notation"].append(name)
        elif re.search(r"(?<![A-Za-z]t)(?<!\d)\d{2,3}$", name) and not re.search(r"Art\d+(s\d+)?$", name):
            found["public-id-trailing-article-number"].append(name)
        if time_scoped(name):
            found["public-id-year"].append(name)
        if not re.match(r"(eval|is|has|can)[A-Z]", name):
            found["public-id-verb"].append(name)
    return found


def exceptions():
    if not EXCEPTIONS.exists():
        return set()
    with EXCEPTIONS.open(encoding="utf-8", newline="") as file:
        return {(row[0], row[1]) for row in csv.reader(file, delimiter="\t") if len(row) == 2}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    allowed = exceptions()
    report = {
        rule: [name for name in names if (rule, name) not in allowed]
        for rule, names in sorted(findings().items())
    }
    if args.json:
        print(json.dumps({rule: len(names) for rule, names in report.items()}, indent=2))
    else:
        for rule, names in report.items():
            print(f"{len(names):6d}  {rule}")
            for name in names[: args.examples]:
                print(f"        {name}")
        print(f"{sum(map(len, report.values())):6d}  total")
    return 1 if args.strict and any(report.values()) else 0


if __name__ == "__main__":
    sys.exit(main())
