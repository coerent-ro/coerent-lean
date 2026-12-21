# ABOUTME: Reports Lean and catalog names that break the NAMING.md rules listed in the docstring, one count per rule.
# ABOUTME: Exits 0 unless --strict is given and a rule has findings outside the exceptions file.
"""Run from the repository root.

    python -m scripts.naming_lint            # report
    python -m scripts.naming_lint --strict   # fail when any rule has findings
    python -m scripts.naming_lint --json     # machine-readable counts

An exception is one line `rule<TAB>finding` in scripts/naming_exceptions.tsv, with the finding
written exactly as the report prints it. Each finding is reported once per rule. The public-id rules
read the Lean name behind each catalog entry, not its snake_case ID. The lint checks only these
rules of NAMING.md:

    module-in-numbered-layer           a module path has no L1, L2 or L3 layer
    module-name-gold                   a module name has no _Gold
    module-name-process-word           a module name has no model word (Opus, Astra, Neon, Carbon),
                                       and its path has no Batch<letter> directory
    module-name-year                   a module name has no year outside an act number
    function-verb                      a def whose declared result type is a Verdict does not start with
                                       resolve, check, compute, apply, classify, assess, determine or ask
    type-suffix                        a structure or inductive does not end in Input, Inputs, Outcome, Decision,
                                       Assessment, Output, Report, Type or State
    bani-name-typed-rat                a name declared with type Rat ends in ExactBani, not in Bani. It reads
                                       declaration parameters, structure fields, constructor binders,
                                       fun, ∀, ∃ and let binders, and declarations whose result type is Rat.
                                       A cast declares no name.
    private-date-helper                no leap-year or day conversion helper outside Core
    private-date-type                  no year, month and day structure outside Core
    declaration-gold                   no Gold, in any case, in a declaration name, theorems included,
                                       except in modules whose legal subject includes gold
    declaration-year                   no year outside an act number in a def, structure, inductive or abbrev name
    theorem-process-word               no model, review or process word in a theorem or lemma name
    superscript-notation               no _sup<N> in a declaration name
    public-id-article-notation         a catalog name writes Art<N>s<K>, not _sup<N> or Art<N>_<M>
    public-id-trailing-article-number  a catalog name puts the article after the verb, not at the end.
                                       A trailing form number (D112) or act number (Oug153) is allowed.
    public-id-year                     a catalog name has no year outside an act number
    public-id-verb                     a catalog name starts with eval, is, has or can
    glossary-term                      a Lean name (module path part, namespace, declaration, structure field,
                                       constructor) or a backend input-model class or field holds no form
                                       that data/glossary.tsv rejects. The finding names the form to use.
                                       Catalog names derive from the Lean names and are not read twice.

Limits: declarations are read with patterns, not a Lean parser. function-verb sees only defs that
state their result type. bani-name-typed-rat sees only the type written as exactly `Rat`.
glossary-term compares word segments, split at capitals, underscores and digits; it cannot tell apart
two terms that share a segment, so the glossary does not list such a segment as a rejected form.
"""

from __future__ import annotations

import argparse
import ast
import csv
import json
import re
import sys
from collections import defaultdict
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
LEAN = next(p for p in (ROOT / "lean", ROOT / "lean-poc") if p.is_dir())
RULES = ROOT / "app/backend/rules"
EXCEPTIONS = Path(__file__).with_name("naming_exceptions.tsv")
GLOSSARY = ROOT / "data/glossary.tsv"
PYTHON_MODELS = ROOT / "app/backend"

DECLARATION = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
    r"(def|structure|inductive|abbrev|theorem|lemma)\s+([A-Za-z_][\w.']*)",
    re.M,
)
NEXT_TOP_LEVEL_LINE = re.compile(r"\n(?=\S)")
HEADER_END = re.compile(r":=|\bwhere\b|\n\s*\|")
OPEN, CLOSE = "([{⦃", ")]}⦄"
BINDER = re.compile(r"^\s*([\w'][\w'\s]*?)\s*:\s*(.*?)\s*(?::=.*)?$", re.S)
BINDER_GROUP = re.compile(r"[(\[{⦃]([^()\[\]{}⦃⦄]*)[)\]}⦄]")
FUN_BINDERS = re.compile(r"(?:\bfun|λ|∀|∃)((?:\s*[(\[{⦃][^()\[\]{}⦃⦄]*[)\]}⦄])+)")
CONSTRUCTOR_BINDERS = re.compile(r"^\s*\|\s*[\w'.]+((?:\s*[(\[{⦃][^()\[\]{}⦃⦄]*[)\]}⦄])+)", re.M)
STRUCTURE_FIELD = re.compile(r"^[ \t]+([\w'][\w' \t]*?)[ \t]*:[ \t]*(\S[^\n]*?)[ \t]*(?::=[^\n]*)?$", re.M)
LET = re.compile(r"\blet\s+([\w']+)\s*:\s*([^\n]*?)\s*:=")
EXACT_BANI = re.compile(r"(^e|E)xactBani$")
VERDICT_HEAD = re.compile(r"^[\s(]*(?:[\w']+\.)*Verdict\b")
FORM_OR_ACT_NUMBER = re.compile(r"(D|Oug|Og|Hg|Legea|Law|Opanaf|Omfp)\d+$")
GOLD = re.compile(r"(?i)gold")
DATE_STRUCTURE = re.compile(r"^structure\s+(\w+)[^\n]*\n((?:[ \t]+[^\n]*\n)+)", re.M)
DATE_FIELDS = [re.compile(rf"^\s*\(?\s*({names})\s*:", re.M) for names in ("year|y", "month|m", "day|d")]
GOLD_SUBJECT_STEM = re.compile(r"(?:^|_)Art0?313(?:_|$)")
GOLD_PROCESS = re.compile(r"(?i)(?:_gold(?:_|$)|gold_(?:cites|citations|regressions|audit|div\d|reg_|mutant_))")
DOMAIN_GOLD = re.compile(
    r"(?i)(?:investmentGold|goldBar|goldCoin|gold_coin|goldRaw|goldSupplier|goldPrincipal"
    r"|goldIntermediary|optToTaxGold|goldObligations|brokerGold|isGold\b)"
)
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)

MODEL_WORDS = r"Opus|Astra\d*|Neon|Carbon"
PROCESS_WORDS = re.compile(
    rf"(?i)({MODEL_WORDS}|audit|lane_[a-z]\b|blocker\d|regression|\breg_|wave|tier\d|phase\d|round\d|_v\d\b)"
)
ACT_NUMBER = re.compile(r"(?i)(oug|og|hg|legea|law|l|opanaf|omfp|reg|dir)_?\d+_(19|20)\d\d")
YEAR = re.compile(r"(?<!\d)20(2[4-9]|3\d)(?:(?:0[1-9]|1[0-2])(?:0[1-9]|[12]\d|3[01]))?(?!\d)")
OTHER_VERB = re.compile(r"^(resolve|check|compute|apply|classify|assess|determine|ask)(?=[A-Z_])")
RETIRED_TYPE_SUFFIX = re.compile(r"(Inputs?|Outcome|Decision|Assessment|Output|Report|Type|State)$")
DATE_HELPER = re.compile(r"^(isLeapYear|isLeap|dayToYmd|civilFromDay|daysInMonth)$")
SUPERSCRIPT = re.compile(r"_sup\d")
NAMESPACE = re.compile(r"^namespace\s+([\w.']+)", re.M)
CONSTRUCTOR = re.compile(r"^\s*\|\s*([\w'.]+)", re.M)
SEGMENT = re.compile(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+|\d+")


class Declaration(NamedTuple):
    kind: str
    name: str
    binders: list  # (names, type) of each bracketed group before the declared type
    type: str  # the declared type, "" when the header states none
    body: str  # the text after the header, up to the next declaration or top-level line


def split_header(text):
    """Returns the top-level binder groups, the declared type and the offset where the header ends."""
    depth, start, colon, groups = 0, 0, None, []
    end = len(text)
    for i, char in enumerate(text):
        if char in OPEN:
            depth += 1
            if depth == 1:
                start = i + 1
        elif char in CLOSE:
            depth -= 1
            if depth == 0 and colon is None:
                groups.append(text[start:i])
        elif depth == 0:
            if HEADER_END.match(text, i):
                end = i
                break
            if char == ":" and colon is None:
                colon = i
    return groups, text[colon + 1 : end].strip() if colon is not None else "", end


def binders(groups):
    for group in groups:
        match = BINDER.match(group)
        if match:
            yield match.group(1).split(), match.group(2)


def declarations(source):
    matches = list(DECLARATION.finditer(source))
    for match, following in zip(matches, matches[1:] + [None]):
        stop = following.start() if following else len(source)
        top_level = NEXT_TOP_LEVEL_LINE.search(source, match.end(), stop)
        region = source[match.end() : top_level.start() if top_level else stop]
        groups, declared_type, end = split_header(region)
        kind, name = match.groups()
        yield Declaration(kind, name.rsplit(".", 1)[-1], list(binders(groups)), declared_type, region[end:])


def result_type(declared_type):
    """Returns the part of a type after its last top-level arrow."""
    depth, start = 0, 0
    for i, char in enumerate(declared_type):
        depth += (char in OPEN) - (char in CLOSE)
        if depth == 0 and declared_type.startswith(("→", "->"), i):
            start = i + (1 if char == "→" else 2)
    return declared_type[start:]


def rat_typed_names(declaration):
    """Yields the names this declaration declares with type Rat, qualified by the declaration."""
    if declaration.type == "Rat":
        yield declaration.name
    typed = list(declaration.binders)
    for groups in FUN_BINDERS.findall(declaration.type + "\n" + declaration.body):
        typed += binders(BINDER_GROUP.findall(groups))
    if declaration.kind == "inductive":
        for groups in CONSTRUCTOR_BINDERS.findall(declaration.body):
            typed += binders(BINDER_GROUP.findall(groups))
    if declaration.kind == "structure":
        typed += [(names.split(), field_type) for names, field_type in STRUCTURE_FIELD.findall(declaration.body)]
    typed += [([name], let_type) for name, let_type in LET.findall(declaration.body)]
    for names, declared_type in typed:
        if declared_type == "Rat":
            for name in names:
                yield f"{declaration.name}.{name}"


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
    for path in sorted((LEAN / "RoFiscal").rglob("*.lean")):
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
        source = COMMENT.sub("", path.read_text(encoding="utf-8"))
        for declaration in declarations(source):
            kind, name = declaration.kind, declaration.name
            where = f"{relative}: {name}"
            if kind == "def" and OTHER_VERB.search(name) and VERDICT_HEAD.match(result_type(declaration.type)):
                found["function-verb"].append(where)
            if kind in ("structure", "inductive") and RETIRED_TYPE_SUFFIX.search(name):
                found["type-suffix"].append(where)
            if kind == "def" and DATE_HELPER.search(name) and not in_core:
                found["private-date-helper"].append(where)
            if kind in ("theorem", "lemma") and PROCESS_WORDS.search(name):
                found["theorem-process-word"].append(where)
            if GOLD.search(name) and (
                GOLD_PROCESS.search(name)
                or (not GOLD_SUBJECT_STEM.search(stem) and not DOMAIN_GOLD.search(name))
            ):
                found["declaration-gold"].append(where)
            if kind not in ("theorem", "lemma") and time_scoped(name):
                found["declaration-year"].append(where)
            if SUPERSCRIPT.search(name):
                found["superscript-notation"].append(where)
            for qualified in rat_typed_names(declaration):
                if qualified.endswith("Bani") and not EXACT_BANI.search(qualified.rsplit(".", 1)[-1]):
                    found["bani-name-typed-rat"].append(f"{relative}: {qualified}")
        if not in_core:
            for name, body in DATE_STRUCTURE.findall(source):
                if all(fields.search(body) for fields in DATE_FIELDS):
                    found["private-date-type"].append(f"{relative}: {name}")
    for name in catalog_ids():
        if SUPERSCRIPT.search(name) or re.search(r"Art\d+_(?!\d+Days?(?=[A-Z_]|$))\d", name):
            found["public-id-article-notation"].append(name)
        elif (
            re.search(r"(?<![A-Za-z]t)(?<!\d)\d{2,3}$", name)
            and not re.search(r"Art\d+(s\d+)?$", name)
            and not FORM_OR_ACT_NUMBER.search(name)
        ):
            found["public-id-trailing-article-number"].append(name)
        if time_scoped(name):
            found["public-id-year"].append(name)
        if not re.match(r"(eval|is|has|can)[A-Z]", name):
            found["public-id-verb"].append(name)
    found["glossary-term"] = glossary_findings()
    return {rule: list(dict.fromkeys(names)) for rule, names in found.items()}


def lean_names():
    """Yields (location, name) for each module path part, namespace, declaration, structure field and constructor."""
    for path in sorted((LEAN / "RoFiscal").rglob("*.lean")):
        relative = path.relative_to(LEAN).as_posix()
        parts = relative.removesuffix(".lean").split("/")
        for depth, part in enumerate(parts, 1):
            yield "/".join(parts[:depth]), part
        source = COMMENT.sub("", path.read_text(encoding="utf-8"))
        for namespace in NAMESPACE.findall(source):
            yield relative, namespace
        for declaration in declarations(source):
            yield relative, declaration.name
            if declaration.kind == "structure":
                for names, _ in STRUCTURE_FIELD.findall(declaration.body):
                    for name in names.split():
                        yield relative, f"{declaration.name}.{name}"
            if declaration.kind == "inductive":
                for name in CONSTRUCTOR.findall(declaration.body):
                    yield relative, f"{declaration.name}.{name}"


def python_names():
    """Yields (location, name) for each class and annotated class field of the backend input models."""
    for path in sorted(PYTHON_MODELS.glob("*.py")):
        relative = path.relative_to(ROOT).as_posix()
        for node in ast.parse(path.read_text(encoding="utf-8")).body:
            if isinstance(node, ast.ClassDef):
                yield relative, node.name
                for item in node.body:
                    if isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name):
                        yield relative, f"{node.name}.{item.target.id}"


def segments(name):
    return SEGMENT.findall(name)


class GlossaryForm(NamedTuple):
    key: tuple  # the form's segments, lower case unless exact
    exact: bool  # the form differs from the identifier only in capitals, so it matches in exact case
    form: str
    use: str  # the identifier form of the glossary row


def glossary():
    """Returns the identifier forms and the rejected forms of the glossary, each indexed by first segment."""
    chosen, rejected = defaultdict(list), defaultdict(list)
    with GLOSSARY.open(encoding="utf-8", newline="") as file:
        for row in csv.DictReader(file, delimiter="\t", quoting=csv.QUOTE_NONE):
            use = row["identifier"]
            key = tuple(s.lower() for s in segments(use))
            chosen[key[0]].append(GlossaryForm(key, False, use, use))
            for form in filter(None, (entry.split(":")[0].strip() for entry in row["rival_forms"].split(";"))):
                exact = form.lower() == use.lower()
                key = tuple(s if exact else s.lower() for s in segments(form))
                rejected[key[0].lower()].append(GlossaryForm(key, exact, form, use))
    return chosen, rejected


def rejected_forms(name, chosen, rejected):
    """Returns the rejected forms a name holds. A form inside a span that spells an identifier form is not
    rejected, so Tva in eTva (ETva) and Agri in AgriFood stay; a capitals variant is rejected anywhere."""
    parts = segments(name)
    lowered = [part.lower() for part in parts]
    # A lower-case segment (camelCase head, snake_case) is read as a capitalised word, so Microenterprise
    # and CarryForward are found in microenterpriseTaxpayer and carry_forward, while cass never reads as CASS.
    cased = [part[:1].upper() + part[1:] if part.islower() else part for part in parts]

    def at(entry, i):
        window = cased[i : i + len(entry.key)] if entry.exact else lowered[i : i + len(entry.key)]
        return tuple(window) == entry.key

    covered = set()
    for i, part in enumerate(lowered):
        for entry in chosen.get(part, ()):
            if at(entry, i):
                covered.update(range(i, i + len(entry.key)))
    held = []
    for i, part in enumerate(lowered):
        for entry in rejected.get(part, ()):
            span = set(range(i, i + len(entry.key)))
            if at(entry, i) and (entry.exact or not span & covered):
                held.append(entry)
    return list(dict.fromkeys(held))


def glossary_findings():
    chosen, rejected = glossary()
    found = []
    for location, name in [*lean_names(), *python_names()]:
        held = rejected_forms(name, chosen, rejected)
        if held:
            found.append(f"{location}: {name} ({', '.join(f'{e.form} -> {e.use}' for e in held)})")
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
