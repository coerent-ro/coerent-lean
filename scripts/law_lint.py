# ABOUTME: Fast static guardrail for law-change time discipline, blocker coverage, catalog metadata, Lean hygiene, corpus freshness, and public ID freeze.
# ABOUTME: Run as `python -m scripts.law_lint [--root DIR] [--check NAME] [--all] [--json] [--strict | --ci]`.
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import sys
import time
import typing
from collections import defaultdict
from collections.abc import Callable, Set as AbstractSet
from functools import cache
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
RULE_AREAS = ("Articles", "Calculations", "Procedure", "OtherActs")
NON_RUNTIME_AREAS = ("CrossCheck", "Corpus")
EM_DASH = "\u2014"
MAX_LEGACY_STRUCT_DEFAULTS = 172
ALLOWLIST_REL_PATH = Path("scripts/law_lint_allowlist.txt")
ALL_CHECKS = (
    "time-discipline",
    "blocker-coverage",
    "catalog-metadata-integrity",
    "lean-hygiene-and-defaults",
    "corpus-sha-freshness",
    "public-id-freeze",
)
STATUTORY_DATE_RE = re.compile(
    r"^--\s*statutory-date:\s*(?:"
    r"(?:Legea|OUG|OG|OMF|OMFP|HG|OPANAF)\s+(?:nr\.\s*)?[1-9]\d*/(?:199\d|20[0-3]\d)\b"
    r".*(?:\b[Aa]rt\.\s*(?:[1-9]\d*|[IVXLCDM]+\b|unic\b)|\bpct\.\s*[1-9]\d*)"
    r"|Directiva\s+(?:nr\.\s*)?[1-9]\d*/[1-9]\d*(?:/[A-Z]+)?\b.*\b[Aa]rt\.\s*[1-9]\d*"
    r"|(?:Codul fiscal|Codul de procedură fiscală|CPF|Codul muncii)\s+[Aa]rt\.\s*[1-9]\d*"
    r"|ANAF\s+[\wĂÂÎȘȚăâîșț -]+\s+20[0-3]\d\s*\((?:Codul fiscal|CPF)\s+[Aa]rt\.\s*[1-9]\d*"
    r"|ÎCCJ\s+(?:HP|RIL|Decizia)\s+(?:nr\.\s*)?[1-9]\d*/20[0-3]\d\b"
    r")"
)
_CITED_ACT_RE = re.compile(
    r"\b(Legea|OUG|OG|OMF|OMFP|HG|OPANAF|Directiva)\s+(?:nr\.\s*)?([1-9]\d*)/((?:199\d|20[0-3]\d|[1-9]\d*))\b"
)
_CORPUS_ACT_RE = re.compile(
    r"\b(Legea|LEGEA|Legii|LEGII"
    r"|OUG|O\.U\.G\.|Ordonan[țţt]a\s+de\s+urgen[țţt][ăa]|ORDONAN[ȚŢT]A\s+DE\s+URGEN[ȚŢT][ĂA]"
    r"|OG|O\.G\.|Ordonan[țţt]a(?:\s+Guvernului)?|ORDONAN[ȚŢT]A(?:\s+GUVERNULUI)?"
    r"|OMF|O\.M\.F\.|OMFP|O\.M\.F\.P\.|Ordinul\s+ministrului\s+finan[țţt]elor(?:\s+publice)?|ORDINUL\s+MINISTRULUI\s+FINAN[ȚŢT]ELOR(?:\s+PUBLICE)?"
    r"|HG|H\.G\.|Hot[ăa]r[âa]rea(?:\s+Guvernului)?|HOT[ĂA]R[ÂA]REA(?:\s+GUVERNULUI)?"
    r"|OPANAF|O\.P\.A\.N\.A\.F\.)"
    r"\s+(?:nr\.?\s*)?([1-9]\d*)(?:\s*/\s*|\s+din\s+\d{1,2}\s+\S+\s+)((?:199\d|20[0-3]\d))\b"
)
_CORPUS_FNAME_RE = re.compile(r"(?:^|_)(legea|oug|og|omf|omfp|hg|opanaf)_([1-9]\d*)_((?:199\d|20[0-3]\d))\b", re.IGNORECASE)
_BASE_KNOWN_ACTS: frozenset[tuple[str, str]] = frozenset(
    {
        ("LEGEA", "227/2015"),
        ("LEGEA", "207/2015"),
        ("OG", "2/2001"),
        ("LEGEA", "70/2015"),
        ("DIRECTIVA", "2006/112"),
        ("LEGEA", "448/2006"),
    }
)

OUTER_TOK_RE = re.compile(r'/-|--[^\n]*|"(?:\\[\s\S]|[^"\\])*"')
BLOCK_TOK_RE = re.compile(r"/-|-/")
TOP_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped|partial)\s+)*"
    r"(theorem|lemma|example|def|abbrev|structure|inductive|instance|class|section|namespace|end|open|variable|universe|set_option)\b"
)
_DECL_NAME_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped|partial)\s+)*"
    r"(?:def|abbrev|instance)\s+([A-Za-z_][A-Za-z0-9_.']*)\b"
)
_IDENT_TOK_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_.']*\b")
_CMP_OP = r"(?:==|!=|≠|<=|>=|≤|≥|(?<![-:=!<>])=(?![=>])|(?<![-=<|>])<(?![-=>|<])|(?<![-=<|>])>(?![-=>|<]))"
_YEAR_LIT = r"\b(?:202[4-9]|203\d)\b"
TIME_SMELL_RE = re.compile(
    rf"{_CMP_OP}\s*\(*\s*{_YEAR_LIT}"
    rf"|{_YEAR_LIT}(?:\s*:\s*[A-Za-z_][A-Za-z0-9_.]*)?\s*\)*\s*{_CMP_OP}"
    r"|\b(?:2099|9999)\b"
    r"|(?:historicalText|outOfScope).*\b20(?:2[4-9]|3\d)\b|\b20(?:2[4-9]|3\d)\b.*(?:historicalText|outOfScope)"
)
_ENDS_CMP_RE = re.compile(rf"{_CMP_OP}\s*$")
_STARTS_CMP_RE = re.compile(rf"^\s*{_CMP_OP}")
PROP_TYPE_RE = re.compile(r"\bProp\b|[<≤>≥=≠∧∨¬↔∀∃]")
NON_PROP_TYPE_RE = re.compile(r"//|×|\b(?:Subtype|Sigma|PSigma|PProd)\b|^\s*\(*\s*(?:Option|List|Array|Prod|Fin)\b")
FORBIDDEN_RE = re.compile(r"\b(sorry|admit|axiom|unsafe)\b")
YMD_DEF_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?def\s+(lawKnownThrough|snapshotDay)\b[^\n]*:=\s*ymd\s+(\d+)\s+(\d+)\s+(\d+)", re.M)
NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)\s*$")
SECTION_RE = re.compile(r"^section(?:\s+([A-Za-z0-9_.']+))?\s*$")
END_SCOPE_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.']+))?\s*$")
STRUCT_HDR_RE = re.compile(r"^(?:(private|protected)\s+)?structure\s+([A-Za-z0-9_.']+)(?:\s+extends\s+[^\n]+?)?\s+where\s*$")
STRUCT_STOP_RE = re.compile(r"^(?:deriving|end|def|abbrev|theorem|lemma|inductive|structure|namespace|section|private|protected|open|instance|@\[)\b")
OUTPUT_SUFFIXES = ("Result", "Assessment", "Breakdown", "Quote", "AuditSplit", "AllocatedFringeItem", "Consequence", "Sanction", "Recovery")
ZERO_STRUCT_RE = re.compile(r"\{\s*paidBani\s*:=\s*0(?:\s*,\s*[A-Za-z0-9_']+\s*:=\s*none)*\s*\}")
NAT_DEF_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:def|abbrev)\s+([A-Za-z_][\w.']*)\s*:\s*Nat\s*:=\s*(\d+)", re.M)
FK_DEF_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:def|abbrev)\s+([A-Za-z_][\w.']*)\s*:\s*(?:RoFiscal\.Core\.)?FactKey\s*:=\s*([^\n]+)", re.M)
_IDENT_CHARS = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_'")
_BLOCKER_DISALLOW_PREV = _IDENT_CHARS | frozenset(".)]")
BLOCKER_ARG = r"(?:\(\s*)?([A-Za-z0-9_.']+)(?:\s*\))?"
BLOCKER_1_RES = (
    ("outOfScope", re.compile(rf"\.outOfScope\s+{BLOCKER_ARG}")),
    ("disputed", re.compile(rf"\.disputed\s+{BLOCKER_ARG}")),
    ("unresolvedRef", re.compile(rf"\.unresolvedRef\s+{BLOCKER_ARG}")),
)
BLOCKER_2_RE = re.compile(rf"\.conflict\s+{BLOCKER_ARG}\s+{BLOCKER_ARG}")
BLOCKER_M_RE = re.compile(r"\.missing\s*\[([^\]]+)\]")
FACTKEY_0_RE = re.compile(r"\.(bnrFixingCloseFiscalYear|dividendPaidStatus|dividendWithholdingEvidence)\b")
FACTKEY_1_RE = re.compile(rf"\.transitionalAct\s+{BLOCKER_ARG}")
FACTKEY_2_RE = re.compile(rf"\.historicalText\s+{BLOCKER_ARG}\s+{BLOCKER_ARG}")
FACTKEY_INPUT_RE = re.compile(r'(?:\.inputFact|requireInputFact)\s*(?:\(\s*)?"([^"]*)"')
SNAKE_CASE_PATH_RE = re.compile(r"^[a-z][a-z0-9]*(?:_[a-z0-9]+)*$")


def strip_lean(text: str) -> str:
    """Strip Lean line/nested-block comments and string literals, preserving newlines."""
    out: list[str] = []
    pos, n = 0, len(text)
    while pos < n:
        m = OUTER_TOK_RE.search(text, pos)
        if not m:
            out.append(text[pos:])
            break
        out.append(text[pos : m.start()])
        tok = m.group(0)
        if tok == "/-":
            depth, pos = 1, m.end()
            out.append("  ")
            while depth > 0 and pos < n:
                bm = BLOCK_TOK_RE.search(text, pos)
                if not bm:
                    out.append("\n" * text[pos:].count("\n"))
                    return "".join(out)
                out.append("\n" * text[pos : bm.start()].count("\n") + "  ")
                depth += 1 if bm.group(0) == "/-" else -1
                pos = bm.end()
        else:
            out.append("\n" * tok.count("\n") + " ")
            pos = m.end()
    return "".join(out)


def _strip_lean_comments_keep_strings(text: str) -> str:
    """Strip Lean line/nested-block comments while preserving string literals and newlines."""
    out: list[str] = []
    pos, n = 0, len(text)
    while pos < n:
        m = OUTER_TOK_RE.search(text, pos)
        if not m:
            out.append(text[pos:])
            break
        out.append(text[pos : m.start()])
        tok = m.group(0)
        if tok == "/-":
            depth, pos = 1, m.end()
            out.append("  ")
            while depth > 0 and pos < n:
                bm = BLOCK_TOK_RE.search(text, pos)
                if not bm:
                    out.append("\n" * text[pos:].count("\n"))
                    return "".join(out)
                out.append("\n" * text[pos : bm.start()].count("\n") + "  ")
                depth += 1 if bm.group(0) == "/-" else -1
                pos = bm.end()
        elif tok.startswith('"'):
            out.append(tok)
            pos = m.end()
        else:
            out.append("\n" * tok.count("\n") + " ")
            pos = m.end()
    return "".join(out)


def _is_ctor_dot(body: str, pos: int, qualifier: str) -> bool:
    qlen = len(qualifier)
    return (
        pos == 0
        or body[pos - 1] not in _BLOCKER_DISALLOW_PREV
        or (
            pos >= qlen
            and body[pos - qlen : pos] == qualifier
            and (pos == qlen or body[pos - qlen - 1] not in _IDENT_CHARS)
        )
    )


def _model_leaf_keys(model: type) -> set[str]:
    from pydantic import BaseModel

    keys: set[str] = set()
    for field_name, field_info in model.model_fields.items():
        if field_name == "rule":
            continue
        keys.add(field_name)
        stack = [field_info.annotation]
        while stack:
            ann = stack.pop()
            if isinstance(ann, type) and issubclass(ann, BaseModel):
                keys.update(_model_leaf_keys(ann))
            else:
                stack.extend(typing.get_args(ann))
    return keys


def _scan_module_decls(
    files: list[tuple[str, list[str], list[str]]]
) -> tuple[
    dict[str, tuple[str, str]],
    dict[str, dict[str, set[str]]],
    list[tuple[str, str, str | None, list[tuple[int, str]]]],
]:
    """Parse runtime Lean files into declaration bodies, intra-module name maps, and per-decl code lines."""
    decl_clean_bodies: dict[str, tuple[str, str]] = {}
    short_to_full: dict[str, dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
    per_decl_code: list[tuple[str, str, str | None, list[tuple[int, str]]]] = []

    for rel, raw_lines, clean_lines in files:
        if rel.split("/", 1)[0] in NON_RUNTIME_AREAS:
            continue
        module_name = "RoFiscal." + rel.removesuffix(".lean").replace("/", ".")
        code_lines = _strip_lean_comments_keep_strings("\n".join(raw_lines)).splitlines()
        ns_stack: list[tuple[str, str]] = []
        cur_decl: str | None = None
        in_proof = False
        file_bodies: dict[str, list[str]] = defaultdict(list)
        file_code: dict[str | None, list[tuple[int, str]]] = defaultdict(list)

        for idx, clean in enumerate(clean_lines, 1):
            stripped = clean.lstrip(" \t")
            if m := NAMESPACE_RE.match(stripped):
                ns_stack.append(("ns", m.group(1)))
                cur_decl = None
                in_proof = False
            elif m := SECTION_RE.match(stripped):
                ns_stack.append(("sec", m.group(1) or ""))
            elif END_SCOPE_RE.match(stripped):
                if ns_stack:
                    ns_stack.pop()
                cur_decl = None
                in_proof = False
            elif stripped and (m := TOP_DECL_RE.match(stripped)):
                kind = m.group(1)
                in_proof = kind in ("theorem", "lemma", "example")
                if not in_proof and (dm := _DECL_NAME_RE.match(stripped)):
                    name = dm.group(1)
                    prefix = ".".join(v for k, v in ns_stack if k == "ns")
                    cur_decl = f"{prefix}.{name}" if prefix else f"{module_name}.{name}"
                    short_to_full[module_name][name].add(cur_decl)
                    if "." in name:
                        short_to_full[module_name][name.rsplit(".", 1)[-1]].add(cur_decl)
                    file_bodies[cur_decl].append(stripped[dm.end() :])
                else:
                    cur_decl = None
            elif not in_proof and cur_decl is not None:
                file_bodies[cur_decl].append(clean)

            if not in_proof and idx - 1 < len(code_lines):
                line = code_lines[idx - 1]
                if "=>" in line and line.lstrip().startswith("|"):
                    line = line.split("=>", 1)[1]
                file_code[cur_decl].append((idx, line))

        for decl, parts in file_bodies.items():
            decl_clean_bodies[decl] = (module_name, "\n".join(parts))
        for decl, lines in file_code.items():
            per_decl_code.append((rel, module_name, decl, lines))

    return decl_clean_bodies, short_to_full, per_decl_code


def _load_decl_input_keys(
    root: Path,
    files: list[tuple[str, list[str], list[str]]],
    decl_clean_bodies: dict[str, tuple[str, str]],
    short_to_full: dict[str, dict[str, set[str]]],
) -> Callable[[str, str | None], set[str]] | None:
    """Return a lazy `(module_name, enclosing_decl) -> public_input_leaf_keys` lookup."""
    rules_dir = root / "app" / "backend" / "rules"
    types_path = rules_dir / "types.json"
    if not types_path.is_file():
        return None
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    from app.backend.rules import contract

    types_data = json.loads(types_path.read_text(encoding="utf-8"))
    rules: dict[str, dict[str, Any]] = types_data.get("rules", {})
    ctors: dict[str, dict[str, list[list[str]]]] = types_data.get("constructors", {})
    raw_modules: dict[str, str] = types_data.get("modules", {})
    terms_path = rules_dir / "terms.json"
    terms_data: dict[str, Any] = json.loads(terms_path.read_text(encoding="utf-8")) if terms_path.is_file() else {}
    lean_mods = {"RoFiscal." + rel.removesuffix(".lean").replace("/", ".") for rel, _, _ in files}

    def decl_to_module(decl: str) -> str:
        if decl in raw_modules:
            return raw_modules[decl]
        parts = decl.split(".")
        for end in range(len(parts) - 1, 0, -1):
            cand = ".".join(parts[:end])
            if cand in lean_mods:
                return cand
        return ".".join(parts[:3])

    mod_calcs: dict[str, set[str]] = defaultdict(set)
    for decl in rules:
        mod_calcs[decl_to_module(decl)].add(decl)

    dep_to_calcs: dict[str, set[str]] = defaultdict(set)
    reverse_edges: dict[str, set[str]] = defaultdict(set)
    dep_path = rules_dir / "dependencies.tsv"
    if dep_path.is_file():
        with dep_path.open(encoding="utf-8", newline="") as f:
            for row in csv.DictReader(f, delimiter="\t"):
                calc = row.get("calculation", "")
                caller = row.get("caller", "")
                decl = row.get("declaration", "")
                if calc in rules and decl:
                    dep_to_calcs[decl].add(calc)
                    reverse_edges[decl].add(calc)
                    if caller:
                        reverse_edges[decl].add(caller)

    for caller_decl, (mod_name, body) in decl_clean_bodies.items():
        mod_shorts = short_to_full.get(mod_name)
        if not mod_shorts:
            continue
        for tok in set(_IDENT_TOK_RE.findall(body)):
            if tok in mod_shorts:
                for target in mod_shorts[tok]:
                    if target != caller_decl:
                        reverse_edges[target].add(caller_decl)
            elif "." in tok:
                tail = tok.rsplit(".", 1)[-1]
                if tail in mod_shorts:
                    for target in mod_shorts[tail]:
                        if target != caller_decl and target.endswith("." + tok):
                            reverse_edges[target].add(caller_decl)

    use_live_models = root.resolve() == ROOT.resolve()
    decl_to_rule_id = {decl: rule_id for rule_id, decl in contract.NAMES.items()} if use_live_models else {}
    arguments_mod = None
    if use_live_models:
        from app.backend.rules import arguments as arguments_mod

    scalar_types = frozenset(
        {"Bool", "Char", "String", "Nat", "Int", "Rat", contract.DAY, contract.ENTITY, contract.MEMBER, contract.BANI, contract.BNR, contract.RATIO}
    )

    def is_scalar_ty(ty: str) -> bool:
        return ty in scalar_types or ty.rsplit(".", 1)[-1] in contract.DATES or ty.endswith(".CivilMonth")

    def choices_for(ty: str) -> dict[str, list[list[str]]]:
        head, *args = contract.parts(ty)
        if head == "Prod":
            return {"Prod.mk": [["first", args[0]], ["second", args[1]]]}
        if head == "Sum":
            return {"Sum.inl": [["left", args[0]]], "Sum.inr": [["right", args[1]]]}
        return ctors.get(ty, {})

    def field_key(ref: str, ty: str, public_path: str) -> str:
        inner = contract._unwrapped_type(ty)
        head = contract.parts(inner)[0]
        if head == contract.DAY or head.rsplit(".", 1)[-1] in contract.DATES:
            suffix: str | None = "date"
        elif inner == contract.BANI:
            suffix = "lei"
        elif inner == contract.RATIO:
            suffix = "pct"
        else:
            if ty == contract.BANI:
                unit = "bani"
            elif ty == contract.BNR:
                unit = "ron4"
            elif ty == contract.RATIO:
                unit = "rate"
            else:
                entry = terms_data.get(ref)
                unit = entry[2].removeprefix("signed_") if isinstance(entry, list) and len(entry) >= 3 and isinstance(entry[2], str) else "plain"
            suffix = contract.UNITS.get(unit)
        return contract.normalize_field_key(public_path, suffix)

    rule_keys_cache: dict[str, set[str]] = {}

    def input_keys_for_rule(rule_decl: str) -> set[str]:
        if rule_decl in rule_keys_cache:
            return rule_keys_cache[rule_decl]
        if use_live_models and arguments_mod is not None and rule_decl in decl_to_rule_id:
            keys = _model_leaf_keys(arguments_mod.model_for(decl_to_rule_id[rule_decl]))
            rule_keys_cache[rule_decl] = keys
            return keys
        keys: set[str] = set()

        def walk(ref: str, ty: str, public_path: str) -> None:
            head = contract.parts(ty)[0]
            if head in ("Proof", "Function", contract.WORK_CALENDAR):
                return
            if head in ("Option", contract.VERDICT):
                walk(ref, contract.parts(ty)[1], public_path)
                return
            if head == "List":
                keys.add(field_key(ref, ty, public_path))
                item_ty = contract.parts(ty)[1]
                if not is_scalar_ty(item_ty):
                    item_variants = {
                        c: flds for c, flds in choices_for(item_ty).items() if all(fty != item_ty for _, fty in flds)
                    }
                    if not (item_variants and not any(item_variants.values())):
                        walk(ref, item_ty, public_path)
                return
            if is_scalar_ty(ty):
                keys.add(field_key(ref, ty, public_path))
                return
            variants = {
                c: flds for c, flds in choices_for(ty).items() if all(fty != ty for _, fty in flds)
            }
            if len(variants) > 1:
                keys.add(field_key(ref, ty, public_path))
            for ctor, fields in variants.items():
                parent, tag = ctor.rsplit(".", 1)
                owner = parent if tag == "mk" else ctor
                pub_prefix = public_path if tag == "mk" else public_path + "_" + contract.to_snake_case(tag)
                for fname, fty in fields:
                    cref = ref if parent == "Sum" else (ref if parent == "Prod" else owner) + "." + fname
                    walk(cref, fty, pub_prefix + "_" + contract.to_snake_case(fname))

        for arg_name, arg_ty in rules[rule_decl].get("args", ()):
            walk(rule_decl + "." + arg_name, arg_ty, contract.to_snake_case(arg_name))
        rule_keys_cache[rule_decl] = keys
        return keys

    owner_rules_cache: dict[str, set[str]] = {}

    def owner_rules_for_decl(decl: str) -> set[str]:
        if decl in owner_rules_cache:
            return owner_rules_cache[decl]
        if decl in rules:
            owner_rules_cache[decl] = {decl}
            return owner_rules_cache[decl]
        visited: set[str] = set()
        stack = [decl]
        owners: set[str] = set()
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            if cur in rules:
                owners.add(cur)
                continue
            if cur in dep_to_calcs:
                owners.update(dep_to_calcs[cur])
            for parent in reverse_edges.get(cur, ()):
                if parent not in visited:
                    stack.append(parent)
        owner_rules_cache[decl] = owners
        return owners

    decl_keys_cache: dict[tuple[str, str | None], set[str]] = {}

    def keys_for_decl(module_name: str, decl: str | None) -> set[str]:
        cache_key = (module_name, decl)
        if cache_key in decl_keys_cache:
            return decl_keys_cache[cache_key]
        owners = owner_rules_for_decl(decl) if decl is not None else set()
        if not owners:
            single = mod_calcs.get(module_name, set())
            if len(single) == 1:
                owners = set(single)
        allowed: set[str] = set()
        if owners:
            it = iter(owners)
            allowed = set(input_keys_for_rule(next(it)))
            for calc in it:
                allowed.intersection_update(input_keys_for_rule(calc))
        decl_keys_cache[cache_key] = allowed
        return allowed

    return keys_for_decl


def _check_input_fact_paths(root: Path, files: list[tuple[str, list[str], list[str]]]) -> list[str]:
    findings: list[str] = []
    lookup_loaded = False
    keys_for_decl: Callable[[str, str | None], set[str]] | None = None
    decl_clean_bodies, short_to_full, per_decl_code = _scan_module_decls(files)

    for rel, module_name, enclosing_decl, line_items in per_decl_code:
        # Reconstruct contiguous non-proof blocks within the same declaration so multiline `.inputFact\n  "path"` calls are scanned.
        blocks: list[tuple[list[int], str]] = []
        cur_lns: list[int] = []
        cur_parts: list[str] = []
        for ln, text in line_items:
            if cur_lns and ln != cur_lns[-1] + 1:
                blocks.append((cur_lns, "\n".join(cur_parts)))
                cur_lns, cur_parts = [], []
            cur_lns.append(ln)
            cur_parts.append(text)
        if cur_lns:
            blocks.append((cur_lns, "\n".join(cur_parts)))
        for block_lns, block_text in blocks:
            for m in FACTKEY_INPUT_RE.finditer(block_text):
                if block_text[m.start()] == "." and not _is_ctor_dot(block_text, m.start(), "FactKey"):
                    continue
                if block_text[m.start()] != "." and m.start() > 0 and block_text[m.start() - 1] in _IDENT_CHARS:
                    continue
                lineno = block_lns[block_text.count("\n", 0, m.start())]
                path_lit = m.group(1)
                if not SNAKE_CASE_PATH_RE.fullmatch(path_lit):
                    findings.append(
                        f"{rel}:{lineno}: invalid FactKey.inputFact path {path_lit!r} (expected non-empty snake_case)"
                    )
                    continue
                if not lookup_loaded:
                    keys_for_decl = _load_decl_input_keys(root, files, decl_clean_bodies, short_to_full)
                    lookup_loaded = True
                if keys_for_decl is not None and path_lit not in keys_for_decl(module_name, enclosing_decl):
                    target_label = enclosing_decl or module_name
                    findings.append(
                        f"{rel}:{lineno}: unknown FactKey.inputFact path {path_lit!r} for {target_label} "
                        f"(not a public input key of the owning catalog calculation)"
                    )
    return findings


def _load_lean_files(root: Path) -> list[tuple[str, list[str], list[str]]]:
    lean_pkg = root / "lean" / "RoFiscal"
    if not lean_pkg.is_dir():
        return []
    return [
        (p.relative_to(lean_pkg).as_posix(), raw.splitlines(), strip_lean(raw).splitlines())
        for p in sorted(lean_pkg.rglob("*.lean"))
        for raw in (p.read_text(encoding="utf-8"),)
    ]


def non_proof_lines(raw_lines: list[str], clean_lines: list[str]) -> list[tuple[int, str, str]]:
    out, in_proof = [], False
    for idx, clean in enumerate(clean_lines, 1):
        stripped = clean.lstrip(" \t")
        if stripped and (m := TOP_DECL_RE.match(stripped)):
            in_proof = m.group(1) in ("theorem", "lemma", "example")
        if not in_proof:
            out.append((idx, clean, raw_lines[idx - 1]))
    return out


def load_json_checked(path: Path) -> tuple[Any, list[str]]:
    dups: list[str] = []

    def hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                dups.append(k)
            obj[k] = v
        return obj

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=hook), dups


def public_rule_id(decl: str) -> str:
    short = decl.rsplit(".", 1)[-1]
    if short.startswith("eval") and len(short) > 4 and short[4].isupper():
        short = short[4:]
    step = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1_\2", re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", short))
    return re.sub(r"__+", "_", step).lower()


def _iter_param_steps(root: Path):
    param_dir = root / "data" / "parameters"
    if not param_dir.is_dir():
        return
    for path in sorted(param_dir.glob("*.json")):
        fam, dups = load_json_checked(path)
        yield path.name, dups, [
            (p.get("name", "?"), s.get("from", "?"), s)
            for p in fam.get("parameters", ())
            for s in p.get("steps", ())
        ]


def _trailing_line_comments(raw_lines: list[str]) -> list[str]:
    """Return each line's trailing Lean `-- ...` comment outside strings and nested `/- ... -/` block comments."""
    out: list[str] = []
    block_depth = 0
    for line in raw_lines:
        in_str, esc, i, n = False, False, 0, len(line)
        comment = ""
        while i < n:
            ch = line[i]
            nxt = line[i + 1] if i + 1 < n else ""
            if block_depth > 0:
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    i += 2
                    continue
                if ch == "-" and nxt == "/":
                    block_depth -= 1
                    i += 2
                    continue
                i += 1
                continue
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            elif ch == '"':
                in_str = True
            elif ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            elif ch == "-" and nxt == "-":
                comment = line[i:]
                break
            i += 1
        out.append(comment)
    return out


def _trailing_line_comment(line: str) -> str:
    """Return the trailing Lean `-- ...` comment outside string literals and block comments, or ''."""
    return _trailing_line_comments([line])[0]


def _norm_act_kind(raw: str) -> str:
    u = raw.upper().replace(".", "")
    if "LEGE" in u or "LEGII" in u:
        return "LEGEA"
    if "URGEN" in u or u == "OUG":
        return "OUG"
    if "ORDONAN" in u or u == "OG":
        return "OG"
    if "OPANAF" in u:
        return "OPANAF"
    if "OMFP" in u or "PUBLICE" in u:
        return "OMFP"
    if "OMF" in u or "FINAN" in u:
        return "OMF"
    if "HG" in u or "HOT" in u:
        return "HG"
    if "DIRECTIVA" in u:
        return "DIRECTIVA"
    return u


def _load_known_corpus_acts(root: Path) -> frozenset[tuple[str, str]]:
    """Return normalized (ACT_KIND, num/year) pairs present in data/processed/ plus standard base codes."""
    known: set[tuple[str, str]] = set(_BASE_KNOWN_ACTS)
    proc = root / "data" / "processed"
    if not proc.is_dir():
        return frozenset(known)
    scan_paths: list[Path] = [
        proc / "amendment_events.jsonl",
        proc / "fiscal_code_official.json",
        proc / "historical_2025_regimes.json",
        *sorted(proc.glob("batch_*_acts.json")),
    ]
    lt_dir = proc / "law_texts"
    if lt_dir.is_dir():
        scan_paths.extend(sorted(lt_dir.glob("*.json")))
    for path in scan_paths:
        if not path.is_file():
            continue
        if fm := _CORPUS_FNAME_RE.search(path.stem):
            known.add((_norm_act_kind(fm.group(1)), f"{fm.group(2)}/{fm.group(3)}"))
        txt = path.read_text(encoding="utf-8", errors="ignore")
        for m in _CORPUS_ACT_RE.finditer(txt):
            known.add((_norm_act_kind(m.group(1)), f"{m.group(2)}/{m.group(3)}"))
    return frozenset(known)


def has_valid_statutory_date_citation(
    raw_line: str,
    trailing_comment: str | None = None,
    known_acts: AbstractSet[tuple[str, str]] | None = None,
) -> bool:
    """Return True iff the line ends with `-- statutory-date: <Act citation>` naming a real corpus act and provision."""
    comment = (_trailing_line_comment(raw_line) if trailing_comment is None else trailing_comment).strip()
    if not (comment and STATUTORY_DATE_RE.match(comment)):
        return False
    if known_acts is not None:
        cited = _CITED_ACT_RE.findall(comment)
        for kind, num, yr in cited:
            if (_norm_act_kind(kind), f"{num}/{yr}") not in known_acts:
                return False
    return True


def check_time_discipline(root: Path, lean_files: list[tuple[str, list[str], list[str]]] | None = None) -> dict[str, Any]:
    files = _load_lean_files(root) if lean_files is None else lean_files
    findings: list[str] = []
    by_rel = {rel: clean for rel, _, clean in files}
    known_acts = _load_known_corpus_acts(root)

    cmp_end_chars = frozenset("=<>≤≥≠")
    cmp_start_chars = frozenset("=!<>≤≥≠")

    for rel, raw_lines, clean_lines in files:
        if rel.split("/", 1)[0] in RULE_AREAS:
            comments: list[str] | None = None
            np_lines = [(ln, cl, raw) for ln, cl, raw in non_proof_lines(raw_lines, clean_lines) if cl.strip()]
            n_np = len(np_lines)
            for idx, (lineno, clean, raw) in enumerate(np_lines):
                if TIME_SMELL_RE.search(clean):
                    if comments is None:
                        comments = _trailing_line_comments(raw_lines)
                    if not has_valid_statutory_date_citation(raw, comments[lineno - 1], known_acts):
                        findings.append(f"{rel}:{lineno}: {raw.strip()}")
                    continue
                if idx + 1 >= n_np:
                    continue
                n_ln, n_cl, n_raw = np_lines[idx + 1]
                c_r = clean.rstrip()
                n_l = n_cl.lstrip()
                ends_cmp = c_r[-1] in cmp_end_chars and bool(_ENDS_CMP_RE.search(c_r))
                starts_cmp = n_l[0] in cmp_start_chars and bool(_STARTS_CMP_RE.match(n_l))
                if not (ends_cmp or starts_cmp):
                    continue
                if TIME_SMELL_RE.search(n_cl):
                    continue
                if TIME_SMELL_RE.search(f"{c_r} {n_l}"):
                    if comments is None:
                        comments = _trailing_line_comments(raw_lines)
                    if not has_valid_statutory_date_citation(
                        raw, comments[lineno - 1], known_acts
                    ) and not has_valid_statutory_date_citation(n_raw, comments[n_ln - 1], known_acts):
                        findings.append(f"{rel}:{lineno}: {raw.strip()} {n_raw.strip()}")

    for fname, dups, steps in _iter_param_steps(root):
        findings += [f"data/parameters/{fname}: duplicate key {k!r}" for k in dups]
        for pname, sfrom, step in steps:
            if not str(step.get("act", "")).strip() or not str(step.get("provision", "")).strip():
                findings.append(f"data/parameters/{fname}:{pname}@{sfrom}: missing act/provision source")
            ev = step.get("evidence")
            if not isinstance(ev, list) or not ev:
                findings.append(f"data/parameters/{fname}:{pname}@{sfrom}: missing evidence list")
            elif any(not str(i.get("file", "")).strip() or not str(i.get("quote", "")).strip() for i in ev):
                findings.append(f"data/parameters/{fname}:{pname}@{sfrom}: empty evidence file/quote")

    fc_path = root / "data" / "processed" / "fiscal_code_official.json"
    if fc_path.is_file():
        sm = re.search(r'"snapshot_date"\s*:\s*"(\d{4}-\d{2}-\d{2})"', fc_path.read_text(encoding="utf-8")[:2048])
        if not sm:
            findings.append("data/processed/fiscal_code_official.json: missing snapshot_date")
        else:
            snap, checked_any = sm.group(1), False
            for rel_lean in ("Core/Dated.lean", "Corpus/CF.lean"):
                for m in YMD_DEF_RE.finditer("\n".join(by_rel.get(rel_lean, ()))):
                    checked_any = True
                    lean_date = f"{int(m.group(2)):04d}-{int(m.group(3)):02d}-{int(m.group(4)):02d}"
                    if lean_date != snap:
                        findings.append(f"{rel_lean}: {m.group(1)} ({lean_date}) != fiscal_code_official.json snapshot_date ({snap})")
            if not checked_any:
                findings.append("Core/Dated.lean & Corpus/CF.lean: neither lawKnownThrough nor snapshotDay found")

    return {"status": "findings" if findings else "ok", "count": len(findings), "findings": findings}


def _collect_static_blockers(files: list[tuple[str, list[str], list[str]]]) -> set[str]:
    nat_c, fk_c, raw_fks, bodies = {}, {}, [], []

    def rnat(tok: str) -> int | None:
        t = tok.strip("() ")
        return int(t) if t.isdigit() else nat_c.get(t, nat_c.get(t.rsplit(".", 1)[-1]))

    def parse_fk(expr: str) -> str | None:
        e = expr.strip("() ")
        if m := re.match(r"^(?:FactKey\.|\.)?(bnrFixingCloseFiscalYear|dividendPaidStatus|dividendWithholdingEvidence)\b", e):
            return m.group(1)
        if m := re.match(r"^(?:FactKey\.|\.)?transitionalAct\s+([A-Za-z0-9_.']+)", e):
            return f"transitionalAct:{v}" if (v := rnat(m.group(1))) is not None else None
        if m := re.match(r"^(?:FactKey\.|\.)?historicalText\s+([A-Za-z0-9_.']+)\s+([A-Za-z0-9_.']+)", e):
            a, b = rnat(m.group(1)), rnat(m.group(2))
            return f"historicalText:{a}:{b}" if a is not None and b is not None else None
        return fk_c.get(e, fk_c.get(e.rsplit(".", 1)[-1]))

    for rel, raw_lines, clean_lines in files:
        if rel.split("/", 1)[0] in NON_RUNTIME_AREAS:
            continue
        lines = [
            c.split("=>", 1)[1] if ("=>" in c and c.lstrip().startswith("|")) else c
            for _, c, _ in non_proof_lines(raw_lines, clean_lines)
        ]
        body = "\n".join(lines)
        bodies.append(body)
        for m in NAT_DEF_RE.finditer(body):
            nat_c[m.group(1)] = nat_c[m.group(1).rsplit(".", 1)[-1]] = int(m.group(2))
        raw_fks.extend((m.group(1), m.group(2).strip()) for m in FK_DEF_RE.finditer(body))
    for name, expr in raw_fks:
        if val := parse_fk(expr):
            fk_c[name] = fk_c[name.rsplit(".", 1)[-1]] = val

    ids: set[str] = set()
    for body in bodies:
        for kind, pat in BLOCKER_1_RES:
            ids.update(f"{kind}:{v}" for m in pat.finditer(body) if _is_ctor_dot(body, m.start(), "Blocker") and (v := rnat(m.group(1))) is not None)
        ids.update(f"conflict:{a}:{b}" for m in BLOCKER_2_RE.finditer(body) if _is_ctor_dot(body, m.start(), "Blocker") and (a := rnat(m.group(1))) is not None and (b := rnat(m.group(2))) is not None)
        ids.update(fk for m in BLOCKER_M_RE.finditer(body) if _is_ctor_dot(body, m.start(), "Blocker") for item in m.group(1).split(",") if (fk := parse_fk(item)))
        ids.update(m.group(1) for m in FACTKEY_0_RE.finditer(body) if _is_ctor_dot(body, m.start(), "FactKey"))
        ids.update(f"transitionalAct:{v}" for m in FACTKEY_1_RE.finditer(body) if _is_ctor_dot(body, m.start(), "FactKey") and (v := rnat(m.group(1))) is not None)
        ids.update(f"historicalText:{a}:{b}" for m in FACTKEY_2_RE.finditer(body) if _is_ctor_dot(body, m.start(), "FactKey") and (a := rnat(m.group(1))) is not None and (b := rnat(m.group(2))) is not None)
    return ids


def check_blocker_coverage(root: Path, lean_files: list[tuple[str, list[str], list[str]]] | None = None) -> dict[str, Any]:
    files = _load_lean_files(root) if lean_files is None else lean_files
    ids = _collect_static_blockers(files)
    input_fact_findings = _check_input_fact_paths(root, files)
    bpath = root / "app" / "backend" / "rules" / "blockers.json"
    if not bpath.is_file():
        return {
            "status": "findings" if input_fact_findings else "pending blockers.json",
            "count": len(input_fact_findings),
            "static_blocker_count": len(ids),
            "findings": input_fact_findings,
        }

    data, dups = load_json_checked(bpath)
    findings = input_fact_findings + [f"blockers.json: duplicate key {k!r}" for k in dups]
    covered: set[str] = set()

    def check_entry(key: str, val: Any) -> None:
        if not isinstance(val, dict):
            findings.append(f"blockers.json:{key}: expected {{en, ro}} object")
            return
        covered.add(key)
        for lang in ("en", "ro"):
            txt = val.get(lang)
            if not isinstance(txt, str) or not txt.strip():
                findings.append(f"blockers.json:{key}: missing non-empty {lang!r} text")
            elif EM_DASH in txt:
                findings.append(f"blockers.json:{key}.{lang}: contains em dash")

    if isinstance(data, dict):
        for k, v in data.items():
            if isinstance(v, dict) and ("en" in v or "ro" in v):
                check_entry(k, v)
            elif isinstance(v, dict):
                for sk, sv in v.items():
                    check_entry(f"{k}:{sk}", sv)
                    covered.add(sk)
            else:
                findings.append(f"blockers.json:{k}: unexpected entry shape")

    findings += [f"blockers.json: missing static Lean blocker {b}" for b in sorted(ids) if b not in covered and f"missing:{b}" not in covered]
    return {"status": "findings" if findings else "ok", "count": len(findings), "static_blocker_count": len(ids), "findings": findings}


def _find_json_em_dashes(node: Any, prefix: str) -> list[str]:
    """Recursively check all parsed JSON string values and dict keys for em dashes (catches escaped \\u2014)."""
    hits: list[str] = []
    if isinstance(node, str):
        if EM_DASH in node:
            hits.append(f"{prefix}: contains em dash")
    elif isinstance(node, dict):
        for k, v in sorted(node.items()):
            child = f"{prefix}:{k}" if ":" not in prefix else f"{prefix}.{k}"
            if EM_DASH in k:
                hits.append(f"{child}: key contains em dash")
            hits.extend(_find_json_em_dashes(v, child))
    elif isinstance(node, list):
        for idx, v in enumerate(node):
            hits.extend(_find_json_em_dashes(v, f"{prefix}[{idx}]"))
    return hits


def _is_valid_rule_scoped_default(
    key: str,
    rules: dict[str, dict[str, Any]],
    ctors: dict[str, dict[str, list[list[str]]]],
) -> bool:
    for r, sig in rules.items():
        prefix = r + "."
        if not key.startswith(prefix):
            continue
        rest = key[len(prefix) :].split(".")
        if len(rest) < 2:
            continue
        arg_name, *tail = rest
        arg_ty = next((ty for a, ty in sig.get("args", ()) if a == arg_name), None)
        if arg_ty is None:
            continue
        ty, idx = arg_ty, 0
        while idx < len(tail):
            while ty.startswith(("Option[", "List[", "RoFiscal.Core.Verdict[")) and ty.endswith("]"):
                ty = ty[ty.index("[") + 1 : -1]
            c_map = ctors.get(ty, {})
            seg = tail[idx]
            mk = c_map.get(f"{ty}.mk")
            if mk is not None and any(fn == seg for fn, _ in mk):
                ty = next(fty for fn, fty in mk if fn == seg)
                idx += 1
                continue
            ctor_fields = c_map.get(f"{ty}.{seg}")
            if ctor_fields is not None and idx + 1 < len(tail) and any(fn == tail[idx + 1] for fn, _ in ctor_fields):
                ty = next(fty for fn, fty in ctor_fields if fn == tail[idx + 1])
                idx += 2
                continue
            return False
        return True
    return False


def check_catalog_metadata(root: Path) -> dict[str, Any]:
    rules_dir = root / "app" / "backend" / "rules"
    if not rules_dir.is_dir():
        return {"status": "skipped", "count": 0, "findings": []}
    findings: list[str] = []
    parsed_json: dict[str, Any] = {}
    catalog_decls: set[str] = set()
    for fn in ("entries.tsv", "exports.tsv"):
        if (p := rules_dir / fn).is_file():
            with p.open(encoding="utf-8", newline="") as f:
                catalog_decls.update(r["declaration"] for r in csv.DictReader(f, delimiter="\t") if r.get("coverage") == "catalog")
    catalog_ids = {public_rule_id(d) for d in catalog_decls}

    def check_text(where: str, text: Any) -> None:
        if not isinstance(text, str) or not text.strip():
            findings.append(f"{where}: missing or empty text")
        elif EM_DASH in text:
            findings.append(f"{where}: contains em dash")

    if (p := rules_dir / "cards.json").is_file():
        cards, dups = load_json_checked(p)
        parsed_json["cards.json"] = cards
        findings += [f"cards.json: duplicate key {k!r}" for k in dups]
        findings += [f"cards.json: orphan key {k}" for k in sorted(set(cards) - catalog_ids)]
        findings += [f"cards.json: missing catalog rule {k}" for k in sorted(catalog_ids - set(cards))]
        cov_areas: set[str] | None = None
        if (cp := root / "app" / "data" / "coverage.json").is_file():
            cov_data, _ = load_json_checked(cp)
            cov_areas = {a["id"] for a in cov_data.get("areas", ()) if isinstance(a, dict) and "id" in a}
        for k, entry in sorted(cards.items()):
            for lang in ("en", "ro"):
                sub = entry.get(lang) if isinstance(entry, dict) else None
                if not isinstance(sub, dict) or not sub:
                    findings.append(f"cards.json:{k}: missing {lang!r} section")
                else:
                    for fk, fv in sub.items():
                        check_text(f"cards.json:{k}.{lang}.{fk}", fv)
            if isinstance(entry, dict):
                if "tier" in entry and entry["tier"] not in {"primary"}:
                    findings.append(f"cards.json:{k}.tier: invalid value {entry['tier']!r}")
                if "area" in entry:
                    av = entry["area"]
                    if not isinstance(av, str) or not av.strip():
                        findings.append(f"cards.json:{k}.area: missing or empty area")
                    elif cov_areas is not None and av not in cov_areas:
                        findings.append(f"cards.json:{k}.area: unknown coverage area {av!r}")
                if "route_article" in entry:
                    rv = entry["route_article"]
                    if not isinstance(rv, str) or not re.fullmatch(r"\d+(?:\^\d+)?", rv):
                        findings.append(f"cards.json:{k}.route_article: invalid article {rv!r}")

    seen_em_dash: set[str] = set()
    if (p := rules_dir / "terms.json").is_file():
        terms, dups = load_json_checked(p)
        parsed_json["terms.json"] = terms
        findings += [f"terms.json: duplicate key {k!r}" for k in dups]
        for k, entry in sorted(terms.items()):
            if not isinstance(entry, list) or len(entry) < 2:
                findings.append(f"terms.json:{k}: expected [en, ro, ...] list")
            else:
                for idx, lang in ((0, "en"), (1, "ro")):
                    check_text(f"terms.json:{k}[{lang}]", entry[idx])
                    if isinstance(entry[idx], str) and EM_DASH in entry[idx]:
                        seen_em_dash.add(f"terms.json:{k}[{idx}]: contains em dash")

    if (p := rules_dir / "defaults.json").is_file():
        defaults, dups = load_json_checked(p)
        parsed_json["defaults.json"] = defaults
        findings += [f"defaults.json: duplicate key {k!r}" for k in dups]
        valid_keys: set[str] | None = None
        if (tp := rules_dir / "types.json").is_file():
            types, tdups = load_json_checked(tp)
            parsed_json["types.json"] = types
            findings += [f"types.json: duplicate key {k!r}" for k in tdups]
            valid_keys = {f"{r}.{a}" for r, s in types.get("rules", {}).items() for a, _ in s.get("args", ())}
            for tname, ctors in types.get("constructors", {}).items():
                for cname, fields in ctors.items():
                    valid_keys.update(k for fn, _ in fields for k in (f"{tname}.{fn}", f"{cname}.{fn}"))
        findings += [
            f"defaults.json: orphan key {k}"
            for k in sorted(defaults)
            if (
                valid_keys is not None
                and k not in valid_keys
                and not _is_valid_rule_scoped_default(k, types.get("rules", {}), types.get("constructors", {}))
            )
            or (valid_keys is None and k.rsplit(".", 1)[0] not in catalog_decls)
        ]

    for opt_name in ("sources.json", "summaries.json"):
        if (p := rules_dir / opt_name).is_file():
            data, dups = load_json_checked(p)
            parsed_json[opt_name] = data
            findings += [f"{opt_name}: duplicate key {k!r}" for k in dups]
            if isinstance(data, dict):
                findings += [f"{opt_name}: orphan key {k}" for k in sorted(set(data) - catalog_ids)]

    if (p := rules_dir / "chat_assumptions.json").is_file():
        assumptions, dups = load_json_checked(p)
        parsed_json["chat_assumptions.json"] = assumptions
        findings += [f"chat_assumptions.json: duplicate key {k!r}" for k in dups]
        allowed_rule_keys = {
            "values",
            "when",
            "when_present",
            "when_present_any",
            "unless_any",
            "unless_unknown",
            "requested_output",
            "copy_from",
            "year_bounds_from",
            "replace_null",
        }
        allowed_yb_keys = {"from_field", "first_day", "last_day", "next_year_first_day", "begin_year", "end_year"}
        if not isinstance(assumptions, dict):
            findings.append("chat_assumptions.json: expected top-level object")
        else:
            findings += [f"chat_assumptions.json: orphan key {k}" for k in sorted(set(assumptions) - catalog_ids)]
            for k, specs in sorted(assumptions.items()):
                if not isinstance(specs, list) or not specs:
                    findings.append(f"chat_assumptions.json:{k}: expected non-empty rule list")
                    continue
                for idx, spec in enumerate(specs):
                    if not isinstance(spec, dict):
                        findings.append(f"chat_assumptions.json:{k}[{idx}]: expected object")
                        continue
                    unknown_keys = sorted(set(spec) - allowed_rule_keys)
                    if unknown_keys:
                        findings.append(f"chat_assumptions.json:{k}[{idx}]: unknown keys {unknown_keys}")
                    if "replace_null" in spec and not isinstance(spec["replace_null"], bool):
                        findings.append(f"chat_assumptions.json:{k}[{idx}].replace_null: expected bool")
                    if not any(fk in spec for fk in ("values", "copy_from", "year_bounds_from")):
                        findings.append(f"chat_assumptions.json:{k}[{idx}]: missing effect (values/copy_from/year_bounds_from)")
                    if "year_bounds_from" in spec:
                        yb = spec["year_bounds_from"]
                        if not isinstance(yb, dict) or "from_field" not in yb or set(yb) - allowed_yb_keys:
                            findings.append(f"chat_assumptions.json:{k}[{idx}].year_bounds_from: invalid spec")

    existing = set(findings) | seen_em_dash
    for jp in sorted(rules_dir.glob("*.json")):
        if jp.name in parsed_json:
            obj = parsed_json[jp.name]
        else:
            obj, dups = load_json_checked(jp)
            if jp.name != "blockers.json":
                findings += [f"{jp.name}: duplicate key {k!r}" for k in dups]
        for hit in _find_json_em_dashes(obj, jp.name):
            if hit in existing:
                continue
            findings.append(hit)
            existing.add(hit)

    return {"status": "findings" if findings else "ok", "count": len(findings), "findings": findings}


def _is_prop_type(field_type: str) -> bool:
    """Return True when a struct field type is a pure Lean Prop invariant (not a Subtype or data container)."""
    if NON_PROP_TYPE_RE.search(field_type):
        return False
    return bool(PROP_TYPE_RE.search(field_type))


def _update_scope_stack(stack: list[tuple[str, str]], stripped: str) -> None:
    if m := NAMESPACE_RE.match(stripped):
        for part in m.group(1).split("."):
            stack.append(("ns", part))
    elif m := SECTION_RE.match(stripped):
        name = m.group(1) or ""
        if name:
            for part in name.split("."):
                stack.append(("sec", part))
        else:
            stack.append(("sec", ""))
    elif m := END_SCOPE_RE.match(stripped):
        name = m.group(1) or ""
        if name:
            for part in reversed(name.split(".")):
                if stack and stack[-1][1] == part:
                    stack.pop()
                else:
                    for k in range(len(stack) - 1, -1, -1):
                        if stack[k][1] == part:
                            stack.pop(k)
                            break
        elif stack:
            stack.pop()


def _fact_asserting_defaults(clean_lines: list[str], rel: str) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    scope_stack: list[tuple[str, str]] = []
    i, n = 0, len(clean_lines)
    while i < n:
        line = clean_lines[i]
        stripped_hdr = line.strip()
        if line[:1] not in (" ", "\t"):
            _update_scope_stack(scope_stack, stripped_hdr)
        m = STRUCT_HDR_RE.match(stripped_hdr)
        if not m or line[:1] in (" ", "\t"):
            i += 1
            continue
        vis, sname, body = m.group(1) or "public", m.group(2), []
        ns = ".".join(part for kind, part in scope_stack if kind == "ns" and part)
        qualified = f"{ns}.{sname}" if ns else sname
        i += 1
        while i < n:
            cur, stripped = clean_lines[i], clean_lines[i].strip()
            if not stripped:
                j = i + 1
                while j < n and not clean_lines[j].strip():
                    j += 1
                if j < n and clean_lines[j][:1] in (" ", "\t") and not STRUCT_STOP_RE.match(clean_lines[j].strip()):
                    i += 1
                    continue
                break
            if cur[:1] not in (" ", "\t") or STRUCT_STOP_RE.match(stripped):
                break
            body.append((i + 1, cur))
            i += 1
        if vis == "private" or any(sname.endswith(s) for s in OUTPUT_SUFFIXES) or not body:
            continue
        base = min(len(l) - len(l.lstrip(" \t")) for _, l in body)
        fields: list[tuple[int, list[str]]] = []
        for ln, raw_l in body:
            stripped = raw_l.strip()
            if len(raw_l) - len(raw_l.lstrip(" \t")) == base and re.match(r"^[A-Za-z0-9_']+\s*:", stripped):
                fields.append((ln, [stripped]))
            elif fields:
                fields[-1][1].append(stripped)
        for ln, parts in fields:
            if not (fm := re.match(r"^([A-Za-z0-9_']+)\s*:\s*(.+)$", " ".join(parts))):
                continue
            rest, depth, split_at = fm.group(2).strip(), 0, -1
            for idx, ch in enumerate(rest):
                if ch in "({[⟨":
                    depth += 1
                elif ch in ")}]⟩" and depth > 0:
                    depth -= 1
                elif depth == 0 and rest[idx : idx + 2] == ":=":
                    split_at = idx
                    break
            if split_at == -1:
                continue
            ft, ex = " ".join(rest[:split_at].split()), " ".join(rest[split_at + 2 :].split())
            safe = (
                (ex.startswith("by ") and _is_prop_type(ft))
                or ((ft.startswith("Option ") or ft.startswith("Option(")) and ex == "none")
                or ex in ("[]", "0", "(0 : Rat)", "(0 : Nat)", "(0 : Int)", "⟨0, 0⟩", "{}")
                or bool(ZERO_STRUCT_RE.fullmatch(ex))
            )
            if not safe:
                key = f"{rel}:{qualified}.{fm.group(1)}"
                out.append((key, f"{rel}:{ln}: {qualified}.{fm.group(1)} : {ft} := {ex}"))
    return out


def load_legacy_default_allowlist(root: Path) -> set[str]:
    """Load the ratchet-only allowlist of legacy `module:Namespace.Struct.field` defaults, if present."""
    path = root / ALLOWLIST_REL_PATH
    if not path.is_file():
        return set()
    return {
        ln.strip()
        for ln in path.read_text(encoding="utf-8").splitlines()
        if ln.strip() and not ln.lstrip().startswith("#")
    }


def check_lean_hygiene(root: Path, lean_files: list[tuple[str, list[str], list[str]]] | None = None) -> dict[str, Any]:
    files = _load_lean_files(root) if lean_files is None else lean_files
    if not files and not (root / "lean" / "RoFiscal").is_dir():
        return {
            "status": "skipped",
            "count": 0,
            "hygiene_count": 0,
            "legacy_default_count": 0,
            "legacy_default_keys": [],
            "findings": [],
        }
    hygiene_findings: list[str] = []
    legacy_default_findings: list[str] = []
    legacy_default_keys: list[str] = []
    for rel, raw_lines, clean_lines in files:
        if not (len(raw_lines) >= 2 and raw_lines[0].startswith("-- ABOUTME:") and raw_lines[0][11:].strip()
                and raw_lines[1].startswith("-- ABOUTME:") and raw_lines[1][11:].strip()):
            hygiene_findings.append(f"{rel}: missing two -- ABOUTME: header lines")
        for lineno, clean in enumerate(clean_lines, 1):
            hygiene_findings += [f"{rel}:{lineno}: forbidden token {m.group(1)!r}" for m in FORBIDDEN_RE.finditer(clean)]
        if rel.split("/", 1)[0] in RULE_AREAS:
            for key, finding in _fact_asserting_defaults(clean_lines, rel):
                legacy_default_keys.append(key)
                legacy_default_findings.append(finding)
    findings = hygiene_findings + legacy_default_findings
    return {
        "status": "findings" if findings else "ok",
        "count": len(findings),
        "hygiene_count": len(hygiene_findings),
        "legacy_default_count": len(legacy_default_findings),
        "legacy_default_keys": legacy_default_keys,
        "findings": findings,
    }


def _text_fields(node: Any) -> list[str]:
    if isinstance(node, str):
        return [" ".join(node.split())]
    if isinstance(node, dict):
        return [t for v in node.values() for t in _text_fields(v)]
    if isinstance(node, list):
        return [t for v in node for t in _text_fields(v)]
    return []


def check_corpus_sha_freshness(root: Path) -> dict[str, Any]:
    findings: list[str] = []
    proc_dir, raw_dir = root / "data" / "processed", root / "data" / "raw"
    fc_path = proc_dir / "fiscal_code_official.json"
    if raw_dir.is_dir() and fc_path.is_file():
        m = re.search(r'"raw_sha256"\s*:\s*"([0-9a-f]{64})"', fc_path.read_text(encoding="utf-8")[:2048])
        raw_html = raw_dir / "legislatie_just_ro_171282.html"
        if not m:
            findings.append("data/processed/fiscal_code_official.json: missing raw_sha256")
        elif not raw_html.is_file():
            findings.append("data/raw/legislatie_just_ro_171282.html: missing raw HTML")
        else:
            actual = hashlib.sha256(raw_html.read_bytes()).hexdigest()
            if actual != m.group(1):
                findings.append(f"fiscal_code_official.json: raw_sha256 {m.group(1)[:12]} != {actual[:12]}")

    @cache
    def corpus_text(rel_file: str) -> str | None:
        target = (proc_dir / rel_file).resolve()
        if not target.is_relative_to(proc_dir.resolve()) or not target.is_file():
            return None
        raw = target.read_text(encoding="utf-8")
        loaded = [json.loads(ln) for ln in raw.splitlines() if ln.strip()] if target.suffix == ".jsonl" else json.loads(raw)
        return "\0".join(_text_fields(loaded))

    for fname, _, steps in _iter_param_steps(root):
        for pname, sfrom, step in steps:
            for item in step.get("evidence") or ():
                rel_f, quote = str(item.get("file", "")), " ".join(str(item.get("quote", "")).split())
                if not rel_f or not quote:
                    continue
                hay = corpus_text(rel_f)
                if hay is None:
                    findings.append(f"data/parameters/{fname}:{pname}@{sfrom}: missing file data/processed/{rel_f}")
                elif quote not in hay:
                    findings.append(f"data/parameters/{fname}:{pname}@{sfrom}: quote not found in {rel_f}: {quote!r}")
    return {"status": "findings" if findings else "ok", "count": len(findings), "findings": findings}


def _load_active_public_ids(rules_dir: Path) -> tuple[set[str] | None, list[str]]:
    """Return active public calculation IDs from types.json (mirroring contract.NAMES) or TSV fallback."""
    types_path = rules_dir / "types.json"
    if types_path.is_file():
        types_data, _ = load_json_checked(types_path)
        rules = types_data.get("rules", {}) if isinstance(types_data, dict) else {}
        if not isinstance(rules, dict):
            return None, ["types.json: expected 'rules' object"]
        seen: dict[str, str] = {}
        findings: list[str] = []
        for decl in sorted(rules):
            pid = public_rule_id(decl)
            if pid in seen:
                findings.append(f"types.json: public ID collision {pid!r} between {seen[pid]} and {decl}")
            else:
                seen[pid] = decl
        return set(seen), findings
    catalog_decls: set[str] = set()
    found_tsv = False
    for fn in ("entries.tsv", "exports.tsv"):
        if (p := rules_dir / fn).is_file():
            found_tsv = True
            with p.open(encoding="utf-8", newline="") as f:
                catalog_decls.update(r["declaration"] for r in csv.DictReader(f, delimiter="\t") if r.get("coverage") == "catalog")
    if not found_tsv:
        return None, []
    return {public_rule_id(d) for d in catalog_decls}, []


def check_public_id_freeze(root: Path, active_ids: AbstractSet[str] | None = None) -> dict[str, Any]:
    rules_dir = root / "app" / "backend" / "rules"
    if not rules_dir.is_dir():
        return {"status": "skipped", "count": 0, "findings": []}

    findings: list[str] = []
    if active_ids is None:
        loaded_active, active_findings = _load_active_public_ids(rules_dir)
        findings.extend(active_findings)
        if loaded_active is None:
            return {"status": "findings" if findings else "skipped", "count": len(findings), "findings": findings}
        active: set[str] = loaded_active
    else:
        active = set(active_ids)

    ids_path = rules_dir / "public_ids.txt"
    aliases_path = rules_dir / "public_id_aliases.json"

    frozen_ids: set[str] = set()
    if not ids_path.is_file():
        findings.append("public_ids.txt: missing frozen public ID list (app/backend/rules/public_ids.txt)")
    else:
        raw_ids = ids_path.read_text(encoding="utf-8")
        if raw_ids and not raw_ids.endswith("\n"):
            findings.append("public_ids.txt: missing trailing newline")
        lines = raw_ids.splitlines()
        valid_lines: list[str] = []
        seen_ids: set[str] = set()
        for idx, line in enumerate(lines, 1):
            if not line or line != line.strip():
                findings.append(f"public_ids.txt:{idx}: blank or untrimmed entry {line!r}")
                continue
            if line in seen_ids:
                findings.append(f"public_ids.txt:{idx}: duplicate frozen ID {line!r}")
                continue
            seen_ids.add(line)
            valid_lines.append(line)
        if valid_lines != sorted(valid_lines):
            findings.append("public_ids.txt: IDs must be sorted lexicographically")
        frozen_ids = seen_ids

    aliases: dict[str, str] = {}
    if not aliases_path.is_file():
        findings.append("public_id_aliases.json: missing alias map (app/backend/rules/public_id_aliases.json)")
    else:
        try:
            raw_aliases, dups = load_json_checked(aliases_path)
        except json.JSONDecodeError as exc:
            findings.append(f"public_id_aliases.json: invalid JSON ({exc.msg})")
            raw_aliases, dups = None, []
        findings += [f"public_id_aliases.json: duplicate key {k!r}" for k in dups]
        if raw_aliases is not None:
            if not isinstance(raw_aliases, dict):
                findings.append("public_id_aliases.json: expected top-level JSON object mapping retired ID to active ID")
            else:
                for old_id, target in sorted(raw_aliases.items()):
                    if not isinstance(old_id, str) or not old_id or old_id != old_id.strip():
                        findings.append(f"public_id_aliases.json: invalid alias key {old_id!r}")
                        continue
                    if not isinstance(target, str) or not target or target != target.strip():
                        findings.append(f"public_id_aliases.json:{old_id}: target must be a non-empty string")
                        continue
                    aliases[old_id] = target

    if ids_path.is_file():
        for old_id, target in sorted(aliases.items()):
            if old_id not in frozen_ids:
                findings.append(f"public_id_aliases.json:{old_id}: alias key is not recorded in public_ids.txt")
            if old_id in active:
                findings.append(f"public_id_aliases.json:{old_id}: cannot alias an active public ID")
            if target == old_id:
                findings.append(f"public_id_aliases.json:{old_id}: self-alias is not allowed")
            elif target in aliases:
                findings.append(
                    f"public_id_aliases.json:{old_id} -> {target}: alias chain/cycle is not allowed (target must be an active public ID)"
                )
            elif target not in active:
                findings.append(
                    f"public_id_aliases.json:{old_id} -> {target}: alias target is not an active public ID"
                )

        for missing_id in sorted(frozen_ids - active):
            if missing_id not in aliases:
                findings.append(
                    f"public_ids.txt: frozen public ID {missing_id!r} disappeared without an alias in public_id_aliases.json"
                )

        for new_id in sorted(active - frozen_ids):
            findings.append(
                f"public_ids.txt: active public ID {new_id!r} is not frozen in public_ids.txt (add it in sorted order to freeze it)"
            )

    return {"status": "findings" if findings else "ok", "count": len(findings), "findings": findings}


def run_checks(root: Path, selected: list[str] | None = None) -> dict[str, Any]:
    t0 = time.perf_counter()
    names = list(dict.fromkeys(selected)) if selected else list(ALL_CHECKS)
    needs_lean = any(n in ("time-discipline", "blocker-coverage", "lean-hygiene-and-defaults") for n in names)
    lean_files = _load_lean_files(root) if needs_lean else None
    runners = {
        "time-discipline": lambda: check_time_discipline(root, lean_files),
        "blocker-coverage": lambda: check_blocker_coverage(root, lean_files),
        "catalog-metadata-integrity": lambda: check_catalog_metadata(root),
        "lean-hygiene-and-defaults": lambda: check_lean_hygiene(root, lean_files),
        "corpus-sha-freshness": lambda: check_corpus_sha_freshness(root),
        "public-id-freeze": lambda: check_public_id_freeze(root),
    }
    checks = {name: runners[name]() for name in names}
    return {"elapsed_seconds": round(time.perf_counter() - t0, 3), "total": sum(c["count"] for c in checks.values()), "checks": checks}


def run_all(root: Path) -> dict[str, Any]:
    return run_checks(root)


def evaluate_ci(
    report: dict[str, Any],
    root: Path | None = None,
    max_legacy_defaults: int = MAX_LEGACY_STRUCT_DEFAULTS,
) -> tuple[bool, list[str]]:
    checks = report["checks"]
    failures: list[str] = []
    for name in ("time-discipline", "catalog-metadata-integrity", "corpus-sha-freshness"):
        res = checks[name]
        if res["count"] > 0:
            failures.append(f"{name}: {res['count']} findings (expected 0)")
    for name in ("blocker-coverage", "public-id-freeze"):
        res = checks[name]
        if res["status"] != "ok" or res["count"] > 0:
            failures.append(f"{name}: status={res['status']!r}, count={res['count']} (expected ok/0)")
    lh = checks["lean-hygiene-and-defaults"]
    hygiene_cnt = lh.get("hygiene_count", 0)
    legacy_cnt = lh.get("legacy_default_count", lh["count"])
    legacy_keys = lh.get("legacy_default_keys", [])
    if hygiene_cnt > 0:
        failures.append(f"lean-hygiene-and-defaults: {hygiene_cnt} ABOUTME/forbidden-token findings (expected 0)")
    allowlist = load_legacy_default_allowlist(ROOT if root is None else root)
    unallowed = sorted({k for k in legacy_keys if k not in allowlist})
    if unallowed:
        sample = ", ".join(unallowed[:5])
        extra = f" (+{len(unallowed) - 5} more)" if len(unallowed) > 5 else ""
        failures.append(
            f"lean-hygiene-and-defaults: {len(unallowed)} new legacy struct default(s) not in {ALLOWLIST_REL_PATH}: {sample}{extra}"
        )
    ceiling = min(max_legacy_defaults, len(allowlist)) if allowlist else max_legacy_defaults
    if legacy_cnt > ceiling:
        failures.append(
            f"lean-hygiene-and-defaults: {legacy_cnt} legacy struct defaults exceeds ratchet ceiling {ceiling}"
        )
    return (not failures), failures


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Static law-change and drift guardrail for RoFiscal.")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--check", action="append", choices=ALL_CHECKS, help="Run only the named check (repeatable).")
    parser.add_argument("--all", action="store_true", help="Print all findings without truncation.")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--ci", action="store_true", help="Enforce CI gates (0 findings on 5 checks + allowlisted legacy defaults ratchet).")
    parser.add_argument("--examples", type=int, default=5)
    args = parser.parse_args(argv)
    if args.ci and args.check:
        parser.error("--ci runs all six checks and cannot be combined with --check")
    report = run_checks(args.root, args.check)
    ci_ok, ci_failures = evaluate_ci(report, root=args.root) if args.ci else (True, [])
    if args.ci:
        report["ci"] = {"ok": ci_ok, "max_legacy_defaults": MAX_LEGACY_STRUCT_DEFAULTS, "failures": ci_failures}
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        limit = None if args.all else args.examples
        for name, res in report["checks"].items():
            note = f" ({res['status']})" if res["status"] not in ("ok", "findings") else ""
            if args.ci and name == "lean-hygiene-and-defaults":
                note = f" (hygiene={res.get('hygiene_count', 0)}, legacy_defaults={res.get('legacy_default_count', res['count'])}/{MAX_LEGACY_STRUCT_DEFAULTS})"
            print(f"{res['count']:6d}  {name}{note}")
            for item in res["findings"][:limit]:
                print(f"        {item}")
        print(f"{report['total']:6d}  total ({report['elapsed_seconds']:.2f}s)")
        if args.ci:
            if ci_ok:
                print("CI OK")
            else:
                print("CI FAILED:")
                for msg in ci_failures:
                    print(f"  - {msg}")
    if args.ci:
        return 0 if ci_ok else 1
    return 1 if args.strict and report["total"] > 0 else 0


if __name__ == "__main__":
    sys.exit(main())
