# ABOUTME: Offline migration map generator and structured-data rewriter for the public naming cutover.
# ABOUTME: Derives exact pre-to-post rule ID, field key and enum tag mappings from types.json and terms.json.
from __future__ import annotations

import argparse
import gzip
import json
import re
from collections import defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
RULES_DIR = ROOT / "app/backend/rules"
MAP_PATH = ROOT / "consolidation/maps/wave-3g2-public-map.json"

VERDICT = "RoFiscal.Core.Verdict"
DAY = "RoFiscal.Core.Day"
BANI = "RoFiscal.Core.Bani"
BNR = "RoFiscal.Core.BnrRate"
RATIO = "RoFiscal.Core.Rate"
WORK_CALENDAR = "RoFiscal.Procedure.ProcSanctions.WorkCalendar"
DATES = frozenset({"CivilDate", "CDate", "CalDate", "Date"})
ISO_FIELDS = frozenset({
    "RoFiscal.Articles.TitleVI.PaymentCurrency.FCY.isoCode",
    "RoFiscal.Articles.TitleVI.BnrFixing.currencyIso",
})
RESERVED_SELECTORS = frozenset({"rule", "mode", "query_kind"})

OLD_UNITS = {
    "currency": "major",
    "lei": "lei",
    "bani": "lei",
    "eur": "eur",
    "cents": "eur",
    "rate": "pct",
    "percent": "pct",
}
NEW_UNITS = {
    **OLD_UNITS,
    "date": "date",
    "year": "year",
}
UNIT_TAILS = {
    "lei": ("_exact_bani", "_bani", "_lei", "_ron"),
    "eur": ("_cents", "_eur"),
    "pct": ("_pct", "_percent"),
    "date": ("_date", "_day"),
    "year": ("_year",),
    "major": ("_exact_minor", "_minor_units", "_minor", "_major"),
}


def to_snake_case(name: str) -> str:
    step = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", name)
    step = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1_\2", step)
    return re.sub(r"__+", "_", step).lower()


def public_rule_id(lean_short: str) -> str:
    if lean_short.startswith("eval") and len(lean_short) > 4 and lean_short[4].isupper():
        lean_short = lean_short[4:]
    return to_snake_case(lean_short)


def public_enum_tag(ctor_or_tag: str) -> str:
    return to_snake_case(ctor_or_tag.rsplit(".", 1)[-1])


def normalize_field_key(base: str, suffix: str | None) -> str:
    if not suffix:
        return base
    for tail in UNIT_TAILS.get(suffix, ()):
        if base.endswith(tail) and len(base) > len(tail):
            base = base[: -len(tail)]
            break
        if base == tail.lstrip("_"):
            return suffix
    if base == suffix or base.endswith("_" + suffix):
        return base
    return f"{base}_{suffix}"


def _parts(ty: str) -> tuple[str, ...]:
    head, bracket, tail = ty.partition("[")
    if not bracket:
        return (head,)
    depth = start = 0
    args = []
    for i, char in enumerate(tail[:-1]):
        if char == "," and not depth:
            args.append(tail[start:i])
            start = i + 1
        depth += (char == "[") - (char == "]")
    return head, *args, tail[start:-1]


def _unwrap_type(ty: str) -> str:
    while _parts(ty)[0] in ("List", "Option", VERDICT):
        ty = _parts(ty)[1]
    return ty


def _choices(ctors: dict[str, Any], ty: str) -> dict[str, list]:
    head, *args = _parts(ty)
    if head == "Prod":
        return {"Prod.mk": [["first", args[0]], ["second", args[1]]]}
    if head == "Sum":
        return {"Sum.inl": [["left", args[0]]], "Sum.inr": [["right", args[1]]]}
    return ctors.get(ty, {})


def _unit_of(terms: dict[str, Any], ref: str, ty: str) -> str:
    if ty == BANI:
        return "bani"
    if ty == BNR:
        return "ron4"
    if ty == RATIO:
        return "rate"
    return terms[ref][2].removeprefix("signed_")


def _old_key(terms: dict[str, Any], ref: str, internal_path: str, ty: str) -> str:
    suffix = OLD_UNITS.get(_unit_of(terms, ref, ty))
    return internal_path + ("_" + suffix if suffix else "")


def _new_suffix(terms: dict[str, Any], ref: str, ty: str) -> str | None:
    inner = _unwrap_type(ty)
    head = _parts(inner)[0]
    if head == DAY or head.rsplit(".", 1)[-1] in DATES:
        return "date"
    if inner == BANI:
        return "lei"
    if inner == RATIO:
        return "pct"
    return NEW_UNITS.get(_unit_of(terms, ref, ty))


def _new_key(terms: dict[str, Any], ref: str, public_path: str, ty: str) -> str:
    return normalize_field_key(public_path, _new_suffix(terms, ref, ty))


def build_migration_map() -> dict[str, Any]:
    types_data = json.loads((RULES_DIR / "types.json").read_text(encoding="utf-8"))
    terms = json.loads((RULES_DIR / "terms.json").read_text(encoding="utf-8"))
    rules_meta = types_data["rules"]
    ctors = types_data["constructors"]

    rule_map: dict[str, str] = {}
    seen_new_rules: dict[str, str] = {}
    for full_name in rules_meta:
        old_rule = full_name.rsplit(".", 1)[1]
        new_rule = public_rule_id(old_rule)
        if new_rule in seen_new_rules:
            raise ValueError(f"Rule ID collision: {new_rule!r} from {seen_new_rules[new_rule]} and {old_rule}")
        seen_new_rules[new_rule] = old_rule
        rule_map[old_rule] = new_rule

    positions: list[dict[str, Any]] = []
    fields_by_rule: dict[str, dict[str, str]] = {}
    enums_by_rule_key: dict[str, dict[str, dict[str, str]]] = {}
    list_item_fields_by_rule: dict[str, dict[str, dict[str, str]]] = {}
    list_item_enums_by_rule: dict[str, dict[str, dict[str, dict[str, str]]]] = {}
    simple_list_enums_by_rule: dict[str, dict[str, dict[str, str]]] = {}

    for full_name, sig in rules_meta.items():
        old_rule = full_name.rsplit(".", 1)[1]
        new_rule = rule_map[old_rule]
        rule_fields: dict[str, str] = {}
        rule_enums: dict[str, dict[str, str]] = {}
        rule_list_items: dict[str, dict[str, str]] = {}
        rule_list_item_enums: dict[str, dict[str, dict[str, str]]] = {}
        rule_simple_list_enums: dict[str, dict[str, str]] = {}
        seen_new_keys: dict[str, str] = {}

        def enum_map_for(ref: str, ty: str) -> dict[str, str]:
            if ref in ISO_FIELDS or ty.startswith("Prod["):
                return {}
            ch = _choices(ctors, ty)
            tags = [c.rsplit(".", 1)[1] for c in ch if c != ty + ".mk"]
            if not tags:
                return {}
            mapped: dict[str, str] = {}
            rev: dict[str, str] = {}
            for old_tag in tags:
                new_tag = public_enum_tag(old_tag)
                if new_tag in rev and rev[new_tag] != old_tag:
                    raise ValueError(f"Enum collision in {ty}: {rev[new_tag]} and {old_tag} -> {new_tag}")
                rev[new_tag] = old_tag
                mapped[old_tag] = new_tag
            return mapped

        def walk(
            ref: str,
            internal_path: str,
            public_path: str,
            ty: str,
            enclosing_list_old_key: str | None = None,
        ) -> None:
            head = _parts(ty)[0]
            if head in ("Proof", "Function", WORK_CALENDAR):
                return
            if head in ("Option", VERDICT):
                walk(ref, internal_path, public_path, _parts(ty)[1], enclosing_list_old_key)
                return
            if head == "List":
                list_old_k = _old_key(terms, ref, internal_path, ty)
                list_new_k = _new_key(terms, ref, public_path, ty)
                rule_fields[list_old_k] = list_new_k
                inner_ty = _parts(ty)[1]
                # Check if simple enum list
                inner_enums = enum_map_for(ref, inner_ty)
                inner_ch = _choices(ctors, inner_ty)
                if inner_enums and not any(inner_ch.values()):
                    rule_simple_list_enums[list_old_k] = inner_enums
                walk(ref, internal_path, public_path, inner_ty, list_old_k)
                return

            old_k = _old_key(terms, ref, internal_path, ty)
            new_k = _new_key(terms, ref, public_path, ty)
            if new_k in RESERVED_SELECTORS:
                raise ValueError(f"Reserved selector hit: {old_rule} {internal_path} -> {new_k}")
            if new_k.startswith("_"):
                raise ValueError(f"Leading underscore key: {old_rule} {internal_path} -> {new_k}")
            if new_k in seen_new_keys:
                raise ValueError(
                    f"Key collision in {old_rule}: {seen_new_keys[new_k]} and {internal_path} -> {new_k}"
                )
            seen_new_keys[new_k] = internal_path

            emap = enum_map_for(ref, ty)
            positions.append({
                "old_rule": old_rule,
                "new_rule": new_rule,
                "internal_path": internal_path,
                "public_path": public_path,
                "ref": ref,
                "ty": ty,
                "old_key": old_k,
                "new_key": new_k,
                "old_unit": OLD_UNITS.get(_unit_of(terms, ref, ty)),
                "new_unit": _new_suffix(terms, ref, ty),
                **({"enums": emap} if emap else {}),
            })
            rule_fields[old_k] = new_k
            if emap:
                rule_enums[old_k] = emap
            if enclosing_list_old_key is not None and old_k != enclosing_list_old_key:
                rule_list_items.setdefault(enclosing_list_old_key, {})[old_k] = new_k
                if emap:
                    rule_list_item_enums.setdefault(enclosing_list_old_key, {})[old_k] = emap

            if head.rsplit(".", 1)[-1] in DATES or head in (RATIO, BNR) or head.endswith(".CivilMonth"):
                return
            for ctor, ctor_fields in _choices(ctors, ty).items():
                parent, tag = ctor.rsplit(".", 1)
                owner = parent if tag == "mk" else ctor
                iprefix = internal_path if tag == "mk" else internal_path + "_" + tag
                pprefix = public_path if tag == "mk" else public_path + "_" + to_snake_case(tag)
                for fname, fty in ctor_fields:
                    if fty == ty:
                        continue
                    fref = (
                        ref
                        if parent == "Sum"
                        else (ref if parent == "Prod" else owner) + "." + fname
                    )
                    walk(fref, iprefix + "_" + fname, pprefix + "_" + to_snake_case(fname), fty, enclosing_list_old_key)

        for arg_name, arg_ty in sig["args"]:
            walk(full_name + "." + arg_name, old_rule + "_" + arg_name, to_snake_case(arg_name), arg_ty)
        walk(full_name + ".answer", old_rule + "_answer", "answer", sig["out"])

        fields_by_rule[old_rule] = rule_fields
        if rule_enums:
            enums_by_rule_key[old_rule] = rule_enums
        if rule_list_items:
            list_item_fields_by_rule[old_rule] = rule_list_items
        if rule_list_item_enums:
            list_item_enums_by_rule[old_rule] = rule_list_item_enums
        if rule_simple_list_enums:
            simple_list_enums_by_rule[old_rule] = rule_simple_list_enums

    return {
        "version": 1,
        "summary": {
            "rules": len(rule_map),
            "positions": len(positions),
            "rules_with_enums": len(enums_by_rule_key),
        },
        "rules": rule_map,
        "fields_by_rule": fields_by_rule,
        "enums_by_rule_key": enums_by_rule_key,
        "list_item_fields_by_rule": list_item_fields_by_rule,
        "list_item_enums_by_rule": list_item_enums_by_rule,
        "simple_list_enums_by_rule": simple_list_enums_by_rule,
        "positions": positions,
    }


def _rewrite_rule_value(
    old_rule: str,
    old_key: str,
    value: Any,
    mmap: dict[str, Any],
) -> Any:
    enums_by_key = mmap["enums_by_rule_key"].get(old_rule, {})
    simple_list_enums = mmap["simple_list_enums_by_rule"].get(old_rule, {})
    fields_map = mmap["fields_by_rule"].get(old_rule, {})

    if isinstance(value, str):
        emap = enums_by_key.get(old_key)
        if emap and value in emap:
            return emap[value]
        return value
    if isinstance(value, list):
        if old_key in simple_list_enums:
            emap = simple_list_enums[old_key]
            return [emap.get(v, v) if isinstance(v, str) else v for v in value]
        return [_rewrite_rule_value(old_rule, old_key, item, mmap) for item in value]
    if isinstance(value, dict):
        return rewrite_rule_dict(old_rule, value, mmap)
    return value


def rewrite_rule_dict(old_rule: str, data: dict[str, Any], mmap: dict[str, Any]) -> dict[str, Any]:
    """Recursively rewrite a dict of rule inputs or structured_result values for old_rule."""
    fields_map = mmap["fields_by_rule"].get(old_rule, {})
    rule_map = mmap["rules"]
    out: dict[str, Any] = {}
    for k, v in data.items():
        if k == "rule" and isinstance(v, str) and v in rule_map:
            out[k] = rule_map[v]
            continue
        # Handle _ro / _en translated sibling keys in structured_result
        if k.endswith(("_ro", "_en")) and k[:-3] in fields_map:
            out[fields_map[k[:-3]] + k[-3:]] = v
            continue
        new_k = fields_map.get(k, k)
        if k == "value" and isinstance(v, dict) and "verdict_kind" in data:
            out[new_k] = rewrite_rule_dict(old_rule, v, mmap)
            continue
        if k in ("yes", "no") and isinstance(v, dict) and "verdict_kind" in data:
            out[new_k] = rewrite_rule_dict(old_rule, v, mmap)
            continue
        out[new_k] = _rewrite_rule_value(old_rule, k, v, mmap)
    return out


def rewrite_field_path(old_rule: str, path: str, mmap: dict[str, Any]) -> str:
    """Rewrite a dotted/indexed field path like 'rule_items[0].rule_items_field'."""
    fields_map = mmap["fields_by_rule"].get(old_rule, {})
    parts_out = []
    for seg in path.split("."):
        name, sep, rest = seg.partition("[")
        new_name = fields_map.get(name, name)
        parts_out.append(new_name + sep + rest if sep else new_name)
    return ".".join(parts_out)


def rewrite_law_files(mmap: dict[str, Any]) -> None:
    rule_map = mmap["rules"]
    rule_pat = re.compile(r"\b(" + "|".join(re.escape(r) for r in sorted(rule_map, key=len, reverse=True)) + r")\b")

    # 1. defaults.json
    defaults_path = RULES_DIR / "defaults.json"
    defaults = json.loads(defaults_path.read_text(encoding="utf-8"))
    if defaults.get("RoFiscal.Articles.TitleVI.evalTitleVIRouted.phase") == "atSource":
        defaults["RoFiscal.Articles.TitleVI.evalTitleVIRouted.phase"] = "at_source"
    defaults_path.write_text(json.dumps(defaults, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # 2. cards.json
    cards_path = RULES_DIR / "cards.json"
    cards = json.loads(cards_path.read_text(encoding="utf-8"))
    new_cards: dict[str, Any] = {}
    for old_rule, entry in cards.items():
        new_rule = rule_map.get(old_rule, old_rule)
        updated = dict(entry)
        if isinstance(updated.get("related"), str):
            updated["related"] = rule_pat.sub(lambda m: rule_map[m.group(1)], updated["related"])
        new_cards[new_rule] = updated
    cards_path.write_text(json.dumps(new_cards, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Rewrote defaults.json and cards.json ({len(new_cards)} cards)")


def rewrite_web_files(web_root: Path, mmap: dict[str, Any]) -> None:
    rule_map = mmap["rules"]

    # 1. app/tests/rule_cases.json
    rc_path = web_root / "app/tests/rule_cases.json"
    rc = json.loads(rc_path.read_text(encoding="utf-8"))
    new_rc = {
        rule_map.get(old_rule, old_rule): rewrite_rule_dict(old_rule, params, mmap)
        for old_rule, params in rc.items()
    }
    rc_path.write_text(json.dumps(new_rc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Rewrote rule_cases.json ({len(new_rc)} cases)")

    # 2. app/tests/chat_harness_cases.json
    ch_path = web_root / "app/tests/chat_harness_cases.json"
    ch = json.loads(ch_path.read_text(encoding="utf-8"))
    for case in ch:
        old_rule = case.get("rule")
        if old_rule and old_rule in rule_map:
            case["rule"] = rule_map[old_rule]
            if case.get("selector") in rule_map:
                case["selector"] = rule_map[case["selector"]]
            for turn in case.get("turns", []):
                if isinstance(turn.get("inputs"), dict):
                    turn["inputs"] = rewrite_rule_dict(old_rule, turn["inputs"], mmap)
                if isinstance(turn.get("missing"), list):
                    turn["missing"] = [rewrite_field_path(old_rule, m, mmap) for m in turn["missing"]]
            if isinstance(case.get("result"), dict):
                case["result"] = rewrite_rule_dict(old_rule, case["result"], mmap)
    ch_path.write_text(json.dumps(ch, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Rewrote chat_harness_cases.json ({len(ch)} cases)")

    # 3. app/tests/boundary_cases.json
    bc_path = web_root / "app/tests/boundary_cases.json"
    bc = json.loads(bc_path.read_text(encoding="utf-8"))
    calc_old_rule: dict[str, str] = {}
    for cid, cspec in bc.get("calculations", {}).items():
        if cspec.get("engine") == "fiscal_rule":
            old_rule = cspec.get("inputs", {}).get("rule")
            if old_rule in rule_map:
                calc_old_rule[cid] = old_rule
                cspec["inputs"] = rewrite_rule_dict(old_rule, cspec["inputs"], mmap)
    for item in bc.get("cases", []):
        cid = item.get("calculation")
        if cid in calc_old_rule:
            old_rule = calc_old_rule[cid]
            if isinstance(item.get("inputs"), dict):
                item["inputs"] = rewrite_rule_dict(old_rule, item["inputs"], mmap)
            amt = item.get("amount")
            if isinstance(amt, dict) and isinstance(amt.get("field"), str):
                old_field = amt["field"]
                fields_map = mmap["fields_by_rule"].get(old_rule, {})
                enums_map = mmap["enums_by_rule_key"].get(old_rule, {})
                if old_field in fields_map:
                    amt["field"] = fields_map[old_field]
                if isinstance(amt.get("value"), str) and old_field in enums_map:
                    amt["value"] = enums_map[old_field].get(amt["value"], amt["value"])
                elif isinstance(amt.get("value"), dict):
                    amt["value"] = rewrite_rule_dict(old_rule, amt["value"], mmap)
    bc_path.write_text(json.dumps(bc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Rewrote boundary_cases.json ({len(calc_old_rule)} fiscal_rule calculations)")

    # 4. app/tests/chat_proof_cases.json
    cpc_path = web_root / "app/tests/chat_proof_cases.json"
    cpc = json.loads(cpc_path.read_text(encoding="utf-8"))
    cpc_changed = 0
    for item in cpc:
        if item.get("engine") == "fiscal_rule":
            old_rule = item.get("params", {}).get("rule")
            if old_rule in rule_map:
                item["params"] = rewrite_rule_dict(old_rule, item["params"], mmap)
                cpc_changed += 1
    if cpc_changed:
        cpc_path.write_text(json.dumps(cpc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Checked chat_proof_cases.json ({cpc_changed} fiscal_rule cases updated)")

    # 5. app/tests/chat_live_cases.json
    cl_path = web_root / "app/tests/chat_live_cases.json"
    cl = json.loads(cl_path.read_text(encoding="utf-8"))
    for item in cl:
        if item.get("engine") == "fiscal_rule":
            old_rule = item.get("selector")
            if old_rule in rule_map:
                item["selector"] = rule_map[old_rule]
                if isinstance(item.get("inputs"), dict):
                    item["inputs"] = rewrite_rule_dict(old_rule, item["inputs"], mmap)
                if isinstance(item.get("missing"), list):
                    item["missing"] = [rewrite_field_path(old_rule, m, mmap) for m in item["missing"]]
                if isinstance(item.get("unnecessary"), list):
                    item["unnecessary"] = [rewrite_field_path(old_rule, m, mmap) for m in item["unnecessary"]]
                if isinstance(item.get("result"), dict):
                    item["result"] = rewrite_rule_dict(old_rule, item["result"], mmap)
    cl_path.write_text(json.dumps(cl, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Rewrote chat_live_cases.json ({len(cl)} cases)")

    # 6. Router fixtures
    rbl_path = web_root / "app/tests/router_baseline_labels.json"
    rbl = json.loads(rbl_path.read_text(encoding="utf-8"))
    new_rbl = {rule_map.get(k, k): v for k, v in rbl.items()}
    rbl_path.write_text(json.dumps(new_rbl, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    for rel in ("app/tests/router_distinctions.json", "app/tests/router_holdout.json"):
        p = web_root / rel
        data = json.loads(p.read_text(encoding="utf-8"))
        for entry in data:
            exp = entry.get("expected")
            if isinstance(exp, dict) and exp.get("rule") in rule_map:
                exp["rule"] = rule_map[exp["rule"]]
        p.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("Rewrote router_{baseline_labels,distinctions,holdout}.json")

    # 7. golden/routing-baseline.json
    rb_path = web_root / "golden/routing-baseline.json"
    rb = json.loads(rb_path.read_text(encoding="utf-8"))
    for entry in rb.get("cases", []):
        for key in ("expected", "picked", "picked_first"):
            obj = entry.get(key)
            if isinstance(obj, dict) and obj.get("rule") in rule_map:
                obj["rule"] = rule_map[obj["rule"]]
    rb_path.write_text(json.dumps(rb, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Rewrote golden/routing-baseline.json ({len(rb.get('cases', []))} cases)")

    # 8. golden/intended.tsv (case column only!)
    int_path = web_root / "golden/intended.tsv"
    lines = int_path.read_text(encoding="utf-8").splitlines()
    new_lines = [lines[0]]
    rewritten_int = 0
    for line in lines[1:]:
        cols = line.split("\t")
        if cols and cols[0].startswith("rule:"):
            rest = cols[0][len("rule:") :]
            old_r, sep, suffix = rest.partition("@")
            if old_r in rule_map:
                cols[0] = "rule:" + rule_map[old_r] + sep + suffix
                rewritten_int += 1
        new_lines.append("\t".join(cols))
    int_path.write_text("\n".join(new_lines) + "\n", encoding="utf-8")
    print(f"Rewrote golden/intended.tsv ({rewritten_int} rule: rows)")

    # 9. golden/baseline.jsonl.gz (deterministic gzip mtime=0)
    base_path = web_root / "golden/baseline.jsonl.gz"
    raw_lines = gzip.decompress(base_path.read_bytes()).decode("utf-8").splitlines()
    out_lines: list[str] = []
    rewritten_base = 0
    for raw in raw_lines:
        row = json.loads(raw)
        if row.get("engine") == "fiscal_rule":
            old_rule = row.get("params", {}).get("rule")
            if old_rule in rule_map:
                new_rule = rule_map[old_rule]
                if row["id"].startswith("rule:"):
                    rest = row["id"][len("rule:") :]
                    old_r, sep, suffix = rest.partition("@")
                    if old_r == old_rule:
                        row["id"] = "rule:" + new_rule + sep + suffix
                row["params"] = rewrite_rule_dict(old_rule, row["params"], mmap)
                outcome = row.get("outcome")
                if isinstance(outcome, dict):
                    if isinstance(outcome.get("structured_result"), dict):
                        outcome["structured_result"] = rewrite_rule_dict(old_rule, outcome["structured_result"], mmap)
                    if isinstance(outcome.get("ask"), dict):
                        outcome["ask"] = rewrite_rule_dict(old_rule, outcome["ask"], mmap)
                rewritten_base += 1
        out_lines.append(json.dumps(row, ensure_ascii=False, sort_keys=True))
    encoded = ("\n".join(out_lines) + "\n").encode("utf-8")
    base_path.write_bytes(gzip.compress(encoded, mtime=0))
    print(f"Rewrote golden/baseline.jsonl.gz ({rewritten_base} fiscal_rule rows out of {len(out_lines)})")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate-map", action="store_true", help="Generate wave-3g2-public-map.json")
    parser.add_argument("--rewrite-law", action="store_true", help="Rewrite law defaults.json and cards.json")
    parser.add_argument("--rewrite-web", type=Path, help="Rewrite structured web fixtures and golden baselines")
    args = parser.parse_args()

    if args.generate_map or not MAP_PATH.exists():
        mmap = build_migration_map()
        MAP_PATH.parent.mkdir(parents=True, exist_ok=True)
        MAP_PATH.write_text(json.dumps(mmap, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"Wrote {MAP_PATH} ({mmap['summary']})")
    else:
        mmap = json.loads(MAP_PATH.read_text(encoding="utf-8"))

    if args.rewrite_law:
        rewrite_law_files(mmap)
    if args.rewrite_web:
        rewrite_web_files(args.rewrite_web, mmap)


if __name__ == "__main__":
    main()
