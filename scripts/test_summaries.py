# ABOUTME: Validates app/backend/rules/summaries.json against the Lean rule contract, types.json, and live Pydantic input models.
# ABOUTME: Guards against duplicate keys, unknown IDs, invalid fields/variants/placeholders/tags, em dashes, and unresolved citations.
from __future__ import annotations

import json
import string
import sys
import typing
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from pydantic import BaseModel

from app.backend.law_sources import PROCESSED_DIR, RELATED_ACTS, VALID_LAW_SOURCES
from app.backend.rules.arguments import model_for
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
EM_DASH = "\u2014"
ALLOWED_SPEC_KEYS = frozenset({
    "fields",
    "by_status",
    "status_field",
    "limit",
    "exclude_values",
    "flatten",
    "template",
    "caveats",
    "sources",
    "source_variants",
    "question_text",
    "standalone_answer",
    "variants",
})
ALLOWED_VARIANT_KEYS = frozenset({
    "when",
    "when_input",
    "fields",
    "limit",
    "exclude_values",
    "flatten",
    "template",
    "caveats",
})
VARIANT_OVERRIDE_KEYS = frozenset({
    "fields",
    "limit",
    "exclude_values",
    "flatten",
    "template",
    "caveats",
})
ALLOWED_SOURCE_VARIANT_KEYS = frozenset({
    "when",
    "when_input",
    "sources",
})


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


def _validate_bilingual_text(owner: str, value: object) -> dict[str, str]:
    if not isinstance(value, dict) or set(value) != {"en", "ro"}:
        raise ValueError(f"{owner}: must be a bilingual {{'en', 'ro'}} object")
    for lang in ("en", "ro"):
        text = value[lang]
        if not isinstance(text, str) or not text.strip():
            raise ValueError(f"{owner}.{lang}: must be a non-empty string")
        if EM_DASH in text:
            raise ValueError(f"{owner}.{lang}: must not contain an em dash")
    return value


def _template_placeholders(owner: str, text: str) -> set[str]:
    keys: set[str] = set()
    for _, field_name, format_spec, conversion in string.Formatter().parse(text):
        if field_name is None:
            continue
        if not field_name or format_spec or conversion:
            raise ValueError(f"{owner}: invalid template placeholder {{{field_name!r}}} (plain key only)")
        keys.add(field_name)
    return keys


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
    all_keys: set[str] = set()
    field_types: dict[str, tuple[str, set[str] | None]] = {}
    all_enum_tags: set[str] = set()
    for pos in _walk_output_positions(root_pos):
        all_keys.add(pos.key)
        inner = pos
        while parts(inner.ty)[0] in (VERDICT, "Option"):
            inner = inner.inner()
        if inner.ty == "Bool":
            field_types[pos.key] = ("bool", None)
        else:
            inner_ctors = choices(inner.ty)
            if inner_ctors and not (len(inner_ctors) == 1 and next(iter(inner_ctors)).endswith(".mk")):
                tags = {public_enum_tag(c) for c in inner_ctors}
                field_types[pos.key] = ("enum", tags)
                all_enum_tags |= tags
            elif pos.key not in field_types:
                field_types[pos.key] = ("other", None)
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
        "field_types": field_types,
        "all_enum_tags": all_enum_tags,
    }


def _input_field_types(model: type) -> dict[str, tuple[str, set[object] | None]]:
    out: dict[str, tuple[str, set[object] | None]] = {}
    for fname, finfo in model.model_fields.items():
        if fname == "rule":
            continue
        literals: set[object] = set()
        is_bool = False
        stack = [finfo.annotation]
        while stack:
            ann = stack.pop()
            origin = typing.get_origin(ann)
            if origin is typing.Literal:
                literals.update(typing.get_args(ann))
            elif ann is bool:
                is_bool = True
            elif isinstance(ann, type) and issubclass(ann, BaseModel):
                out.update(_input_field_types(ann))
            else:
                stack.extend(typing.get_args(ann))
        if literals:
            out[fname] = ("enum", literals)
        elif is_bool:
            out[fname] = ("bool", None)
        else:
            out[fname] = ("other", None)
    return out


_CORPUS_CACHE: dict[str, object] = {}


def _check_source_pair(owner: str, pair: object) -> None:
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError(f"{owner}: source entry must be [source, designation], got {pair!r}")
    source, designation = pair
    if not isinstance(source, str) or not isinstance(designation, str) or not source.strip() or not designation.strip():
        raise ValueError(f"{owner}: invalid source pair {pair!r}")
    if not _CORPUS_CACHE:
        fc = json.loads((PROCESSED_DIR / "fiscal_code_official.json").read_text(encoding="utf-8"))
        _CORPUS_CACHE["fc"] = (
            {str(a["desig_str"]) for a in fc["articles"]}
            if isinstance(fc["articles"], list)
            else set(fc["articles"].keys())
        )
        hg = json.loads((PROCESSED_DIR / "hg_1_2016_norme.json").read_text(encoding="utf-8"))
        _CORPUS_CACHE["hg"] = {p["point_key"] for p in hg["points"]}
        cpf = json.loads((PROCESSED_DIR / "cpf_207_2015.json").read_text(encoding="utf-8"))
        _CORPUS_CACHE["cpf"] = (
            {str(a["desig_str"]) for a in cpf["articles"]}
            if isinstance(cpf["articles"], list)
            else set(cpf["articles"].keys())
        )
        _CORPUS_CACHE["acts"] = {}
    if source not in VALID_LAW_SOURCES:
        raise ValueError(f"{owner}: unknown law source {source!r}")
    if source == "fiscal_code":
        if designation not in _CORPUS_CACHE["fc"]:
            raise ValueError(f"{owner}: unknown fiscal_code designation {designation!r}")
    elif source == "hg_norme":
        if designation not in _CORPUS_CACHE["hg"] and designation not in _CORPUS_CACHE["fc"]:
            raise ValueError(f"{owner}: unknown hg_norme designation {designation!r}")
    elif source == "cpf":
        if designation not in _CORPUS_CACHE["cpf"]:
            raise ValueError(f"{owner}: unknown cpf designation {designation!r}")
    else:
        act_id = RELATED_ACTS.get(source, source)
        acts: dict[str, set[str]] = _CORPUS_CACHE["acts"]
        if act_id not in acts:
            path = PROCESSED_DIR / "law_texts" / f"{act_id}.json"
            if not path.exists():
                raise ValueError(f"{owner}: missing processed law text file for {act_id!r}")
            data = json.loads(path.read_text(encoding="utf-8"))
            acts[act_id] = set(data.get("sections", {}).keys()) | {"overview"}
        if designation not in acts[act_id]:
            raise ValueError(f"{owner}: unknown {source} designation {designation!r}")


def _resolve_field_key(field_name: str) -> str:
    return "answer" if field_name == "answer" else f"answer_{field_name}"


def _validate_condition(
    owner: str,
    cond: object,
    field_types: dict[str, tuple[str, set[object] | None]],
    *,
    is_result: bool,
) -> None:
    if not isinstance(cond, dict):
        raise ValueError(f"{owner}: condition must be a JSON object")
    field = cond.get("field")
    if not isinstance(field, str) or not field.strip():
        raise ValueError(f"{owner}: condition missing non-empty 'field'")
    ops = set(cond) - {"field"}
    if len(ops) != 1 or not ops <= {"eq", "in", "present"}:
        raise ValueError(f"{owner}: condition must have exactly one of 'eq', 'in', or 'present', got {sorted(ops)}")
    op = next(iter(ops))
    key = _resolve_field_key(field) if is_result else field
    if key not in field_types:
        raise ValueError(f"{owner}: unknown {'output' if is_result else 'input'} field {field!r} (resolved {key!r})")
    kind, allowed = field_types[key]
    val = cond[op]
    if op == "present":
        if not isinstance(val, bool):
            raise ValueError(f"{owner}.present: must be a boolean")
        return
    values = [val] if op == "eq" else val
    if op == "in" and (not isinstance(values, list) or not values):
        raise ValueError(f"{owner}.in: must be a non-empty list")
    for item in values:
        if kind == "bool":
            if not isinstance(item, bool):
                raise ValueError(f"{owner}: boolean field {field!r} requires bool value, got {item!r}")
        elif kind == "enum":
            if item not in allowed:
                raise ValueError(f"{owner}: invalid value {item!r} for enum field {field!r} (valid: {sorted(str(x) for x in allowed)})")
        else:
            if not isinstance(item, (str, int, bool)):
                raise ValueError(f"{owner}: unsupported scalar {item!r} for field {field!r}")


def _validate_override_block(
    owner: str,
    block: dict,
    schema: dict[str, object] | None,
    *,
    standalone_variant: bool = False,
) -> None:
    # A complete standalone decision can suppress the raw yes/no rows it explains.
    template_only = standalone_variant and "template" in block and block.get("fields") == []
    if "fields" in block and not template_only:
        _validate_field_list(f"{owner}.fields", block["fields"])
        if schema is not None:
            for fld in block["fields"]:
                key = _resolve_field_key(fld)
                if key not in schema["all_keys"]:
                    raise ValueError(f"{owner}.fields: field {fld!r} (resolved {key!r}) not in output type")
    if "limit" in block:
        lim = block["limit"]
        if not isinstance(lim, int) or isinstance(lim, bool) or lim < 1:
            raise ValueError(f"{owner}.limit: must be a positive integer, got {lim!r}")
    if "flatten" in block and not isinstance(block["flatten"], bool):
        raise ValueError(f"{owner}.flatten: must be a boolean")
    if "exclude_values" in block:
        excl = block["exclude_values"]
        if not isinstance(excl, list) or not excl:
            raise ValueError(f"{owner}.exclude_values: must be a non-empty list")
        seen: set[str] = set()
        for tag in excl:
            if not isinstance(tag, str) or not tag.strip():
                raise ValueError(f"{owner}.exclude_values: invalid tag {tag!r}")
            if tag in seen:
                raise ValueError(f"{owner}.exclude_values: duplicate tag {tag!r}")
            seen.add(tag)
            if schema is not None and tag not in schema["all_enum_tags"]:
                raise ValueError(f"{owner}.exclude_values: tag {tag!r} not in output enum tags")
    if "template" in block:
        tpl = _validate_bilingual_text(f"{owner}.template", block["template"])
        for lang in ("en", "ro"):
            placeholders = _template_placeholders(f"{owner}.template.{lang}", tpl[lang])
            if schema is not None:
                for ph in placeholders:
                    if ph not in schema["all_keys"]:
                        raise ValueError(f"{owner}.template.{lang}: unknown output placeholder {{{ph}}}")
    if "caveats" in block:
        cavs = block["caveats"]
        if not isinstance(cavs, list) or not cavs:
            raise ValueError(f"{owner}.caveats: must be a non-empty list")
        for idx, cav in enumerate(cavs):
            _validate_bilingual_text(f"{owner}.caveats[{idx}]", cav)
    if "sources" in block:
        srcs = block["sources"]
        if not isinstance(srcs, list) or not srcs:
            raise ValueError(f"{owner}.sources: must be a non-empty list")
        for idx, pair in enumerate(srcs):
            _check_source_pair(f"{owner}.sources[{idx}]", pair)


def _normalize_variant_conds(variant: dict) -> dict[tuple[str, str], tuple[str, object]]:
    conds: dict[tuple[str, str], tuple[str, object]] = {}
    for ck in ("when", "when_input"):
        if ck not in variant:
            continue
        raw = variant[ck]
        items = raw if isinstance(raw, list) else [raw]
        for cond in items:
            key = (ck, cond["field"])
            if "eq" in cond:
                conds[key] = ("vals", frozenset({cond["eq"]}))
            elif "in" in cond:
                conds[key] = ("vals", frozenset(cond["in"]))
            elif "present" in cond:
                conds[key] = ("present", cond["present"])
    return conds


def _cond_implies(specific: dict[tuple[str, str], tuple[str, object]], general: dict[tuple[str, str], tuple[str, object]]) -> bool:
    for key, (op_g, val_g) in general.items():
        if key not in specific:
            return False
        op_s, val_s = specific[key]
        if op_g == "vals":
            if op_s != "vals" or not val_s <= val_g:
                return False
        elif op_g == "present":
            if op_s == "present":
                if val_s != val_g:
                    return False
            elif op_s == "vals":
                if val_g is not True:
                    return False
    return True


def _check_variant_shadowing(
    owner: str,
    variants: list[dict],
    override_keys: frozenset[str],
    output_types: dict[str, tuple[str, set[object] | None]] | None,
    input_types: dict[str, tuple[str, set[object] | None]] | None,
) -> None:
    norm = [_normalize_variant_conds(v) for v in variants]
    ovs = [set(v) & override_keys for v in variants]
    for i in range(len(variants)):
        for j in range(i + 1, len(variants)):
            overlap = ovs[i] & ovs[j]
            if overlap and _cond_implies(norm[j], norm[i]):
                raise ValueError(
                    f"{owner}[{i}] shadows {owner}[{j}] on overlapping keys {sorted(overlap)}"
                )
    # Also reject exhaustive single-field domain coverage before a later variant setting any overlapping key.
    for key in sorted(override_keys):
        covered: dict[tuple[str, str], set[object]] = {}
        for idx, (conds, ov) in enumerate(zip(norm, ovs)):
            if key not in ov:
                continue
            for field_ref, seen_vals in covered.items():
                ck, fname = field_ref
                ftypes = output_types if ck == "when" else input_types
                if ftypes is None:
                    continue
                resolved = _resolve_field_key(fname) if ck == "when" else fname
                kind, allowed = ftypes.get(resolved, ("other", None))
                domain = {True, False} if kind == "bool" else (allowed if kind == "enum" else None)
                if domain is not None and domain <= seen_vals:
                    raise ValueError(
                        f"{owner}[{idx}] is shadowed on {key!r} by exhaustive earlier variants on {ck}.{fname}"
                    )
            if len(conds) == 1:
                field_ref, (op, val) = next(iter(conds.items()))
                if op == "vals":
                    covered.setdefault(field_ref, set()).update(val)


def _match_condition_block(conds_obj: object, mapping: dict[str, object], *, is_result: bool) -> bool:
    conds = conds_obj if isinstance(conds_obj, list) else [conds_obj]
    for cond in conds:
        key = _resolve_field_key(cond["field"]) if is_result else cond["field"]
        val = mapping.get(key)
        if "present" in cond:
            if (val is not None) != cond["present"]:
                return False
        elif "eq" in cond:
            if val != cond["eq"]:
                return False
        elif "in" in cond:
            if val not in cond["in"]:
                return False
    return True


def resolve_summary_spec(
    spec: dict,
    structured_result: dict[str, object],
    canonical_input: dict[str, object] | None = None,
) -> dict:
    """Resolve a summary spec using per-override-key first-match for variants and independent source_variants."""
    inputs_map = canonical_input or {}
    resolved = {
        k: v
        for k, v in spec.items()
        if k not in ("variants", "source_variants")
    }
    set_keys: set[str] = set()
    for variant in spec.get("variants", ()):
        if "when" in variant and not _match_condition_block(variant["when"], structured_result, is_result=True):
            continue
        if "when_input" in variant and not _match_condition_block(variant["when_input"], inputs_map, is_result=False):
            continue
        for ov_key in VARIANT_OVERRIDE_KEYS:
            if ov_key in variant and ov_key not in set_keys:
                resolved[ov_key] = variant[ov_key]
                set_keys.add(ov_key)
    for src_variant in spec.get("source_variants", ()):
        if "when" in src_variant and not _match_condition_block(src_variant["when"], structured_result, is_result=True):
            continue
        if "when_input" in src_variant and not _match_condition_block(src_variant["when_input"], inputs_map, is_result=False):
            continue
        resolved["sources"] = src_variant["sources"]
        break
    return resolved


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
        schema = _output_schema_info(calc_id) if check_output_schema else None
        _validate_override_block(calc_id, spec, schema)
        if "question_text" in spec:
            _validate_bilingual_text(f"{calc_id}.question_text", spec["question_text"])
        if "standalone_answer" in spec and not isinstance(spec["standalone_answer"], bool):
            raise ValueError(f"{calc_id}.standalone_answer: must be a boolean")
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
        if schema is not None:
            all_keys = schema["all_keys"]
            tagged = schema["tagged"]
            ctor_keys = schema["ctor_keys"]
            struct_status_values = schema["struct_status_values"]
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
        input_types = None
        if "source_variants" in spec:
            src_variants = spec["source_variants"]
            if not isinstance(src_variants, list) or not src_variants:
                raise ValueError(f"{calc_id}.source_variants: must be a non-empty list")
            for idx, sv in enumerate(src_variants):
                sv_owner = f"{calc_id}.source_variants[{idx}]"
                if not isinstance(sv, dict):
                    raise ValueError(f"{sv_owner}: must be a JSON object")
                sv_extra = set(sv) - ALLOWED_SOURCE_VARIANT_KEYS
                if sv_extra:
                    raise ValueError(f"{sv_owner}: unexpected keys {sorted(sv_extra)}")
                if "when" not in sv and "when_input" not in sv:
                    raise ValueError(f"{sv_owner}: must specify 'when' and/or 'when_input'")
                if "sources" not in sv:
                    raise ValueError(f"{sv_owner}: must specify 'sources'")
                if schema is not None:
                    if "when" in sv:
                        conds = sv["when"] if isinstance(sv["when"], list) else [sv["when"]]
                        if not conds:
                            raise ValueError(f"{sv_owner}.when: must not be empty")
                        for c_idx, cond in enumerate(conds):
                            _validate_condition(f"{sv_owner}.when[{c_idx}]", cond, schema["field_types"], is_result=True)
                    if "when_input" in sv:
                        if input_types is None:
                            input_types = _input_field_types(model_for(calc_id))
                        conds = sv["when_input"] if isinstance(sv["when_input"], list) else [sv["when_input"]]
                        if not conds:
                            raise ValueError(f"{sv_owner}.when_input: must not be empty")
                        for c_idx, cond in enumerate(conds):
                            _validate_condition(f"{sv_owner}.when_input[{c_idx}]", cond, input_types, is_result=False)
                _validate_override_block(sv_owner, sv, schema)
            _check_variant_shadowing(
                f"{calc_id}.source_variants",
                src_variants,
                frozenset({"sources"}),
                schema["field_types"] if schema is not None else None,
                input_types,
            )
        if "variants" in spec:
            variants = spec["variants"]
            if not isinstance(variants, list) or not variants:
                raise ValueError(f"{calc_id}.variants: must be a non-empty list")
            for idx, variant in enumerate(variants):
                v_owner = f"{calc_id}.variants[{idx}]"
                if not isinstance(variant, dict):
                    raise ValueError(f"{v_owner}: must be a JSON object")
                v_extra = set(variant) - ALLOWED_VARIANT_KEYS
                if v_extra:
                    raise ValueError(f"{v_owner}: unexpected keys {sorted(v_extra)}")
                if "when" not in variant and "when_input" not in variant:
                    raise ValueError(f"{v_owner}: must specify 'when' and/or 'when_input'")
                if not (set(variant) & VARIANT_OVERRIDE_KEYS):
                    raise ValueError(f"{v_owner}: must specify at least one override key")
                if schema is not None:
                    if "when" in variant:
                        conds = variant["when"] if isinstance(variant["when"], list) else [variant["when"]]
                        if not conds:
                            raise ValueError(f"{v_owner}.when: must not be empty")
                        for c_idx, cond in enumerate(conds):
                            _validate_condition(f"{v_owner}.when[{c_idx}]", cond, schema["field_types"], is_result=True)
                    if "when_input" in variant:
                        if input_types is None:
                            input_types = _input_field_types(model_for(calc_id))
                        conds = variant["when_input"] if isinstance(variant["when_input"], list) else [variant["when_input"]]
                        if not conds:
                            raise ValueError(f"{v_owner}.when_input: must not be empty")
                        for c_idx, cond in enumerate(conds):
                            _validate_condition(f"{v_owner}.when_input[{c_idx}]", cond, input_types, is_result=False)
                _validate_override_block(v_owner, variant, schema, standalone_variant=spec.get("standalone_answer", False))
            _check_variant_shadowing(
                f"{calc_id}.variants",
                variants,
                VARIANT_OVERRIDE_KEYS,
                schema["field_types"] if schema is not None else None,
                input_types,
            )
    return data


class SummariesTests(unittest.TestCase):
    def test_half_minimum_exclusion_opens_the_official_note_only_for_the_covered_sectors(self) -> None:
        rule = "og2_early_payment_and_appeal"
        spec = json.loads(SUMMARIES_PATH.read_text(encoding="utf-8"))[rule]
        base = json.loads(SUMMARIES_PATH.with_name("sources.json").read_text(encoding="utf-8"))[rule]
        for sector in ("cpf", "fiscal_code", "cash_law70", "amef_oug28", "accounting_law82", "e_transport_oug41", "other_excluded_lviii"):
            resolved = resolve_summary_spec(spec, {}, {"facts_sector": sector})
            self.assertEqual(resolved["sources"], [*base, ["legea_70_2015", "overview"]], sector)
            for language in ("en", "ro"):
                self.assertIn("LVIII", resolved["caveats"][0][language], sector)
        for sector in ("general_other", "urbanism_permitted_art28_1_1", "unauthorized_or_nonconforming_works"):
            resolved = resolve_summary_spec(spec, {}, {"facts_sector": sector})
            self.assertNotIn("sources", resolved, sector)
            self.assertNotIn("caveats", resolved, sector)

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
        with self.assertRaisesRegex(ValueError, "standalone_answer"):
            validate_summaries(
                json.dumps({sample_id: {"fields": ["status"], "standalone_answer": "false"}}),
                NAMES,
                check_output_schema=False,
            )
        with self.assertRaisesRegex(ValueError, "by_status"):
            validate_summaries(
                f'{{"{sample_id}": {{"fields": ["status"], "by_status": {{}}}}}}',
                NAMES,
                check_output_schema=False,
            )
        with self.assertRaisesRegex(ValueError, "positive integer"):
            validate_summaries(
                f'{{"{sample_id}": {{"fields": ["status"], "limit": 0}}}}',
                NAMES,
                check_output_schema=False,
            )
        with self.assertRaisesRegex(ValueError, "em dash"):
            validate_summaries(
                json.dumps({
                    sample_id: {
                        "fields": ["status"],
                        "caveats": [{"en": "Note \u2014 bad", "ro": "Notă"}],
                    }
                }),
                NAMES,
                check_output_schema=False,
            )

    def test_empty_variant_fields_require_a_standalone_template(self) -> None:
        sample_id = next(iter(NAMES))
        variant = {"when": {"field": "status", "eq": True}, "fields": []}
        spec = {"fields": ["status"], "variants": [variant], "standalone_answer": True}
        with self.assertRaisesRegex(ValueError, "non-empty list"):
            validate_summaries(json.dumps({sample_id: spec}), NAMES, check_output_schema=False)
        variant["template"] = {"en": "Allowed.", "ro": "Permis."}
        validate_summaries(json.dumps({sample_id: spec}), NAMES, check_output_schema=False)
        spec["standalone_answer"] = False
        with self.assertRaisesRegex(ValueError, "non-empty list"):
            validate_summaries(json.dumps({sample_id: spec}), NAMES, check_output_schema=False)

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

    def test_rejects_invalid_variants_placeholders_exclude_values_and_sources(self) -> None:
        with self.assertRaisesRegex(ValueError, "unknown output placeholder"):
            validate_summaries(
                json.dumps({
                    "art58_and59_taxpayer_and_residence_scope": {
                        "fields": ["tax_scope"],
                        "template": {"en": "Scope {answer_nonexistent}", "ro": "Regim {answer_tax_scope}"},
                    }
                }),
                NAMES,
                check_output_schema=True,
            )
        with self.assertRaisesRegex(ValueError, "not in output enum tags"):
            validate_summaries(
                json.dumps({
                    "art58_and59_taxpayer_and_residence_scope": {
                        "fields": ["tax_scope"],
                        "exclude_values": ["nonexistent_tag"],
                    }
                }),
                NAMES,
                check_output_schema=True,
            )
        with self.assertRaisesRegex(ValueError, "invalid value 'bogus' for enum field 'tax_scope'"):
            validate_summaries(
                json.dumps({
                    "art58_and59_taxpayer_and_residence_scope": {
                        "fields": ["tax_scope"],
                        "variants": [{"when": {"field": "tax_scope", "eq": "bogus"}, "limit": 2}],
                    }
                }),
                NAMES,
                check_output_schema=True,
            )
        with self.assertRaisesRegex(ValueError, "invalid value 'bogus_ctx' for enum field 'f_context'"):
            validate_summaries(
                json.dumps({
                    "art68_attire": {
                        "fields": ["decision", "duty"],
                        "variants": [{"when_input": {"field": "f_context", "eq": "bogus_ctx"}, "limit": 2}],
                    }
                }),
                NAMES,
                check_output_schema=True,
            )
        with self.assertRaisesRegex(ValueError, "unknown fiscal_code designation"):
            validate_summaries(
                json.dumps({
                    "art68_attire": {
                        "fields": ["decision", "duty"],
                        "sources": [["fiscal_code", "99999"]],
                    }
                }),
                NAMES,
                check_output_schema=True,
            )

    def test_rejects_shadowed_variants_and_preserves_art68_and_art499_semantics(self) -> None:
        # Superset selector before a more specific variant setting overlapping keys must fail.
        with self.assertRaisesRegex(ValueError, "shadows"):
            validate_summaries(
                json.dumps({
                    "art499_early_payment_bonus": {
                        "fields": ["outcome"],
                        "variants": [
                            {
                                "when": {"field": "outcome", "eq": "determinate"},
                                "template": {"en": "General", "ro": "General"},
                            },
                            {
                                "when": [
                                    {"field": "outcome", "eq": "determinate"},
                                    {"field": "outcome_determinate_status", "eq": "qualified_standard_art499_4_1"},
                                ],
                                "template": {"en": "Specific", "ro": "Specific"},
                            },
                        ],
                    }
                }),
                NAMES,
                check_output_schema=True,
            )
        # Exhaustive enum coverage before a later variant setting the same key must fail.
        with self.assertRaisesRegex(ValueError, "shadowed on 'fields'"):
            validate_summaries(
                json.dumps({
                    "art68_attire": {
                        "fields": ["decision", "duty"],
                        "variants": [
                            {"when_input": {"field": "f_context", "eq": "notary"}, "fields": ["decision"]},
                            {
                                "when_input": {
                                    "field": "f_context",
                                    "in": [
                                        "lawyer_before_court",
                                        "lawyer_delegated_representation",
                                        "lawyer_outside_without_exception",
                                        "lawyer_other",
                                    ],
                                },
                                "fields": ["decision"],
                            },
                            {"when_input": {"field": "f_context", "eq": "other_or_unknown"}, "fields": ["decision"]},
                            {
                                "when": {"field": "amount_status", "eq": "determined"},
                                "fields": ["decision", "deductible_lei"],
                            },
                        ],
                    }
                }),
                NAMES,
                check_output_schema=True,
            )

        data = json.loads(SUMMARIES_PATH.read_text(encoding="utf-8"))
        # Art. 68 attire: every context keeps narrowed sources AND amount/decision variants.
        art68 = data["art68_attire"]
        expected_sources = {
            "notary": [["fiscal_code", "68"], ["hg_norme", "Titlul IV | pct. 7"], ["legea_36_1995", "72"]],
            "lawyer_before_court": [["fiscal_code", "68"], ["hg_norme", "Titlul IV | pct. 7"], ["legea_51_1995", "46"]],
            "lawyer_delegated_representation": [["fiscal_code", "68"], ["hg_norme", "Titlul IV | pct. 7"], ["legea_51_1995", "46"]],
            "lawyer_outside_without_exception": [["fiscal_code", "68"], ["hg_norme", "Titlul IV | pct. 7"], ["legea_51_1995", "46"]],
            "lawyer_other": [["fiscal_code", "68"], ["hg_norme", "Titlul IV | pct. 7"], ["legea_51_1995", "46"]],
            "other_or_unknown": [["fiscal_code", "68"], ["hg_norme", "Titlul IV | pct. 7"]],
        }
        for ctx, srcs in expected_sources.items():
            det = resolve_summary_spec(
                art68,
                {"answer_amount_status": "determined", "answer_decision": "full_expense"},
                {"f_context": ctx},
            )
            self.assertEqual(det["sources"], srcs, ctx)
            self.assertIn("deductible_lei", det["fields"], ctx)
            self.assertIn("{answer_deductible_lei}", det["template"]["en"], ctx)
            self.assertIn("exclusive business use", det["caveats"][0]["en"], ctx)

            conf = resolve_summary_spec(
                art68,
                {"answer_amount_status": "conflicting_share", "answer_decision": "full_expense"},
                {"f_context": ctx},
            )
            self.assertEqual(conf["sources"], srcs, ctx)
            self.assertEqual(conf["fields"], ["amount_status", "duty"], ctx)
            self.assertEqual(conf["template"]["en"], "{answer_amount_status}.", ctx)
            self.assertIn("No deductible amount has been established", conf["caveats"][0]["en"], ctx)

        # Art. 499 early payment bonus: preserves pre-observation trigger and applicable deadlines.
        art499 = data["art499_early_payment_bonus"]
        lit_pre = resolve_summary_spec(
            art499,
            {
                "answer_outcome": "determinate",
                "answer_outcome_determinate_status": "qualified_under_literal_pre_observation_reading",
                "answer_pre_observation_trigger": "payment_before_observation",
                "answer_declaration_effective_cutoff_date": "2026-05-25",
                "answer_voluntary_payment_effective_cutoff_date": "2026-05-25",
            },
        )
        self.assertIn("{answer_pre_observation_trigger}", lit_pre["template"]["en"])
        self.assertIn("{answer_declaration_effective_cutoff_date}", lit_pre["template"]["en"])
        self.assertIn("{answer_voluntary_payment_effective_cutoff_date}", lit_pre["template"]["en"])

        strict_pre = resolve_summary_spec(
            art499,
            {
                "answer_outcome": "determinate",
                "answer_outcome_determinate_status": "denied_pre_observation_under_strict_reading",
                "answer_pre_observation_trigger": "declaration_before_observation",
            },
        )
        self.assertIn("{answer_pre_observation_trigger}", strict_pre["template"]["en"])
        self.assertIn("{answer_outcome_determinate_status}", strict_pre["template"]["en"])
        self.assertNotIn("{answer_declaration_effective_cutoff_date}", strict_pre["template"]["en"])


if __name__ == "__main__":
    unittest.main()
