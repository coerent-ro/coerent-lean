# ABOUTME: Binds reviewed fiscal functions to the argument and result types exported by Lean.
# ABOUTME: Uses the same typed positions for bilingual fields, exact unit conversion and certificates.
from __future__ import annotations

import json
import re
from dataclasses import dataclass
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
_TYPES = json.loads((HERE / "types.json").read_text())
RULES = _TYPES["rules"]
CTORS = _TYPES["constructors"]
TERMS = json.loads((HERE / "terms.json").read_text())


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


NAMES = {public_rule_id(name.rsplit(".", 1)[1]): name for name in RULES}
if len(NAMES) != len(RULES):
    raise ValueError("Every chat calculation needs a unique selector.")
_RAW_MODULES = _TYPES.get("modules", {})
MODULES: dict[str, str] = {
    rule: _RAW_MODULES.get(name, ".".join(name.split(".")[:3]))
    for rule, name in NAMES.items()
}
RULE_SOURCES: dict[str, tuple[tuple[str, str], ...]] = {
    rule: tuple((source, designation) for source, designation in refs)
    for rule, refs in json.loads((HERE / "sources.json").read_text(encoding="utf-8")).items()
}
DEADLINE_SOURCES = (("cpf", "75"), ("cpc_134_2010", "181"), ("codul_muncii", "139"))
EXCISE_SOURCES = {
    rule: RULE_SOURCES[rule]
    for rule in (
        "arts335s1_and337_territories_and_ucc",
        "arts336_338_339_chargeable_event_and_chargeability",
        "arts341_and344_excise_payers_and_obligations",
        "art342s1_special_fuel_indexation",
        "art343_cigarette_wap_and_retail_pricing",
    )
}
CONSIGNEE_SOURCES = {
    rule: RULE_SOURCES[rule]
    for rule in (
        "art370_and371_consignee_scope_and_activity",
        "art372_consignee_authorization_conditions",
        "art373_and374_issuance_amendment_and_refusal",
        "art375_core_obligations_and_locations",
        "art375_high_risk_consignee_and_cessation",
        "art376_consignee_non_transferability",
        "art377_consignee_revocation_and_appeals",
    )
}
CONSIGNOR_SOURCES = {
    rule: RULE_SOURCES[rule]
    for rule in (
        "art378_and379_consignor_scope_and_activity",
        "art380_consignor_authorization_conditions",
        "art381_and382_consignor_issuance_amendment_and_refusal",
        "art383_consignor_obligations_and_reporting",
        "art384_consignor_non_transferability",
        "art385_consignor_revocation_and_appeals",
    )
}
EXPORTER_SOURCES = {
    rule: RULE_SOURCES[rule]
    for rule in (
        "art385s1_385s2_exporter_scope_and_activity",
        "art385s3_exporter_registration_conditions",
        "art385s4_385s5_exporter_issuance_amendment_and_refusal",
        "art385s6_exporter_obligations_and_reporting",
        "art385s7_exporter_non_transferability",
        "art385s8_exporter_revocation_and_appeals",
    )
}
VERDICT = "RoFiscal.Core.Verdict"
CERTIFIED_CONSIGNEE_RULES = frozenset(
    rule for rule, name in NAMES.items() if name.startswith("RoFiscal.Articles.Art414s2_414s10.")
)
DAY = "RoFiscal.Core.Day"
BANI = "RoFiscal.Core.Bani"
BNR = "RoFiscal.Core.BnrRate"
RATIO = "RoFiscal.Core.Rate"
ENTITY = "RoFiscal.Articles.TitleII_III.EntityId"
# ISO 4217 list one (SIX, 2026-09-17). Title VI computes hundredths of the payment unit even for JPY.
CURRENCIES = json.loads((HERE / "currencies.json").read_text())
ISO_FIELDS = {
    "RoFiscal.Articles.TitleVI.PaymentCurrency.FCY.isoCode",
    "RoFiscal.Articles.TitleVI.BnrFixing.currencyIso",
}
MEMBER = "RoFiscal.Procedure.ProcSanctions.MemberStateId"
WORK_CALENDAR = "RoFiscal.Procedure.ProcSanctions.WorkCalendar"
DATES = frozenset({"CivilDate", "CDate", "CalDate", "Date"})
UNITS = {
    "currency": "major",
    "lei": "lei",
    "bani": "lei",
    "eur": "eur",
    "cents": "eur",
    "rate": "pct",
    "percent": "pct",
    "date": "date",
    "year": "year",
}
_UNIT_TAILS = {
    "lei": ("_exact_bani", "_bani", "_lei", "_ron"),
    "eur": ("_cents", "_eur"),
    "pct": ("_pct", "_percent"),
    "date": ("_date", "_day"),
    "year": ("_year",),
    "major": ("_exact_minor", "_minor_units", "_minor", "_major"),
}
SCALE = {"hundredths": 100, "currency": 100, "bani": 100, "cents": 100, "ron4": 10000}


def normalize_field_key(base: str, suffix: str | None) -> str:
    if not suffix:
        return base
    for tail in _UNIT_TAILS.get(suffix, ()):
        if base.endswith(tail) and len(base) > len(tail):
            base = base[: -len(tail)]
            break
        if base == tail.lstrip("_"):
            return suffix
    if base == suffix or base.endswith("_" + suffix):
        return base
    return f"{base}_{suffix}"


def _unwrapped_type(ty: str) -> str:
    while parts(ty)[0] in ("List", "Option", VERDICT):
        ty = parts(ty)[1]
    return ty


EVIDENCE_LISTING_RULES = frozenset(
    rule for rule, name in NAMES.items() if name.startswith("RoFiscal.Articles.Art321s2_331.")
)


@cache
def parts(ty: str) -> tuple[str, ...]:
    """Type head and its direct arguments, including nested products and lists."""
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


def choices(ty: str) -> dict[str, list]:
    head, *args = parts(ty)
    if head == "Prod":
        return {"Prod.mk": [["first", args[0]], ["second", args[1]]]}
    if head == "Sum":
        return {"Sum.inl": [["left", args[0]]], "Sum.inr": [["right", args[1]]]}
    return CTORS.get(ty, {})


def title(rule: str) -> dict[str, str]:
    en, ro, _ = TERMS[NAMES[rule] + ".title"]
    return {"en": en, "ro": ro}


@dataclass(frozen=True)
class Position:
    ref: str
    path: str
    ty: str
    public_path: str = ""
    scoped_ref: str = ""

    @property
    def unit(self):
        if self.ty == BANI:
            return "bani"
        if self.ty == BNR:
            return "ron4"
        if self.ty == RATIO:
            return "rate"
        return TERMS[self.ref][2].removeprefix("signed_")

    @property
    def _key_suffix(self) -> str | None:
        inner = _unwrapped_type(self.ty)
        head = parts(inner)[0]
        if head == DAY or head.rsplit(".", 1)[-1] in DATES:
            return "date"
        if inner == BANI:
            return "lei"
        if inner == RATIO:
            return "pct"
        return UNITS.get(self.unit)

    @property
    def key(self):
        return normalize_field_key(self.public_path, self._key_suffix)

    @property
    def label(self):
        en, ro, _ = TERMS[self.ref]
        symbol = {"lei": "lei", "eur": "EUR", "pct": "%"}.get(UNITS.get(self.unit))
        suffix = f" ({symbol})" if symbol else ""
        return {"en": en + suffix, "ro": ro + suffix}

    def inner(self):
        return Position(self.ref, self.path, parts(self.ty)[1], self.public_path, self.scoped_ref)

    def children(self, ctor: str):
        parent, tag = ctor.rsplit(".", 1)
        owner = parent if tag == "mk" else ctor
        prefix = self.path if tag == "mk" else self.path + "_" + tag
        pub_prefix = (
            self.public_path
            if tag == "mk"
            else self.public_path + "_" + to_snake_case(tag)
        )
        scoped_prefix = (
            self.scoped_ref
            if tag == "mk"
            else (f"{self.scoped_ref}.{tag}" if self.scoped_ref else "")
        )
        for name, ty in choices(self.ty)[ctor]:
            ref = (
                self.ref
                if parent == "Sum"
                else (self.ref if parent == "Prod" else owner) + "." + name
            )
            yield Position(
                ref,
                prefix + "_" + name,
                ty,
                pub_prefix + "_" + to_snake_case(name),
                f"{scoped_prefix}.{name}" if scoped_prefix else "",
            )


def inputs(rule):
    name = NAMES[rule]
    lean_rule = name.rsplit(".", 1)[1]
    for key, ty in RULES[name]["args"]:
        ref = name + "." + key
        yield Position(ref, lean_rule + "_" + key, ty, to_snake_case(key), ref)


def output(rule):
    name = NAMES[rule]
    lean_rule = name.rsplit(".", 1)[1]
    return Position(name + ".answer", lean_rule + "_answer", RULES[name]["out"], "answer")


def options(field):
    if field.ref in ISO_FIELDS:
        return {code: {"en": code, "ro": code} for code in CURRENCIES}
    if field.ty.startswith("Prod["):
        return {}
    if (
        field.ty
        == "Sum[RoFiscal.Procedure.ProcSanctions.AmefOffence11,RoFiscal.Procedure.ProcSanctions.AmefMatrixSanction]"
    ):
        return {
            "inl": {
                "en": "Cash register offence",
                "ro": "Contravenție privind casa de marcat",
            },
            "inr": {
                "en": "Cash register sanction",
                "ro": "Sancțiune privind casa de marcat",
            },
        }
    if (
        field.ty
        == "Sum[RoFiscal.Procedure.ProcSanctions.ExciseMinor449,RoFiscal.Procedure.ProcSanctions.ExciseMajor449]"
    ):
        return {
            "inl": {"en": "Minor offence", "ro": "Contravenție minoră"},
            "inr": {"en": "Major offence", "ro": "Contravenție majoră"},
        }
    return {
        public_enum_tag(ctor): {"en": TERMS[ctor][0], "ro": TERMS[ctor][1]}
        for ctor in choices(field.ty)
        if ctor != field.ty + ".mk"
    }


def words(rule):
    """Expand only the data fields, leaving proof witnesses and internal calendars out of the editor."""

    def walk(f):
        head = parts(f.ty)[0]
        if head in ("Proof", "Function", WORK_CALENDAR):
            return
        if head in ("List", "Option", VERDICT):
            yield from walk(f.inner())
            return
        yield f
        if (
            head.rsplit(".", 1)[-1] in DATES
            or head in (RATIO, BNR)
            or head.endswith(".CivilMonth")
        ):
            return
        for ctor in choices(f.ty):
            for child in f.children(ctor):
                if child.ty != f.ty:
                    yield from walk(child)

    for position in (*inputs(rule), output(rule)):
        yield from walk(position)
