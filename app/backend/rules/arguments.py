# ABOUTME: Builds a closed input contract for a selected fiscal calculation from its compiled Lean signature.
# ABOUTME: Only the active constructor's fields enter a proposal, with exact conversions and visible defaults.
from __future__ import annotations

import json
import re
from datetime import date
from decimal import Decimal
from fractions import Fraction
from functools import cache
from typing import Annotated, Literal

from pydantic import (
    Field,
    PlainValidator,
    StrictBool,
    StrictInt,
    TypeAdapter,
    ValidationError,
    create_model,
    model_validator,
)

from app.backend.schema_common import (
    Calendar,
    FactInput,
    StrictModel,
    _safe_pos_decimal,
    fact_conflict,
    fact_missing,
)
from .contract import (
    BANI,
    BNR,
    DATES,
    DAY,
    HERE,
    MEMBER,
    ENTITY,
    NAMES,
    RATIO,
    RULES,
    CURRENCIES,
    ISO_FIELDS,
    SCALE,
    TERMS,
    VERDICT,
    WORK_CALENDAR,
    Position,
    choices,
    inputs,
    parts,
    public_enum_tag,
    to_snake_case,
)

_ALL_DEFAULTS = json.loads((HERE / "defaults.json").read_text())
DEFAULTS = {k: v for k, v in _ALL_DEFAULTS.items() if k in TERMS}
RULE_DEFAULTS = {k: v for k, v in _ALL_DEFAULTS.items() if k not in TERMS}
RESERVED_SELECTORS = frozenset({"rule"})
# Only a portfolio needs distinct country and income groups. Single-credit group defaults
# live in defaults.json scoped strictly to evalArt131ForeignRelief; this view keeps callers working.
SINGLE_CREDIT_GROUPS = {
    "f_country_id": RULE_DEFAULTS["RoFiscal.Articles.PitSscResidual.evalArt131ForeignRelief.f.countryId"],
    "f_income_kind_id": RULE_DEFAULTS["RoFiscal.Articles.PitSscResidual.evalArt131ForeignRelief.f.incomeKindId"],
}


def _raw_default(field: Position):
    if field.scoped_ref and field.scoped_ref in RULE_DEFAULTS:
        return RULE_DEFAULTS[field.scoped_ref]
    return DEFAULTS.get(field.ref)
COUNTRY = Annotated[str, Field(pattern=r"^[A-Z]{2}$")]
SHA256_OR_EMPTY = Annotated[str, Field(pattern=r"^(?:[0-9a-f]{64})?$")]
TEXT_STRING = Annotated[str, Field(min_length=1, max_length=256)]
COUNTRY_STRING_FIELDS = frozenset({
    "iso2",
    "partnerIso2",
    "isoCode",
    "consumptionMs",
    "consumptionMemberState",
    "serviceMemberState",
    "otherMemberState",
    "payeeLocatorCountry",
    "payeeProviderCountry",
    "payerLocatorCountry",
    "payerProviderCountry",
})
MONTH = "RoFiscal.OtherActs.Compliance.CivilMonth"
CALENDAR = "RoFiscal.Procedure.ProcSanctions.roWorkCal2025_2032"
_RAT_FRACTION_RE = re.compile(r"^[+-]?\d+/[1-9]\d*$")


def _check_rat_fraction(v: str, lower: int) -> str:
    if len(v) > 128 or not _RAT_FRACTION_RE.fullmatch(v):
        raise ValueError("Expected an exact rational fraction 'numerator/denominator'.")
    q = Fraction(v)
    if q < lower or q > 10**13:
        raise ValueError(f"Rational value must be between {lower} and {10**13}.")
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


@cache
def _rat_scalar(lower: int, places: int):
    dec = TypeAdapter(
        Annotated[
            Decimal,
            Field(ge=lower, le=10**13, decimal_places=places, allow_inf_nan=False),
        ]
    )

    def _validate(v):
        if isinstance(v, str):
            s = v.strip()
            if "/" in s:
                return _check_rat_fraction(s, lower)
        try:
            return dec.validate_python(v)
        except ValidationError as exc:
            raise ValueError(exc.errors()[0]["msg"]) from None

    return Annotated[
        Decimal | str,
        PlainValidator(_validate, json_schema_input_type=Decimal),
    ]


HOLIDAYS = "RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan"
FIXED_ARGUMENTS = {}
for name, signature in RULES.items():
    for param, term in signature.get("defaults", {}).items():
        ref = name + "." + param
        if term == HOLIDAYS:
            FIXED_ARGUMENTS[ref] = term

# A single fact supplies both tests. The tax point and the supply date can differ.
REPEATED = {
    "evalPersonLiable_f_domesticRC_" + name: (
        "evalPersonLiable_f_" + name,
        "f_" + to_snake_case(name),
    )
    for name in (
        "placeInRomania",
        "isTaxableOp",
        "supplierRegisteredArt316",
        "buyerRegisteredArt316",
    )
}
REPEATED["evalTitleVIRouted_s_beneficiary"] = (
    "evalTitleVIRouted_f_beneficiaryKind",
    "f_beneficiary_kind",
)


class RuleSelection(FactInput):
    rule: Literal[tuple(NAMES)]


def _scalar(f: Position):
    """The input type of a scalar position, marked with the calendar unit its Lean type or its declared unit names."""
    scalar = _value_type(f)
    calendar = Calendar.MONTH if f.ty == MONTH else Calendar.YEAR if f.ty in ("Nat", "Int") and f.unit == "year" else None
    return Annotated[scalar, calendar] if calendar and scalar is not None else scalar


def _value_type(f: Position):
    ty = f.ty
    if f.path in {
        "evalArt332PreAccessionBuildingSaleAdjustment_f_postModernizationBuildingExclLandValueBani",
        "evalArt332PreAccessionImmovableLettingAdjustment_f_postModernizationPropertyExclLandValueBani",
    }:
        return Annotated[Decimal, Field(gt=0, le=10**13, decimal_places=2, allow_inf_nan=False)]
    # A paid dividend can move D207 back to the year of distribution.
    # D100 uses either the month after payment or the start of the next fiscal year.
    if f.path in {
        "evalTitleVIRouted_f_paymentDate",
        "evalTitleVIRouted_f_dividendTiming_distributionDay",
    }:
        return Annotated[date, Field(le=date(2031, 12, 31))]
    if f.path == "evalAnnualD207Disclosure_incomeYear":
        return Annotated[int, Field(ge=2024, le=2031)]
    if f.path == "evalUnpaidDividendYearEnd_nextFiscalYearStart":
        return Annotated[date, Field(le=date(2032, 12, 31))]
    if f.path in {"evalDeliverySettlementVat_advDay", "evalRegularizationDelta_advDay"}:
        return Annotated[date, Field(ge=date(2025, 1, 1))]
    if f.path == "evalIncomeNormD212Verdict_ageReductionPct":
        return Annotated[StrictInt, Field(ge=0, le=100)]
    if f.path == "evalD212Bonus_annualIncomeTaxRoundedBani":
        return Annotated[Decimal, Field(ge=0, le=10**13, multiple_of=1)]
    if f.ref.startswith("RoFiscal.Articles.Art46s1_57_Micro.") and f.ref.rsplit(".", 1)[-1] in {
        "calendarYear",
        "fiscalYear",
        "assessedFiscalYear",
        "distributionYear",
    }:
        return Annotated[StrictInt, Field(ge=1, le=9999)]
    if f.ref.startswith("RoFiscal.Articles.Art311_315s6_SpecialVat.") and f.ref.rsplit(".", 1)[-1] in {
        "applicableYear",
        "settlementYear",
    }:
        return Annotated[StrictInt, Field(ge=1, le=9999)]
    if f.path in {"evalD212Bonus_filingDay", "isAnafBonus3PctEligibleOn_filingDay"}:
        return Annotated[date, Field(ge=date(2026, 1, 1))]
    raw_default = _raw_default(f)
    if (f.ty == BNR and raw_default is not None) or f.path in {
        "evalIncomeNormD212Verdict_minimumWage",
        "evalDividendCassBase_minimumWage",
    }:
        statutory_value = Decimal(str(raw_default))
        return Annotated[Decimal, Field(ge=statutory_value, le=statutory_value)]
    if f.ref in ISO_FIELDS:
        return Literal[tuple(CURRENCIES)]
    if ty == "Bool":
        return StrictBool
    if ty == "Char":
        return Annotated[str, Field(pattern=r"^[a-z]$")]
    if ty == "String":
        field_name = f.ref.rsplit(".", 1)[-1]
        if field_name in COUNTRY_STRING_FIELDS:
            return COUNTRY
        if field_name == "scheduleSha256":
            return SHA256_OR_EMPTY
        return TEXT_STRING
    if ty == DAY or ty.rsplit(".", 1)[-1] in DATES:
        if f.path.startswith("evalArt494Para12InformationOffence_"):
            # This evaluator accepts a Boolean callback. WorkCalendar itself enforces these bounds elsewhere.
            return Annotated[date, Field(ge=date(2025, 1, 1), le=date(2032, 12, 31))]
        return date
    if ty == MONTH:
        return Annotated[str, Field(pattern=r"^[1-9][0-9]{3}-(0[1-9]|1[0-2])$")]
    if f.ref == "RoFiscal.Articles.Art420_427.Art421ProductCategory.intermediateOrEthylAlcoholArt421_1_a.abvPercent":
        return Annotated[Decimal, Field(gt=0, le=100, decimal_places=8, allow_inf_nan=False)]
    if f.ref == "RoFiscal.Articles.Art420_427.Art421ProductCategory.intermediateOrEthylAlcoholArt421_1_a.containerLitres":
        return Annotated[Decimal, Field(gt=0, le=10**13, decimal_places=8, allow_inf_nan=False)]
    if ty in ("Nat", "Int", "Rat", ENTITY, MEMBER, BANI, BNR, RATIO):
        if f.unit == "hundredths":
            lower = Decimal("0.01") if f.ref.endswith(".hundredthsHl") else 0
            return Annotated[Decimal, Field(ge=lower, le=10**13, decimal_places=2)]
        signed = TERMS[f.ref][2].startswith("signed") or (
            ty in ("Int", BANI) and f.unit in ("plain", "year")
        )
        lower = -(10**13) if signed and ty != "Nat" else 0
        if f.ref.endswith(
            (
                ".HoldingLeg.shareDen",
                ".BnrFixing.units",
                ".EntityControlEdge.shareDen",
                ".HighValueBuilding.shareDen",
                ".partTimeEmploymentContract.fullNormHours",
            )
        ):
            lower = 1
        if ty == BNR:
            return Annotated[Decimal, Field(gt=0, le=50, decimal_places=4)]
        if ty == "Rat":
            places = {"currency": 2, "bani": 2, "cents": 2, "ron4": 4}.get(f.unit, 8)
            return _rat_scalar(lower, places)
        if ty == RATIO or f.unit in SCALE:
            places = {"currency": 2, "bani": 2, "cents": 2, "ron4": 4}.get(f.unit, 8)
            return Annotated[
                Decimal,
                Field(ge=lower, le=10**13, decimal_places=places, allow_inf_nan=False),
            ]
        return Annotated[StrictInt, Field(ge=lower, le=10**13)]
    return None


def _alternatives(f):
    # A separate verified treaty cap can name a basis, but cannot split that basis into further caps.
    return {
        ctor: args
        for ctor, args in choices(f.ty).items()
        if all(ty != f.ty for _, ty in args)
    }


def _simple_list_item(item):
    scalar = _scalar(item)
    if scalar is not None:
        return scalar
    variants = _alternatives(item)
    if variants and not any(variants.values()):
        return Literal[tuple(public_enum_tag(c) for c in variants)]
    return None


def _fields_with_context(f, *, optional_records: tuple[str, ...] = (), parent_label: str | None = None, variant: tuple[str, str] | None = None):
    if f.path in REPEATED or f.ref in FIXED_ARGUMENTS:
        return
    head = parts(f.ty)[0]
    if head in ("Proof", "Function", WORK_CALENDAR):
        return
    if head in ("Option", VERDICT):
        inner = f.inner()
        inner_head = parts(inner.ty)[0]
        next_opt = optional_records
        next_parent = parent_label
        if head == "Option" and inner_head not in ("Proof", "Function", WORK_CALENDAR, "Option", VERDICT, "List") and _scalar(inner) is None:
            next_opt = (*optional_records, f.label["en"])
            next_parent = f.label["en"]
        yield from _fields_with_context(inner, optional_records=next_opt, parent_label=next_parent, variant=variant)
        return
    if head == "List":
        item = f.inner()
        model = _simple_list_item(item)
        if model is None:
            model = create_model(
                f.path + "_item", __base__=StrictModel, **_schema_fields([item])
            )
        if f.path == "evalAnafMicroTaxQuarterlyScheduleRat_quarterlyBasesBani":
            yield f, Annotated[list[model], Field(min_length=4, max_length=4)], (optional_records, parent_label, variant)
            return
        required = f.path in {
            "evalArt84s1CompanyEur_payments",
            "evalWeightedPlatoForReleases_batches",
            "evalStandardLateCostForTranches_tranches",
            "evalInterestDueForTranches_tranches",
            "evalReverseChargeInvoice_lines",
        }
        yield (
            f,
            Annotated[
                list[model], Field(min_length=1 if required else 0)
            ],
            (optional_records, parent_label, variant),
        )
        return
    scalar = _scalar(f)
    if scalar is not None:
        yield f, scalar, (optional_records, parent_label, variant)
        return
    variants = _alternatives(f)
    if not variants:
        raise ValueError(f"No input adapter for {f.ty}")
    if len(variants) > 1:
        yield f, Literal[tuple(public_enum_tag(c) for c in variants)], (optional_records, parent_label, variant)
    rec_label = f.label["en"] if f.ref in TERMS else parent_label
    for ctor in variants:
        tag = public_enum_tag(ctor)
        next_variant = (f.key, tag) if len(variants) > 1 else variant
        for child in f.children(ctor):
            yield from _fields_with_context(child, optional_records=optional_records, parent_label=rec_label, variant=next_variant)


def _fields(f):
    for field, annotation, _ in _fields_with_context(f):
        yield field, annotation


@cache
def optional_booleans(rule):
    """Only optional yes/no evidence can be left open with a third button."""

    def walk(f):
        if f.ty == "Option[Bool]":
            yield f.inner().key
        elif parts(f.ty)[0] in ("Option", VERDICT):
            yield from walk(f.inner())
        elif _scalar(f) is None:
            for ctor in _alternatives(f):
                for child in f.children(ctor):
                    yield from walk(child)

    return frozenset(key for f in inputs(rule) for key in walk(f))


def _schema_fields(roots):
    collected = [item for root in roots for item in _fields_with_context(root)]
    label_counts: dict[str, int] = {}
    for field, _, _ in collected:
        lbl = field.label["en"]
        label_counts[lbl] = label_counts.get(lbl, 0) + 1
    fields = {}
    for field, annotation, (optional_records, parent_label, variant) in collected:
        desc = field.label["en"]
        desc_ro = field.label["ro"]
        if field.ty == MONTH:
            desc += " (YYYY-MM)"
            desc_ro += " (AAAA-LL)"
        if optional_records:
            rec_path = " > ".join(optional_records)
            desc = (
                f"[Optional record: {rec_path}. If absent, leave every field of this record null/omitted — "
                f"do not enter 0 or false.] {desc}"
            )
        elif label_counts[field.label["en"]] > 1:
            if parent_label and parent_label != field.label["en"]:
                desc = f"{parent_label} · {desc}"
            if variant is not None:
                desc = f"[Only when {variant[0]} = {variant[1]}] {desc}"
        raw_default = _raw_default(field)
        if raw_default is not None:
            value = json.dumps(raw_default)
            desc += f". Standard value if unstated is {value}."
            desc_ro += f". Valoarea implicită este {value}."
        if field.key in RESERVED_SELECTORS:
            raise ValueError(f"Input {field.key!r} collides with a reserved selector.")
        if field.key in fields:
            raise ValueError(f"Duplicate input {field.key}")
        fields[field.key] = (
            annotation | None,
            Field(
                default=None,
                description=desc,
                json_schema_extra={
                    "x-label-ro": field.label["ro"],
                    "x-description-ro": desc_ro,
                    **(
                        {"x-confirmation-default": raw_default}
                        if raw_default is not None
                        else {}
                    ),
                },
            ),
        )
    return fields


@cache
def _default(field):
    value = _raw_default(field)
    if value is not None and _scalar(field) is not None:
        return TypeAdapter(_scalar(field)).validate_python(value)
    return value


def _literal(field, value):
    ty = field.ty
    if field.ref in ISO_FIELDS:
        return str(CURRENCIES[value])
    if ty == "Bool":
        return "true" if value else "false"
    if ty == "Char":
        return repr(value)
    if ty == "String":
        return json.dumps(value)
    if ty == MONTH:
        year, month = map(int, value.split("-"))
        return f"⟨{year}, {month}, by decide⟩"
    if isinstance(value, date):
        y, m, d = value.year, value.month, value.day
        if ty == DAY:
            return f"(RoFiscal.Core.ymd {y} {m} {d})"
        if ty == "RoFiscal.OtherActs.Compliance.CivilDate":
            return f"⟨⟨{y}, {m}, by decide⟩, {d}, by decide⟩"
        proof = ", by decide" if len(choices(ty)[ty + ".mk"]) == 4 else ""
        return f"⟨{y}, {m}, {d}{proof}⟩"
    n = Fraction(value) * SCALE.get(field.unit, 1)
    if field.unit == "rate":
        n /= 100
    if ty == RATIO:
        return f"⟨{n.numerator}, {n.denominator}, by decide⟩"
    if ty == "Rat":
        return f"(({n.numerator} : Rat) / {n.denominator})"
    if n.denominator != 1:
        raise ValueError(f"Input is too precise for {field.key}")
    if ty == BNR:
        return f"⟨{n.numerator}, by decide⟩"
    return f"({n.numerator})"


def review_assumptions(params: dict, requested_output: str | None) -> dict:
    """Only for editable chat proposals. A ceiling uses a baseline with no payments or allocation."""
    rule = params["rule"]
    if rule == "art317_special_registration_and_scope":
        op = "supply_eu_b2b_service_art278_2"
        applicant = "a_"
        service = "op_" + op + "_"
        if params.get("op") != op or params.get(service + "is_taxable_person_applicant") is not True:
            return {}
        values = {applicant + "is_ro_non_taxable_legal_person": False, applicant + "already_requested_art317": False}
        if params.get(applicant + "has_business_seat_in_ro") is True:
            values.update({applicant + "applies_inbound_small_enterprise_art310_2": False,
                           applicant + "applies_farmer_scheme_art315_1": False,
                           applicant + "has_ro_fixed_establishment": False,
                           service + "supplied_from_ro_fixed_establishment": False})
        return values
    if requested_output != "ceiling":
        return {}
    if rule == "art76_fringe_order_and_cap" and not params.get("ordered_items"):
        return {"ordered_items": [], "receives_meal_vouchers": False,
                "receives_holiday_vouchers": False}
    if rule == "art76_travel_allowances":
        prefix = "f_"
        category = params.get(prefix + "category")
        values = {prefix + "allowance_paid_lei": "0", prefix + "transport_and_lodging_lei": "0",
                  prefix + "filing_regime": "domestic_employer_monthly_art80_1"}
        event = {
            "employee_delegation_art76_2k_6": "settlement_statement_approval",
            "employee_secondment_or_mobile_art76_2k_7": "payment",
            "director_or_manager_travel_art76_2m_7": "payment",
        }.get(category)
        if event:
            for part in ("year", "month"):
                if value := params.get(prefix + "travel_" + part):
                    values[prefix + "category_" + category + "_" + event + "_" + part] = value
        return values
    return {}


class Arguments:
    """Collect all missing facts together while constructing the closed evaluator application."""

    def __init__(self, values, missing, prefix="", rule=None):
        self.values = values
        self.missing = missing
        self.prefix = prefix
        self.rule = rule
        self.active = {}
        self.omitted = []
        self.matching_defaults = set()

    def _value(self, f):
        value = self.values.get(f.key)
        default = _default(f)
        if (f.ref == "RoFiscal.Articles.Art174.Art174IndependentFacts.sportsCassWithheldByPayersBani"
                and _safe_pos_decimal(self.values.get("f_sports_contract_gross_lei"))):
            default = None
        if value is None:
            value = default
        if default is not None and value == default:
            self.matching_defaults.add(self.prefix + f.key)
        if value is None:
            self.missing.append(self.prefix + f.key)
        self.active[f.key] = value
        return value

    def literal(self, f):
        if f.ref in FIXED_ARGUMENTS:
            return FIXED_ARGUMENTS[f.ref]
        if f.path in REPEATED:
            target_path, target_public_path = REPEATED[f.path]
            f = Position(f.ref, target_path, f.ty, target_public_path)
        head = parts(f.ty)[0]
        if head == "Proof":
            return "(by decide)"
        if head == WORK_CALENDAR:
            return CALENDAR
        if head == "Function":
            if (
                f.ref
                != "RoFiscal.Articles.TitleIX_Exemptions.evalArt494Para12InformationOffence.isWorkingDay"
            ):
                raise ValueError("Unsupported function argument")
            return "(fun d => !(RoFiscal.Procedure.CpfBridge.isNonWorkingDay d RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan))"
        if head == VERDICT:
            return f"(.value {self.literal(f.inner())})"
        if head == "Option":
            if not any(
                self.values.get(child.key) is not None
                for child, _ in _fields(f.inner())
            ):
                self.omitted.append((self.prefix, f.inner()))
                return "none"
            return f"(some {self.literal(f.inner())})"
        if head == "List":
            rows = self._value(f) or []
            item = f.inner()
            if _simple_list_item(item) is not None:
                values = [
                    Arguments({item.key: value}, self.missing, rule=self.rule).literal(item)
                    for value in rows
                ]
            else:
                values = []
                self.active[f.key] = []
                for i, row in enumerate(rows):
                    inner = Arguments(
                        dict(row), self.missing, f"{self.prefix}{f.key}[{i}].", rule=self.rule
                    )
                    values.append(inner.literal(item))
                    inner.reject_unused()
                    self.omitted.extend(inner.omitted)
                    self.matching_defaults.update(inner.matching_defaults)
                    self.active[f.key].append(row.model_copy(update=inner.active))
            return "[" + ", ".join(values) + "]"
        if _scalar(f) is not None:
            value = self._value(f)
            return "" if value is None else _literal(f, value)
        variants = _alternatives(f)
        if len(variants) == 1:
            ctor = next(iter(variants))
        else:
            raw_default = _raw_default(f)
            if self.values.get(f.key) is None and raw_default is not None:
                for option in variants:
                    if public_enum_tag(option) == raw_default:
                        continue
                    if any(
                        self.values.get(n.key) is not None
                        for c in f.children(option)
                        for n, _ in _fields(c)
                    ):
                        self.missing.append(self.prefix + f.key)
                        return ""
            tag = self._value(f)
            if tag is None:
                return ""
            ctor = next(c for c in variants if public_enum_tag(c) == tag)
        args = [self.literal(child) for child in f.children(ctor)]
        if (
            f.ty
            in {
                "RoFiscal.Articles.TitleIIs1_Xs1.HighValueBuilding",
                "RoFiscal.Articles.TitleVI.HoldingLeg",
                "RoFiscal.Articles.TitleII_III.EntityControlEdge",
            }
            and not self.missing
        ):
            if self.active[f.public_path + "_share_num"] > self.active[f.public_path + "_share_den"]:
                raise fact_conflict(
                    "The ownership share cannot exceed 100%.",
                    "Cota de proprietate nu poate depăși 100%.",
                )

        return "(" + " ".join([ctor, *args]) + ")"

    def reject_unused(self):
        unused = [
            k for k, v in self.values.items() if v is not None and k not in self.active
        ]
        if unused and not self.missing:
            from app.backend.field_text import name_label

            labels = [name_label(self.prefix + key, rule=self.rule) for key in unused]
            raise fact_conflict(
                "Check these facts against the selected option. "
                + ", ".join(item["en"] for item in labels),
                "Verifică datele în raport cu opțiunea aleasă. "
                + ", ".join(item["ro"] for item in labels),
            )


class RuleArguments(FactInput):
    rule: str

    @model_validator(mode="after")
    def _bind(self):
        missing = []
        args = Arguments({k: v for k, v in self if k != "rule"}, missing, rule=self.rule)
        literals = [args.literal(f) for f in inputs(self.rule)]
        if missing:
            if (self.rule == "art317_special_registration_and_scope"
                    and args.active.get("op") == "supply_eu_b2b_service_art278_2"):
                # The business seat and registration status determine which establishment facts matter.
                profile = {"a_" + key for key in (
                    "actually_registered_under_art316", "obliged_to_register_under_art316",
                    "already_registered_under_art317", "has_business_seat_in_ro",
                )}
                missing = [key for key in missing if key in profile] or missing
            raise fact_missing(*dict.fromkeys(missing))
        args.reject_unused()
        if self.rule == "art424_marking_issuance_and_return":
            days = [
                args.active["f_" + key]
                for key in (
                    "complete_order_note_date",
                    "printer_order_receipt_date",
                    "printer_release_date",
                    "markings_acquisition_date",
                    "unused_markings_check_date",
                )
                if "f_" + key in args.active
            ]
            if days != sorted(days):
                raise fact_conflict(
                    "Enter filing, printer receipt, release, acquisition and stock check dates in chronological order for one lot.",
                    "Introdu in ordine cronologica datele depunerii, primirii la tipografie, eliberarii, achizitiei si verificarii aceluiasi lot.",
                )
        if self.rule in {"d212_bonus", "is_anaf_bonus3_pct_eligible_on"}:
            if args.active["income_year"] != 2025:
                raise fact_conflict(
                    "The D212 discount under Art. 8 of OUG 8/2026 covers income earned in 2025.",
                    "Bonificația D212 din art. 8 al OUG 8/2026 privește veniturile din 2025.",
                )
        if self.rule in {"delivery_settlement_vat", "regularization_delta"}:
            if args.active["adv_date"] > args.active["delivery_date"]:
                raise fact_conflict(
                    "The advance cannot follow delivery.",
                    "Data avansului nu poate fi după data livrării.",
                )
            if (
                self.rule == "delivery_settlement_vat"
                and self.adv_base_lei > self.total_base_lei
            ):
                raise fact_conflict(
                    "The advance exceeds the total price before VAT.",
                    "Avansul depășește prețul total fără TVA.",
                )
        if (
            self.rule == "dividend_cass_base"
            and self.withheld_lei is not None
            and self.withheld_lei > self.gross_lei
        ):
            raise fact_conflict(
                "Withheld tax exceeds the gross dividend.",
                "Impozitul reținut depășește dividendul brut.",
            )
        if self.rule in {
            "anaf_micro_rate",
            "anaf_micro_tax_rat",
            "anaf_micro_tax_quarterly_schedule_rat",
        }:
            if self.rule == "anaf_micro_tax_quarterly_schedule_rat":
                turnover = sum(self.quarterly_bases_lei)
            else:
                turnover = args.active["ytd_rev_lei"]
            if turnover > 250000 * args.active["rate"]:
                raise fact_conflict(
                    "Revenue exceeds the 2025 microenterprise ceiling. Check the transition to profit tax.",
                    "Veniturile depășesc plafonul micro din 2025. Verifică trecerea la impozit pe profit.",
                )
        if self.rule == "art111_transfer_tax_rate":
            first, last = (
                ("acq_date", "transfer_date")
                if self.a == "inter_vivos"
                else ("death_date", "finalization_date")
            )
            prefix = "a_" + self.a + "_"
            if args.active[prefix + first] > args.active[prefix + last]:
                raise fact_conflict(
                    "The transfer cannot precede acquisition or death.",
                    "Transferul nu poate preceda dobândirea sau decesul.",
                )
        self._omitted = tuple(args.omitted)
        self._matching_defaults = args.matching_defaults
        self._application = " ".join([NAMES[self.rule], *literals])
        for key, value in args.active.items():
            setattr(self, key, value)
        return self

    @property
    def omitted(self):
        return self._omitted

    @property
    def matching_defaults(self):
        return self._matching_defaults

    @property
    def application(self):
        return self._application


@cache
def model_for(rule: str):
    return create_model(
        rule,
        __base__=RuleArguments,
        rule=(Literal[rule], ...),
        **_schema_fields(inputs(rule)),
    )
