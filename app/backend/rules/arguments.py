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
)

DEFAULTS = json.loads((HERE / "defaults.json").read_text())
# Only a portfolio needs distinct country and income groups. Chat proposes one group
# for a single credit, leaving the public proof contract and portfolio keys intact.
SINGLE_CREDIT_GROUPS = {
    "evalArt131ForeignRelief_f_countryId": 1,
    "evalArt131ForeignRelief_f_incomeKindId": 1,
}
COUNTRY = Annotated[str, Field(pattern=r"^[A-Z]{2}$")]
MONTH = "RoFiscal.L2.Compliance2026_Gold.CivilMonth"
CALENDAR = "RoFiscal.L2.ProcSanctions_Gold.roWorkCal2025_2032"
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


HOLIDAYS = "RoFiscal.L3.CPFBridge.roHolidays2025_2032"
FIXED_ARGUMENTS = {}
for name, signature in RULES.items():
    for param, term in signature.get("defaults", {}).items():
        ref = name + "." + param
        if term == HOLIDAYS:
            FIXED_ARGUMENTS[ref] = term

# A single fact supplies both tests. The tax point and the supply date can differ.
REPEATED = {
    "evalPersonLiable_f_domesticRC_" + name: "evalPersonLiable_f_" + name
    for name in (
        "placeInRomania",
        "isTaxableOp",
        "supplierRegisteredArt316",
        "buyerRegisteredArt316",
    )
}
REPEATED["evalTitleVIRouted_s_beneficiary"] = "evalTitleVIRouted_f_beneficiaryKind"


class RuleSelection(FactInput):
    rule: Literal[tuple(NAMES)]


# These CPFBridge verdicts answer a day before coverage and a day past the holiday table in Lean.
CPF_BRIDGE_DATED_VERDICTS = {
    "nextWorkingDayVerdict",
    "prevWorkingDayVerdict",
    "interestDueVerdict",
    "latePenaltyDueVerdict",
    "standardLateCostVerdict",
    "nonDeclPenaltyDueVerdict",
    "d212InterestDueVerdict",
    "d212StandardLateCostVerdict",
}


def _scalar(f: Position):
    ty = f.ty
    if f.path in {
        "evalArt332PreAccessionBuildingSaleAdjustment_f_postModernizationBuildingExclLandValueBani",
        "evalArt332PreAccessionImmovableLettingAdjustment_f_postModernizationPropertyExclLandValueBani",
    }:
        return Annotated[Decimal, Field(gt=0, le=10**13, decimal_places=2, allow_inf_nan=False)]
    # These pure Day functions have no Verdict for a deadline outside the holiday table.
    # The change deadline starts at event + 31. The table ends on Friday, 31 December.
    if f.path == "repOfficeChangeDeadline_eventDate":
        return Annotated[date, Field(ge=date(2025, 1, 1), le=date(2032, 11, 30))]
    if f.path == "repOfficeAnnualDeadline_taxYear":
        return Annotated[int, Field(ge=2025, le=2032)]
    # A paid dividend can move D207 back to the year of distribution.
    # D100 uses either the month after payment or the start of the next fiscal year.
    if f.path in {
        "evalTitleVIRouted_f_paymentDate",
        "evalTitleVIRouted_f_dividendTiming_distributionDay",
    }:
        return Annotated[date, Field(le=date(2031, 12, 31))]
    if f.path == "evalAnnualD207Disclosure_incomeYear":
        return Annotated[int, Field(ge=2024, le=2031)]
    if f.path == "evalUnpaidDividendYearEnd_nextFYStart":
        return Annotated[date, Field(ge=date(2025, 1, 1), le=date(2032, 12, 31))]
    if f.path in {"deliverySettlementVat_advDay", "regularizationDelta_advDay"}:
        return Annotated[date, Field(ge=date(2025, 1, 1))]
    if f.path == "evalNormDeVenitD212Verdict_ageReductionPct":
        return Annotated[StrictInt, Field(ge=0, le=100)]
    if f.path == "evalD212Bonus_annualIncomeTaxRoundedBani":
        return Annotated[Decimal, Field(ge=0, le=10**13, multiple_of=1)]
    if (
        f.ty == DAY
        and f.ref.startswith("RoFiscal.L3.CPFBridge.")
        and f.path.split("_", 1)[0] not in CPF_BRIDGE_DATED_VERDICTS
    ):
        return Annotated[date, Field(ge=date(2025, 1, 1), le=date(2032, 12, 31))]
    if f.ref.startswith("RoFiscal.L2.Art46s1_57_Micro_Gold.") and f.ref.rsplit(".", 1)[-1] in {
        "calendarYear",
        "fiscalYear",
        "assessedFiscalYear",
        "distributionYear",
    }:
        return Annotated[StrictInt, Field(ge=1, le=9999)]
    if f.ref.startswith("RoFiscal.L2.Art311_315s6_SpecialVat_Gold.") and f.ref.rsplit(".", 1)[-1] in {
        "applicableYear",
        "settlementYear",
    }:
        return Annotated[StrictInt, Field(ge=1, le=9999)]
    if f.path in {"evalD212Bonus_filingDay", "bonificatie3PctEligibleOn_filingDay"}:
        return Annotated[date, Field(ge=date(2026, 1, 1))]
    if (f.ty == BNR and f.ref in DEFAULTS) or f.path in {
        "evalNormDeVenitD212Verdict_mw",
        "evalDividendCassBase_mw",
    }:
        statutory_value = Decimal(str(DEFAULTS[f.ref]))
        return Annotated[Decimal, Field(ge=statutory_value, le=statutory_value)]
    if f.ref in ISO_FIELDS:
        return Literal[tuple(CURRENCIES)]
    if ty == "Bool":
        return StrictBool
    if ty == "Char":
        return Annotated[str, Field(pattern=r"^[a-z]$")]
    if ty == "String":
        return COUNTRY
    if ty == DAY or ty.rsplit(".", 1)[-1] in DATES:
        if f.path.startswith("evalInformationOffence494_12_"):
            # This evaluator accepts a Boolean callback. WorkCalendar itself enforces these bounds elsewhere.
            return Annotated[date, Field(ge=date(2025, 1, 1), le=date(2032, 12, 31))]
        return date
    if ty == MONTH:
        return Annotated[str, Field(pattern=r"^[1-9][0-9]{3}-(0[1-9]|1[0-2])$")]
    if f.ref == "RoFiscal.L2.Art420_427_Gold.Art421ProductCategory.intermediateOrEthylAlcoholArt421_1_a.abvPercent":
        return Annotated[Decimal, Field(gt=0, le=100, decimal_places=8, allow_inf_nan=False)]
    if f.ref == "RoFiscal.L2.Art420_427_Gold.Art421ProductCategory.intermediateOrEthylAlcoholArt421_1_a.containerLitres":
        return Annotated[Decimal, Field(gt=0, le=10**13, decimal_places=8, allow_inf_nan=False)]
    if ty in ("Nat", "Int", "Rat", ENTITY, MEMBER, BANI, BNR, RATIO):
        if f.unit == "hundredths":
            lower = Decimal("0.01") if f.ref.endswith(".hundredthsHl") else 0
            return Annotated[Decimal, Field(ge=lower, le=10**13, decimal_places=2)]
        signed = TERMS[f.ref][2].startswith("signed") or (
            ty in ("Int", BANI) and f.unit == "plain"
        )
        lower = -(10**13) if signed and ty != "Nat" else 0
        if f.ref.endswith(
            (
                ".HoldingLeg.shareDen",
                ".BnrFixing.units",
                ".EntityControlEdge.shareDen",
                ".HighValueBuilding.shareDen",
                ".partTimeCIM.fullNormHours",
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
        return Literal[tuple(c.rsplit(".", 1)[1] for c in variants)]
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
        if f.path == "microTax2025QuarterlyScheduleRat_quarterlyBasesBani":
            yield f, Annotated[list[model], Field(min_length=4, max_length=4)], (optional_records, parent_label, variant)
            return
        required = f.path in {
            "evalArt84_sup1_CompanyEur_payments",
            "weightedPlatoForReleases_batches",
            "standardLateCostForTranches_tranches",
            "interestDueForTranches_tranches",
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
        yield f, Literal[tuple(c.rsplit(".", 1)[1] for c in variants)], (optional_records, parent_label, variant)
    rec_label = f.label["en"] if f.ref in TERMS else parent_label
    for ctor in variants:
        tag = ctor.rsplit(".", 1)[1]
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
        if field.ref in DEFAULTS:
            value = json.dumps(DEFAULTS[field.ref])
            desc += f". Standard value if unstated is {value}."
            desc_ro += f". Valoarea implicită este {value}."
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
                        {"x-confirmation-default": DEFAULTS[field.ref]}
                        if field.ref in DEFAULTS
                        else {}
                    ),
                },
            ),
        )
    return fields


@cache
def _default(field):
    value = DEFAULTS.get(field.ref)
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
        if ty == "RoFiscal.L2.Compliance2026_Gold.CivilDate":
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
    if rule == "evalArt317SpecialRegistrationAndScope":
        op = "supplyEuB2bServiceArt278_2"
        applicant = rule + "_a_"
        service = rule + "_op_" + op + "_"
        if params.get(rule + "_op") != op or params.get(service + "isTaxablePersonApplicant") is not True:
            return {}
        values = {applicant + "isRoNonTaxableLegalPerson": False, applicant + "alreadyRequestedArt317": False}
        if params.get(applicant + "hasBusinessSeatInRo") is True:
            values.update({applicant + "appliesInboundSmeArt310_2": False,
                           applicant + "appliesFarmerSchemeArt315_1": False,
                           applicant + "hasRoFixedEstablishment": False,
                           service + "suppliedFromRoFixedEstablishment": False})
        return values
    if requested_output != "ceiling":
        return {}
    if rule == "evalArt76FringeOrderAndCap" and not params.get(rule + "_orderedItems"):
        return {rule + "_orderedItems": [], rule + "_receivesMealVouchers": False,
                rule + "_receivesHolidayVouchers": False}
    if rule == "evalArt76TravelAllowances":
        prefix = rule + "_f_"
        category = params.get(prefix + "category")
        values = {prefix + "allowancePaidBani_lei": "0", prefix + "transportAndLodgingBani_lei": "0",
                  prefix + "filingRegime": "domesticEmployerMonthlyArt80_1"}
        event = {
            "employeeDelegationArt76_2k_6": "decontApproval",
            "employeeSecondmentOrMobileArt76_2k_7": "payment",
            "directorOrManagerTravelArt76_2m_7": "payment",
        }.get(category)
        if event:
            for part in ("Year", "Month"):
                if value := params.get(prefix + "travel" + part):
                    values[prefix + "category_" + category + "_" + event + part] = value
        return values
    return {}


class Arguments:
    """Collect all missing facts together while constructing the closed evaluator application."""

    def __init__(self, values, missing, prefix=""):
        self.values = values
        self.missing = missing
        self.prefix = prefix
        self.active = {}
        self.omitted = []
        self.matching_defaults = set()

    def _value(self, f):
        value = self.values.get(f.key)
        default = _default(f)
        if (f.ref == "RoFiscal.L2.Art174_Gold.Art174IndependentFacts.sportsCassWithheldByPayersBani"
                and _safe_pos_decimal(self.values.get("evalArt174IndependentCassAndReconciliation_f_sportsContractGrossBani_lei"))):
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
            f = Position(f.ref, REPEATED[f.path], f.ty)
        head = parts(f.ty)[0]
        if head == "Proof":
            return "(by decide)"
        if head == WORK_CALENDAR:
            return CALENDAR
        if head == "Function":
            if (
                f.ref
                != "RoFiscal.L2.TitleIX_Exemptions_Gold.evalInformationOffence494_12.isWorkingDay"
            ):
                raise ValueError("Unsupported function argument")
            return "(fun d => !(RoFiscal.L3.CPFBridge.isNonWorkingDay d RoFiscal.L3.CPFBridge.roHolidays2025_2032))"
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
                    Arguments({item.key: value}, self.missing).literal(item)
                    for value in rows
                ]
            else:
                values = []
                self.active[f.key] = []
                for i, row in enumerate(rows):
                    inner = Arguments(
                        dict(row), self.missing, f"{self.prefix}{f.key}[{i}]."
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
            if self.values.get(f.key) is None and f.ref in DEFAULTS:
                for option in variants:
                    if option.rsplit(".", 1)[1] == DEFAULTS[f.ref]:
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
            ctor = next(c for c in variants if c.rsplit(".", 1)[1] == tag)
        args = [self.literal(child) for child in f.children(ctor)]
        if (
            f.ty
            in {
                "RoFiscal.L2.TitleIIs1_Xs1_Gold.HighValueBuilding",
                "RoFiscal.L2.TitleVI_Gold.HoldingLeg",
                "RoFiscal.L2.TitleII_III_Gold.EntityControlEdge",
            }
            and not self.missing
        ):
            if self.active[f.path + "_shareNum"] > self.active[f.path + "_shareDen"]:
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

            labels = [name_label(self.prefix + key) for key in unused]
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
        args = Arguments({k: v for k, v in self if k != "rule"}, missing)
        literals = [args.literal(f) for f in inputs(self.rule)]
        if missing:
            if (self.rule == "evalArt317SpecialRegistrationAndScope"
                    and args.active.get(self.rule + "_op") == "supplyEuB2bServiceArt278_2"):
                # The business seat and registration status determine which establishment facts matter.
                profile = {self.rule + "_a_" + key for key in (
                    "actuallyRegisteredUnderArt316", "obligedToRegisterUnderArt316",
                    "alreadyRegisteredUnderArt317", "hasBusinessSeatInRo",
                )}
                missing = [key for key in missing if key in profile] or missing
            raise fact_missing(*dict.fromkeys(missing))
        args.reject_unused()
        if self.rule == "evalArt424MarkingIssuanceAndReturn":
            days = [
                args.active[self.rule + "_f_" + key]
                for key in (
                    "completeOrderNoteDate",
                    "printerOrderReceiptDate",
                    "printerReleaseDate",
                    "markingsAcquisitionDate",
                    "unusedMarkingsCheckDate",
                )
                if self.rule + "_f_" + key in args.active
            ]
            if days != sorted(days):
                raise fact_conflict(
                    "Enter filing, printer receipt, release, acquisition and stock check dates in chronological order for one lot.",
                    "Introdu in ordine cronologica datele depunerii, primirii la tipografie, eliberarii, achizitiei si verificarii aceluiasi lot.",
                )
        if self.rule in {"evalD212Bonus", "bonificatie3PctEligibleOn"}:
            if args.active[self.rule + "_incomeYear"] != 2025:
                raise fact_conflict(
                    "The D212 discount under Art. 8 of OUG 8/2026 covers income earned in 2025.",
                    "Bonificația D212 din art. 8 al OUG 8/2026 privește veniturile din 2025.",
                )
        if self.rule in {"deliverySettlementVat", "regularizationDelta"}:
            if (
                args.active[self.rule + "_advDay"]
                > args.active[self.rule + "_deliveryDay"]
            ):
                raise fact_conflict(
                    "The advance cannot follow delivery.",
                    "Data avansului nu poate fi după data livrării.",
                )
            if (
                self.rule == "deliverySettlementVat"
                and self.deliverySettlementVat_advBaseBani_lei
                > self.deliverySettlementVat_totalBaseBani_lei
            ):
                raise fact_conflict(
                    "The advance exceeds the total price before VAT.",
                    "Avansul depășește prețul total fără TVA.",
                )
        if (
            self.rule == "evalDividendCassBase"
            and self.evalDividendCassBase_withheldBani_lei is not None
            and self.evalDividendCassBase_withheldBani_lei
            > self.evalDividendCassBase_grossBani_lei
        ):
            raise fact_conflict(
                "Withheld tax exceeds the gross dividend.",
                "Impozitul reținut depășește dividendul brut.",
            )
        if self.rule in {
            "microRate2025",
            "microTax2025Rat",
            "microTax2025QuarterlyScheduleRat",
        }:
            if self.rule == "microTax2025QuarterlyScheduleRat":
                turnover = sum(
                    self.microTax2025QuarterlyScheduleRat_quarterlyBasesBani_lei
                )
            else:
                turnover = args.active[self.rule + "_ytdRevBani_lei"]
            if turnover > 250000 * args.active[self.rule + "_rate"]:
                raise fact_conflict(
                    "Revenue exceeds the 2025 microenterprise ceiling. Check the transition to profit tax.",
                    "Veniturile depășesc plafonul micro din 2025. Verifică trecerea la impozit pe profit.",
                )
        if self.rule == "transferTaxRateArt111":
            first, last = (
                ("acqDate", "transferDate")
                if self.transferTaxRateArt111_a == "interVivos"
                else ("deathDate", "finalizationDate")
            )
            prefix = "transferTaxRateArt111_a_" + self.transferTaxRateArt111_a + "_"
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
        if self.rule == "evalArt131ForeignRelief":
            return self._matching_defaults | {
                key for key, value in SINGLE_CREDIT_GROUPS.items() if getattr(self, key) == value
            }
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
