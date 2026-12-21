# ABOUTME: Strict Pydantic v2 schemas with numeric bounds, enums and dates for RoFiscal Lean engines.
# ABOUTME: Resolves each engine and catalog rule to its validated input type.

from __future__ import annotations

import calendar
import json
import re
from dataclasses import dataclass
from datetime import date, timedelta
from decimal import Decimal, InvalidOperation
from functools import cache
from pathlib import Path
from typing import Annotated, ClassVar, Any, Literal, Union

from pydantic import BaseModel, Field, field_validator, model_serializer, model_validator

from app.backend.municipal import CITIES
from app.backend.rules.arguments import RuleSelection, model_for
from app.backend.schema_common import (
    CalendarYear,
    MAX_MONEY_LEI,
    FactInput,
    _check_decimal_2dp,
    _check_fx_4dp,
    _coerce_tribool,
    _safe_pos_decimal,
    check_union_turnover,
    fact_conflict,
    fact_missing,
    lei_to_bani,
)

# ---------------------------------------------------------------------------
# Tier 2 & Tier 3 Engine Inputs (Engines 19-28)
# ---------------------------------------------------------------------------
from app.backend.schemas_tier2_3 import (
    CitIntlPillar2Input,
    CitResidualBonus3PctInput,
    CompanyPayoutInput,
    Compliance2026Input,
    CpfFullProcedureInput,
    TreatyAndEuA1Input,
    PitSscResidualCeiInput,
    ProcSanctionsInput,
    TIER2_3_ENGINE_INPUT_MODELS,
    Title9FullExemptionsInput,
    VatResidualEuSmallEnterpriseInput,
    VatSpecialRegimesInput,
    WithholdingEvidence,
)


ROOT = Path(__file__).resolve().parent.parent.parent

DESIG_PATTERN = re.compile(r"^(?:[1-9][0-9]{0,3})(?:\^(?:[1-9][0-9]?))?$", re.ASCII)


def parse_desig_to_nat(desig: str) -> int:
    """Convert a Fiscal Code designation string like '45' or '18^1' to Lean mkDesig Nat (base*100 + sup)."""
    m = DESIG_PATTERN.match(desig.strip())
    if not m:
        raise ValueError(f"Invalid Fiscal Code designation format: {desig!r}. Expected e.g. '45' or '18^1'.")
    parts = desig.strip().split("^")
    base = int(parts[0])
    sup = int(parts[1]) if len(parts) == 2 else 0
    if sup >= 100:
        raise ValueError(f"Superscript out of range: {sup}")
    return base * 100 + sup


# ---------------------------------------------------------------------------
# Engine 1: d212 (RoFiscal.Calculations.AnnualReturn.evalAnnualReturn)
# ---------------------------------------------------------------------------
class DividendItemInput(FactInput):
    gross_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    distributed_year: CalendarYear = Field(
        ..., ge=1000, le=9999,
        description="Year the company approved the distribution. Leave null if only the receipt or payment year is known.",
    )
    paid_in_income_year: bool | None = None
    explicit_withheld_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    distributing_entity_fiscal_year_start_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    is_interim_distribution: bool = False

    @model_validator(mode="after")
    def _distribution(self):
        if not self.is_interim_distribution:
            self.reject_fields("distributing_entity_fiscal_year_start_year")
        return self

    @field_validator("paid_in_income_year", mode="before")
    @classmethod
    def _val_paid_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @field_validator("gross_lei", "explicit_withheld_lei", mode="before")
    @classmethod
    def _val_money(cls, v: Any) -> Any:
        if v is None:
            return None
        return _check_decimal_2dp(v)


@dataclass(frozen=True)
class CasExemption:
    """The CAS exemption facts as the Lean declaration input takes them."""

    whole_year: bool
    pension_start_month: int | None
    pre_pension_cas_income_lei: Decimal | None


class D212Input(FactInput):
    # The Lean rule decides which income years it covers and reads the January wage from its dated schedule.
    income_year: CalendarYear = Field(..., ge=1, le=9999)
    # Art. 135^1(3): counts only for an income year whose minimum wage act is not published.
    minimum_wage_jan1_lei: Decimal | None = Field(default=None, ge=1, le=Decimal("100000"))
    pfa_gross_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    pfa_deductible_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    prior_loss_carryforward_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    independent_activities_net_lei: list[Decimal] = Field(default_factory=list)
    independent_activities_prior_loss_lei: list[Decimal] = Field(default_factory=list)
    disputed_expense_id: int | None = Field(default=None, ge=1, le=1000000)
    disputed_expense_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fx_loan_interest_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    cas_elected_lei: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI)
    pfa_disability_exempt_days: int | None = Field(default=None, ge=0, le=366)
    cas_exempt_pensioner_or_own_system: bool = Field(
        default=False,
        description=(
            "Art. 150(1): owes no CAS for the whole year because insured in an own social insurance system. "
            "For a pensioner state pension_lei and pension_start_month instead."
        ),
    )
    salary_lei: Decimal = Field(
        default=Decimal("0"), ge=0, le=MAX_MONEY_LEI,
        description="Annual gross salary. If employment is stated but pay is unknown, ask in scope_question.",
    )
    pension_lei: Decimal = Field(
        default=Decimal("0"),
        ge=0,
        le=MAX_MONEY_LEI,
        description="Pension received in the income year. If the taxpayer has a pension but no amount is given, ask for it.",
    )
    pension_start_month: int | None = Field(
        default=None,
        ge=1,
        le=12,
        description=(
            "Month the pension started in the income year. Use 1 for a pension received the whole year, "
            "because it started in January or earlier."
        ),
    )
    pre_pension_cas_income_lei: Decimal | None = Field(
        default=None,
        ge=0,
        le=MAX_MONEY_LEI,
        description="Independent-activity income earned before the month the pension started.",
    )
    exempt_previous_year: bool = False
    ip_net_lei: Decimal = Field(
        default=Decimal("0"), ge=0, le=MAX_MONEY_LEI,
        description="Annual net income from intellectual property. Ask for the net amount if only gross is known.",
    )
    associations_net_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    rents_net_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    rents_pit_method: Literal["self_assessed", "final_withholding"] | None = None
    dividends: list[DividendItemInput] = Field(default_factory=list)
    other_investments_net_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    agriculture_net_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    other_sources_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    exempt_art93_105_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    cas_withheld_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    bucket_b_cass_withheld_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    exempt_art154_1_a_or_b: bool = False
    exercised_art180_option_same_year: bool = False
    same_year_optional_cass_paid_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)

    @staticmethod
    def conditional_facts(get):
        # The Lean rule asks for pfa_disability_exempt_days after it has tested the income year.
        dispute = ("disputed_expense_id", "disputed_expense_lei")
        return list(dispute) if any(get(key) is not None for key in dispute) else []

    @field_validator("pension_start_month", mode="before")
    @classmethod
    def _val_pension_month(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("exercised_art180_option_same_year", mode="before")
    @classmethod
    def _val_d212_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @field_validator(
        "minimum_wage_jan1_lei",
        "pfa_gross_lei",
        "pfa_deductible_lei",
        "prior_loss_carryforward_lei",
        "disputed_expense_lei",
        "fx_loan_interest_lei",
        "cas_elected_lei",
        "salary_lei",
        "pension_lei",
        "pre_pension_cas_income_lei",
        "ip_net_lei",
        "associations_net_lei",
        "rents_net_lei",
        "other_investments_net_lei",
        "agriculture_net_lei",
        "other_sources_lei",
        "exempt_art93_105_lei",
        "cas_withheld_lei",
        "bucket_b_cass_withheld_lei",
        "same_year_optional_cass_paid_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Any:
        if v is None:
            return None
        return _check_decimal_2dp(v)

    @field_validator("independent_activities_net_lei", mode="before")
    @classmethod
    def _val_signed_list(cls, v: Any) -> Any:
        if v is None:
            return []
        return [_check_decimal_2dp(x) for x in v]

    @field_validator("independent_activities_prior_loss_lei", mode="before")
    @classmethod
    def _val_nonneg_list(cls, v: Any) -> Any:
        if v is None:
            return []
        out = [_check_decimal_2dp(x) for x in v]
        for x in out:
            if x < 0:
                raise ValueError("Prior loss carryforward per activity must be non-negative.")
        return out

    pfa_activity_fields: ClassVar = {"pfa_gross_lei", "pfa_deductible_lei"}

    def has_return_activity(self, unconfirmed: set[str]) -> bool:
        """A salary alone affects contribution tests but does not identify a D212 calculation."""
        # A zero can identify PFA activity only if the taxpayer supplied it.
        if (self.model_fields_set - unconfirmed) & self.pfa_activity_fields:
            return True
        return any((
            self.pfa_gross_lei, self.pfa_deductible_lei, self.independent_activities_net_lei,
            self.ip_net_lei, self.associations_net_lei, self.rents_net_lei, self.dividends,
            self.other_investments_net_lei, self.agriculture_net_lei, self.other_sources_lei,
            self.exempt_art93_105_lei, self.exercised_art180_option_same_year, self.cas_elected_lei,
            self.cas_withheld_lei, self.bucket_b_cass_withheld_lei,
        ))

    def cas_exemption(self) -> "CasExemption":
        """What the own-system flag and the pension facts say together about CAS (Art. 150(1), Art. 151(3)).

        A pension is stated by its amount and the month it started; month 1 is the whole year. The flag also states
        a whole year without CAS. Every way of saying the same situation gives the same answer here, and the Lean
        input is written from that answer only.
        """
        month, before = self.pension_start_month, self.pre_pension_cas_income_lei
        missing = [
            name
            for name, absent in (
                ("pension_lei", self.pension_lei == 0 and (month is not None or before is not None)),
                ("pension_start_month", month is None and before is not None),
            )
            if absent
        ]
        if missing:
            raise fact_missing(*missing)
        if self.cas_exempt_pensioner_or_own_system and month is not None and month > 1:
            raise fact_conflict(
                "Insurance in an own system for the whole year leaves no month with CAS, so it cannot be combined "
                "with a pension that started after January. Keep one of the two.",
                "Asigurarea într-un sistem propriu pe tot anul nu lasă nicio lună cu CAS, deci nu poate fi combinată "
                "cu o pensie care a început după ianuarie. Păstrează una dintre cele două.",
            )
        whole_year = self.cas_exempt_pensioner_or_own_system or month == 1
        if whole_year and before is not None:
            raise fact_conflict(
                "A pension or own-system insurance for the whole year leaves no income earned before the pension "
                "started. Remove that income, or state the month after January in which the pension started.",
                "O pensie sau o asigurare în sistem propriu pe tot anul nu lasă venit realizat înainte de începerea "
                "pensiei. Elimină acel venit sau precizează luna de după ianuarie în care a început pensia.",
            )
        return CasExemption(
            whole_year=whole_year,
            pension_start_month=None if whole_year else month,
            pre_pension_cas_income_lei=None if whole_year or month is None else before,
        )

    @model_validator(mode="after")
    def _check_d212_fact_consistency(self) -> D212Input:
        self.cas_exemption()  # Refuses pension facts that are missing or contradict each other.
        if self.rents_net_lei and self.rents_pit_method is None:
            raise ValueError("Positive ordinary rent requires rents_pit_method. Use self_assessed for Art. 84^1(8).")
        for dividend in self.dividends:
            fy = dividend.distributing_entity_fiscal_year_start_year
            if fy is not None and fy not in (dividend.distributed_year - 1, dividend.distributed_year):
                raise ValueError("An interim distribution must belong to the specified fiscal year.")
        if not self.exercised_art180_option_same_year and self.same_year_optional_cass_paid_lei:
            raise ValueError("An optional CASS payment requires the corresponding election.")
        if self.independent_activities_net_lei:
            if self.pfa_gross_lei or self.pfa_deductible_lei or self.prior_loss_carryforward_lei:
                raise ValueError("Use either the activity lists or the single-activity amounts.")
            if len(self.independent_activities_net_lei) < 2:
                raise ValueError("For a single activity use gross receipts, expenses and the prior loss.")
            if self.independent_activities_prior_loss_lei and len(self.independent_activities_prior_loss_lei) != len(self.independent_activities_net_lei):
                raise ValueError("Supply one prior loss per independent activity, including zero.")
        elif self.independent_activities_prior_loss_lei:
            raise ValueError("Per-activity losses require multiple activities.")
        return self


# ---------------------------------------------------------------------------
# Engine 2: pfa_vs_micro (RoFiscal.Findings.Z3Witnesses + RoFiscal.Calculations.AnnualReturn)
# ---------------------------------------------------------------------------
class PfaVsMicroInput(FactInput):
    annual_revenue_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    annual_expenses_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    salary_lei: Decimal | None = Field(
        default=None, ge=0, le=MAX_MONEY_LEI,
        description="Annual gross outside salary. Only needed for positive PFA profit below six January minimum wages.",
    )
    minimum_wage_jan1_lei: Decimal = Field(..., ge=1, le=Decimal("100000"))
    bnr_eur_ron: Decimal

    @field_validator("annual_revenue_lei", "annual_expenses_lei", "salary_lei", "minimum_wage_jan1_lei", mode="before")
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator("bnr_eur_ron", mode="before")
    @classmethod
    def _val_fx(cls, v: Any) -> Decimal:
        return _check_fx_4dp(v)

    @model_validator(mode="after")
    def _check_comparison_facts(self) -> "PfaVsMicroInput":
        rate = Decimal(dated_value("bnrYearEndEurRate", date(2025, 12, 31)))
        if self.bnr_eur_ron != rate:
            raise ValueError(
                f"The 2026 calendar-year comparison uses the BNR 31 December 2025 closing rate of "
                f"{rate} lei/EUR under Arts. 47(1)(c) and 52(5)."
            )
        wage = Decimal(dated_value("minimumGrossWage", date(2026, 1, 1)))
        if self.minimum_wage_jan1_lei != wage:
            raise ValueError(
                f"Under Fiscal Code Art. 135^1(3), the statutory January 1 minimum wage "
                f"governing FY 2026 PFA vs Micro CAS/CASS ceilings is {wage} lei "
                f"(not {self.minimum_wage_jan1_lei} lei); a minimum wage that starts later in 2026 does not "
                f"change FY 2026 D212 ceilings."
            )
        # Art. 174(6)–(7): salary can only waive a top-up on a positive base below the floor.
        if self.salary_lei is None and 0 < self.annual_revenue_lei - self.annual_expenses_lei < 6 * self.minimum_wage_jan1_lei:
            raise fact_missing("salary_lei")
        return self


# ---------------------------------------------------------------------------
# Engine 3: micro_eligibility (RoFiscal.Articles.TitleII_III.evalMicroEligibility)
# ---------------------------------------------------------------------------
class EmploymentContractInput(FactInput):
    kind: Literal["full_time_cim", "part_time_cim", "mandate_contract"]
    hours_per_week: int | None = Field(default=None, ge=1, le=168)
    full_norm_hours: int | None = Field(default=None, ge=1, le=168)
    gross_remuneration_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)

    @field_validator("gross_remuneration_lei", mode="before")
    @classmethod
    def _val_money(cls, v: Any) -> Any:
        if v is None:
            return None
        return _check_decimal_2dp(v)

    @model_validator(mode="after")
    def _validate_contract(self) -> "EmploymentContractInput":
        if self.kind != "part_time_cim":
            self.reject_fields("hours_per_week", "full_norm_hours")
        if self.kind != "mandate_contract":
            self.reject_fields("gross_remuneration_lei")
        if self.kind == "part_time_cim":
            if self.hours_per_week is None or self.full_norm_hours is None:
                raise ValueError("part_time_cim requires hours_per_week and full_norm_hours.")
        elif self.kind == "mandate_contract":
            if self.gross_remuneration_lei is None:
                raise ValueError("mandate_contract requires gross_remuneration_lei.")
        return self


# Keep only the supplied side of alternative monetary representations in canonical inputs.
OptionalAmount = Annotated[Decimal | None, Field(ge=0, le=MAX_MONEY_LEI, decimal_places=2, exclude_if=lambda v: v is None)]

# Last fiscal year whose annual entry asks whether the company paid the microenterprise tax after 1 January 2023
# (Art. 48(2) as in force on 1 January 2025; OUG 8/2026 Art. 6 pct. 17 and Art. 10(3) drop it for 2026).
MICRO_REENTRY_BAR_LAST_YEAR = 2025


def micro_dated_before_coverage(day: date | None) -> bool:
    """The microenterprise entry is dated before the first stored microenterprise ceiling. Lean blocks it before
    it reads any fact, so no fact is asked for it."""
    return day is not None and day < date.fromisoformat(
        _dated_parameters()["microEnterpriseRevenueCeiling"]["steps"][0]["from"]
    )


def dated_before_parameter(name: str, day: date | None) -> bool:
    """The day is earlier than the first value of a dated parameter. Lean blocks such a query before it reads
    any fact, so no fact is asked for it."""
    return day is not None and day < date.fromisoformat(_dated_parameters()[name]["steps"][0]["from"])


def banks_luxury_dated_before_coverage(mode: Any, fiscal_year: Any, tax_year: Any) -> bool:
    """A bank turnover tax year, or a luxury building or car tax year, that ends before the first stored rate. An ICAS
    fiscal year, a calendar year, that ends before the first day the stored profit tax law covers."""
    if mode == "bank_turnover_art46_1":
        return isinstance(fiscal_year, int) and dated_before_parameter(
            "creditInstitutionTurnoverTaxRate", date(fiscal_year, 12, 31))
    if mode == "icas_oil_gas_art46_2":
        return isinstance(fiscal_year, int) and dated_before_parameter("standardProfitTaxRate", date(fiscal_year, 12, 31))
    if mode in ("luxury_building_art500_1", "luxury_car_art500_1"):
        return isinstance(tax_year, int) and dated_before_parameter("highValueGoodsTaxRate", date(tax_year, 12, 31))
    return False


def vat_dated_before_coverage(day: date | None) -> bool:
    """The VAT query is dated before the first stored VAT rate, the first day of Title VII. Lean blocks it before
    it reads any fact, so no fact is asked for it."""
    return day is not None and day < date.fromisoformat(_dated_parameters()["standardVatRate"]["steps"][0]["from"])


@cache
def _dated_parameters() -> dict[str, dict[str, Any]]:
    """Each dated parameter of data/parameters by the name of its schedule. Lean reads the same tables."""
    return {
        parameter["name"]: parameter
        for path in sorted((ROOT / "data" / "parameters").glob("*.json"))
        for parameter in json.loads(path.read_text(encoding="utf-8"))["parameters"]
    }


def dated_value(name: str, day: date) -> str | None:
    """The value of a dated parameter on a day, as its table writes it. None before the first value, where the
    law holds none, and from the first day an act has not published."""
    parameter = _dated_parameters()[name]
    stop = parameter.get("published_before")
    if stop and day >= date.fromisoformat(stop):
        return None
    started = [step for step in parameter["steps"] if date.fromisoformat(step["from"]) <= day]
    return started[-1]["value"] if started else None


def given_day(value: Any) -> date | None:
    """A day stated as a date or an ISO string, None otherwise."""
    if isinstance(value, date):
        return value
    try:
        return date.fromisoformat(value)
    except (TypeError, ValueError):
        return None


def one_turnover_currency(lei: Decimal | None, eur: Decimal | None) -> None:
    """A turnover is stated once, in lei or in euro."""
    if eur is None and lei is None:
        raise fact_missing("turnover_lei")
    if eur is not None and lei is not None:
        raise fact_conflict("Enter turnover in one currency only.", "Introdu cifra de afaceri într-o singură monedă.")


class LinkedEntityNodeInput(FactInput):
    id: int = Field(..., ge=1, le=100000)
    kind: Literal[
        "romanian_legal_person",
        "pfa_actual_receipts",
        "pfa_income_norm",
        "natural_or_foreign_person",
    ]
    turnover_lei: OptionalAmount = None
    turnover_eur: OptionalAmount = None

    @model_validator(mode="after")
    def _check_turnover(self):
        one_turnover_currency(self.turnover_lei, self.turnover_eur)
        return self


class ControlEdgeInput(FactInput):
    holder: int = Field(..., ge=1, le=100000)
    target: int = Field(..., ge=1, le=100000)
    share_num: int = Field(..., ge=0, le=100000000)
    share_den: int = Field(..., ge=1, le=100000000)
    can_appoint_or_revoke_board: bool = False
    measure: Literal["capital_share", "voting_rights"] = "capital_share"


class MicroEligibilityInput(FactInput):
    entity_id: int = Field(..., ge=1, le=100000)
    is_romanian_legal_person: bool
    opted_in: bool
    is_existing_micro: bool = False
    in_temporary_inactivity: bool = False
    excluded_sector: Literal[
        "none",
        "deposit_guarantee_fund",
        "investor_compensation_fund",
        "private_pension_guarantee_fund",
        "policyholder_guarantee_fund",
        "fiscally_transparent_entity",
        "banking",
        "insurance_or_capital_markets",
        "secondary_insurance_intermediary",
        "gambling",
        "oil_and_gas",
    ] = "none"
    secondary_insurance_dist_rev_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    secondary_insurance_total_rev_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    held_by_state_or_uat: bool = False
    contracts: list[EmploymentContractInput] = Field(
        default_factory=list,
        description="Use [] only for an explicitly empty roster, including mandates. Leave unstated staffing null.",
    )
    active_contracts: list[EmploymentContractInput] | None = Field(default=None)
    minimum_wage_lei: Decimal | None = Field(default=None, ge=1, le=Decimal("100000"))
    statements_filed_on: date | None = None
    statements_unfiled: bool | None = None
    employee_grace_kind: Literal["none", "suspended", "medical_leave", "single_employee_replaced"] = "none"
    employee_grace_days: int | None = Field(default=None, ge=0, le=365)
    employee_grace_first_or_qualifying: bool | None = None
    other_eligible_micros_of_over25_shareholder: int = Field(default=0, ge=0, le=100)
    designated_as_sole_micro_by_mar31: bool = False
    designated_as_sole_micro_at_registration: bool = False
    entry_route: Literal["annual", "newly_incorporated", "resume_activity"]
    tax_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    in_dissolution_with_liquidation: bool | None = None
    has_filing_obligation: bool | None = None
    filed_on_time: bool | None = None
    days_since_registration_or_mention: int | None = Field(default=None, ge=0, le=3650)
    first_qualifying_hire_day: int | None = Field(default=None, ge=0, le=3650)
    registration_day: date | None = None
    turnover_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    turnover_eur: OptionalAmount = None
    linked_nodes: list[LinkedEntityNodeInput] = Field(...)
    linked_controls: list[ControlEdgeInput] | None = Field(default=None)
    linked_pfa_links: list[tuple[int, int]] | None = Field(default=None)
    bnr_close_prev_fiscal_year: Decimal | None = None
    artificial_split_txn_id: int | None = Field(default=None, ge=1, le=1000000)
    earlier_micro_tax_payer: bool | None = Field(
        default=None,
        description="The company paid the microenterprise tax after 1 January 2023 and does not pay it now.",
    )

    @staticmethod
    def conditional_facts(get):
        route = get("entry_route")
        year, registered = get("tax_year"), get("registration_day")
        if isinstance(registered, str):
            try:
                registered = date.fromisoformat(registered)
            except ValueError:
                registered = None
        if micro_dated_before_coverage(
            (date(year, 1, 1) if isinstance(year, int) else None) if route == "annual" else registered
        ):
            return []
        needed = [] if get("linked_nodes") or get("turnover_eur") is not None else ["turnover_lei"]
        if route == "annual":
            needed.extend(("tax_year", "in_dissolution_with_liquidation", "has_filing_obligation"))
            if isinstance(year, int) and year <= MICRO_REENTRY_BAR_LAST_YEAR and not get("is_existing_micro"):
                needed.append("earlier_micro_tax_payer")
        if route == "resume_activity" or (route == "annual" and get("has_filing_obligation") is True):
            if not get("statements_filed_on") and get("statements_unfiled") is not True:
                needed.append("filed_on_time")
        if get("employee_grace_kind") in ("medical_leave", "suspended", "single_employee_replaced"):
            needed.append("employee_grace_days")
            if get("employee_grace_kind") != "medical_leave":
                needed.append("employee_grace_first_or_qualifying")
        if get("excluded_sector") == "secondary_insurance_intermediary":
            needed.extend(("secondary_insurance_dist_rev_lei", "secondary_insurance_total_rev_lei"))
        if get("linked_nodes"):
            needed.append("linked_controls")
            for node in get("linked_nodes"):
                kind = node.get("kind") if isinstance(node, dict) else getattr(node, "kind", None)
                if kind in ("pfa_actual_receipts", "pfa_income_norm"):
                    needed.append("linked_pfa_links")
                    break
        return needed

    @field_validator(
        "secondary_insurance_dist_rev_lei",
        "secondary_insurance_total_rev_lei",
        "minimum_wage_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator("turnover_lei", mode="before")
    @classmethod
    def _val_opt_turnover(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @field_validator("registration_day", mode="before")
    @classmethod
    def _val_registration_day(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("bnr_close_prev_fiscal_year", mode="before")
    @classmethod
    def _val_fx(cls, v: Any) -> Any:
        if v is None:
            return None
        return _check_fx_4dp(v)

    @model_validator(mode="after")
    def _check_registration_day_for_window(self) -> "MicroEligibilityInput":
        if (self.designated_as_sole_micro_by_mar31 if self.entry_route in ("newly_incorporated", "resume_activity")
                else self.designated_as_sole_micro_at_registration):
            raise ValueError("Use the designation for the selected entry route.")
        if self.in_temporary_inactivity and (not self.is_existing_micro or self.entry_route != "annual"):
            raise ValueError("Temporary inactivity requires an existing microenterprise outside the resumption route.")
        if self.entry_route == "resume_activity" and not self.is_existing_micro:
            raise ValueError("Only an existing microenterprise can resume activity.")
        if self.excluded_sector == "secondary_insurance_intermediary":
            if not self.secondary_insurance_total_rev_lei or self.secondary_insurance_dist_rev_lei > self.secondary_insurance_total_rev_lei:
                raise ValueError("Insurance distribution revenue must fit within positive total revenue.")
        else:
            self.reject_fields("secondary_insurance_dist_rev_lei", "secondary_insurance_total_rev_lei")
        if self.employee_grace_kind == "none":
            self.reject_fields("employee_grace_days", "employee_grace_first_or_qualifying")
        elif self.employee_grace_kind == "medical_leave":
            self.reject_fields("employee_grace_first_or_qualifying")
        if self.employee_grace_kind in ("suspended", "medical_leave") and self.employee_grace_days == 0:
            raise ValueError("Suspension or medical-leave absence duration must be at least 1 day.")
        # The day the staffing condition is tested: 31 December of the year before an annual entry (Art. 47(1)),
        # or the stated number of days after the registration or the resumption mention (Art. 48(3), (3^2)).
        staffing_day: date | None = None
        if self.entry_route == "annual":
            self.reject_fields("registration_day", "days_since_registration_or_mention", "first_qualifying_hire_day")
            staffing_day = date(self.tax_year - 1, 12, 31)
        elif self.registration_day is not None and self.days_since_registration_or_mention is not None:
            staffing_day = self.registration_day + timedelta(days=self.days_since_registration_or_mention)
        # Art. 48(2): statements filed by 31 March 2026 count as filed on time for fiscal year 2026.
        filing_date_decides = self.entry_year == 2026
        if self.dated_before_coverage:
            pass  # Lean answers an entry before coverage before it reads any filing fact.
        elif self.entry_route == "resume_activity" or (self.entry_route == "annual" and self.has_filing_obligation):
            if self.statements_unfiled and self.statements_filed_on:
                raise ValueError("Unfiled statements cannot also have been filed.")
            if (
                self.entry_route == "resume_activity"
                and staffing_day is not None
                and self.statements_filed_on is not None
                and self.statements_filed_on > staffing_day
            ):
                raise ValueError("Annual financial statements filing date cannot be after the assessment date.")
            if self.statements_unfiled or (self.statements_filed_on and filing_date_decides):
                on_time = not self.statements_unfiled and self.statements_filed_on <= date(2026, 3, 31)
                if self.filed_on_time is not None and self.filed_on_time != on_time:
                    raise ValueError("The reported filing status conflicts with the filing facts.")
                self.filed_on_time = on_time
            elif self.filed_on_time is None:
                raise fact_missing("filed_on_time" if self.statements_filed_on else "statements_filed_on")
            elif not self.filed_on_time and not self.statements_filed_on and filing_date_decides:
                raise fact_missing("statements_filed_on")
        else:
            self.reject_fields("statements_unfiled", "statements_filed_on", "filed_on_time")
        wage = dated_value("minimumGrossWage", staffing_day) if staffing_day else None
        if self.minimum_wage_lei is None:
            if wage is not None:
                self.minimum_wage_lei = Decimal(wage)
            elif staffing_day is None:
                raise fact_missing(*(k for k in ("registration_day", "days_since_registration_or_mention")
                                     if getattr(self, k) is None))
            elif not self.dated_before_coverage and any(
                contract.kind == "mandate_contract" for contract in self.contracts + (self.active_contracts or [])
            ):
                # No stored wage for the staffing day, and a mandate contract is measured against it (Art. 51(4)(b)).
                raise fact_missing("minimum_wage_lei")
        elif wage is not None and self.minimum_wage_lei != Decimal(wage):
            raise ValueError("The minimum gross wage must be the one in force on the day the staffing is tested.")
        elif staffing_day is None and self.minimum_wage_lei not in {
            Decimal(step["value"]) for step in _dated_parameters()["minimumGrossWage"]["steps"]
        }:
            raise ValueError("The minimum gross wage must be one that a government decision set.")
        if self.linked_nodes or self.linked_controls or self.linked_pfa_links:
            nodes = {n.id: n for n in self.linked_nodes}
            if len(nodes) != len(self.linked_nodes) or self.entity_id not in nodes:
                raise ValueError("Supply the subject and each linked node exactly once.")
            subject = nodes[self.entity_id]
            if (subject.kind == "romanian_legal_person") != self.is_romanian_legal_person:
                raise ValueError("The subject node and its Romanian legal status must agree.")
            self.reject_fields("turnover_lei", "turnover_eur")
            for node in self.linked_nodes:
                self.turnover_in_lei(node.turnover_lei, node.turnover_eur)
            for edge in self.linked_controls:
                if edge.holder not in nodes or edge.target not in nodes or edge.share_num > edge.share_den:
                    raise ValueError("Check linked control endpoints and ownership ratios.")
            for owner, pfa in self.linked_pfa_links or []:
                if owner not in nodes or pfa not in nodes or nodes[pfa].kind not in ("pfa_actual_receipts", "pfa_income_norm"):
                    raise ValueError("Every PFA link must reference its owner and a PFA node.")
        else:
            self.turnover_in_lei(self.turnover_lei, self.turnover_eur)
        return self

    @property
    def dated_before_coverage(self) -> bool:
        """The entry is dated before the first stored microenterprise ceiling. Lean blocks it before it reads
        any amount, so no rate and no wage is asked for."""
        day = date(self.tax_year, 1, 1) if self.entry_route == "annual" else self.registration_day
        return micro_dated_before_coverage(day)

    @property
    def entry_year(self) -> int | None:
        """The fiscal year of the entry: the stated one, or the year of the registration or of the resumption
        mention when that day is given."""
        return self.tax_year if self.entry_route == "annual" else getattr(self.registration_day, "year", None)

    @property
    def turnover_rate(self) -> Decimal | None:
        """The BNR rate that converts a turnover stated in euro: the published rate of 31 December of the year
        before the entry, or the rate the user gave while the bank has not published one."""
        year = self.entry_year
        published = dated_value("bnrYearEndEurRate", date(year - 1, 12, 31)) if year else None
        return Decimal(published) if published else self.bnr_close_prev_fiscal_year

    def turnover_in_lei(self, lei: Decimal | None, eur: Decimal | None) -> Decimal:
        """An enterprise's turnover in lei, with an amount stated in euro converted at `turnover_rate`. An entry
        dated before the stored law text gets zero for a missing or euro amount: Lean blocks it before it reads
        a turnover, and no rate is stored for it."""
        if lei is None and eur is None and self.dated_before_coverage:
            return Decimal(0)
        one_turnover_currency(lei, eur)
        if eur is None:
            return lei
        rate = self.turnover_rate
        if rate is None:
            if self.dated_before_coverage:
                return Decimal(0)
            raise fact_missing("bnr_close_prev_fiscal_year")
        converted = eur * rate
        if converted > MAX_MONEY_LEI or converted != converted.quantize(Decimal("0.01")):
            raise fact_conflict("Supply the accounting turnover in lei to the nearest ban.",
                                "Introdu cifra de afaceri din contabilitate în lei, cu precizie de un ban.")
        return converted


# ---------------------------------------------------------------------------
# Engine 4: profit_imca (RoFiscal.Articles.TitleII_III.evalProfitTaxDue)
# ---------------------------------------------------------------------------
class LossVintageInput(FactInput):
    origin_year: CalendarYear = Field(..., ge=1000, le=9999)
    balance_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)

    @field_validator("balance_lei", mode="before")
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)


class ImcaMemberInput(FactInput):
    member_id: int = Field(default=0, ge=0, le=100000)
    prev_year_vt_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    prev_year_vs_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    current_vt_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    current_vs_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    current_i_wip_assets_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    current_a_depreciation_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    is_anre_over_95pct: bool = False
    exempt_from_imca_art46: bool = False

    @field_validator(
        "prev_year_vt_lei",
        "prev_year_vs_lei",
        "current_vt_lei",
        "current_vs_lei",
        "current_i_wip_assets_lei",
        "current_a_depreciation_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)


class ProfitImcaInput(FactInput):
    fiscal_year: CalendarYear = Field(..., ge=1000, le=9999)
    assessment_day: date
    settlement_period: Literal["annual_final", "interim_quarter"] = "annual_final"
    is_art15_exempt_entity: bool = False
    subject_to_art46_1_or_46_2: bool = False
    is_anre_over_95pct: bool = False
    prev_year_vt_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prev_year_vs_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    current_vs_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    current_i_wip_assets_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    current_a_depreciation_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    imca_members: list[ImcaMemberInput] | None = Field(default=None)
    imca_comparator: Literal[
        "ordinary",
        "cumulative_advances",
        "cumulative_advances_quarterly",
        "annual_only_no_interim",
    ] = "ordinary"
    ytd_advances_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    current_quarter_advance_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_instalments_due_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    bnr_close_prev_fiscal_year: Decimal | None = Field(default=None)
    accounting_revenues_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    accounting_expenses_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    non_deductible_expenses_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    non_taxable_revenues_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    other_tax_deductions_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    rd_relief_kind: Literal["none", "supplementary_50pct", "credit_10pct_art20_1"] = "none"
    rd_relief_amount_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_losses: list[LossVintageInput] = Field(default_factory=list)
    accounting_turnover_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    sponsorship_actual_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    sponsorship_beneficiary_registered: bool | None = None
    foreign_tax_credit_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    art22_reinvested_exemption_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    is_casino_nightclub_art18: bool = False
    artificial_txn_id: int | None = Field(default=None, ge=1, le=1000000)
    artificial_adjustment_lei: Decimal = Field(default=Decimal("0"), ge=-MAX_MONEY_LEI, le=MAX_MONEY_LEI)

    standalone_fields: ClassVar = ("accounting_revenues_lei", "subject_to_art46_1_or_46_2", "is_anre_over_95pct",
                         "prev_year_vt_lei", "prev_year_vs_lei", "current_vs_lei",
                         "current_i_wip_assets_lei", "current_a_depreciation_lei")

    @staticmethod
    def conditional_facts(get):
        needed = [] if get("imca_members") else ["accounting_revenues_lei", "prev_year_vt_lei"]
        if get("imca_comparator") in ("cumulative_advances", "cumulative_advances_quarterly"):
            needed.append("ytd_advances_lei")
        if get("imca_comparator") == "cumulative_advances_quarterly":
            needed.append("current_quarter_advance_lei")
        if get("rd_relief_kind") in ("supplementary_50pct", "credit_10pct_art20_1"):
            needed.append("rd_relief_amount_lei")
        if get("artificial_adjustment_lei") not in (None, 0, "0", "0.00"):
            needed.append("artificial_txn_id")
        return needed

    @property
    def revenue(self) -> Decimal:
        if self.imca_members:
            return sum((m.current_vt_lei for m in self.imca_members), Decimal(0))
        return self.accounting_revenues_lei

    @property
    def fiscal_result(self) -> Decimal:
        result = (self.revenue - self.accounting_expenses_lei + self.non_deductible_expenses_lei
                  - self.non_taxable_revenues_lei - self.other_tax_deductions_lei)
        if self.rd_relief_kind == "supplementary_50pct":
            result -= self.rd_relief_amount_lei
        return result

    @property
    def group_consolidated_loss(self) -> bool:
        return bool(self.imca_members) and self.fiscal_result < 0

    @field_validator(
        "prev_year_vt_lei",
        "prev_year_vs_lei",
        "current_vs_lei",
        "current_i_wip_assets_lei",
        "current_a_depreciation_lei",
        "ytd_advances_lei",
        "current_quarter_advance_lei",
        "prior_instalments_due_lei",
        "accounting_revenues_lei",
        "accounting_expenses_lei",
        "non_deductible_expenses_lei",
        "non_taxable_revenues_lei",
        "other_tax_deductions_lei",
        "rd_relief_amount_lei",
        "sponsorship_actual_lei",
        "foreign_tax_credit_lei",
        "art22_reinvested_exemption_lei",
        "artificial_adjustment_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator("accounting_turnover_lei", mode="before")
    @classmethod
    def _val_opt_turnover(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @field_validator("bnr_close_prev_fiscal_year", mode="before")
    @classmethod
    def _val_fx(cls, v: Any) -> Any:
        if v is None:
            return None
        return _check_fx_4dp(v)

    @model_validator(mode="after")
    def _check_profit_inputs(self) -> "ProfitImcaInput":
        if self.assessment_day.year != self.fiscal_year:
            raise ValueError("assessment_day must be in the requested calendar year.")
        if (self.assessment_day == date(self.fiscal_year, 12, 31)) != (self.settlement_period == "annual_final"):
            raise ValueError("Calendar year end is the annual settlement, not an interim quarter.")
        if self.imca_members:
            self.reject_fields("accounting_revenues_lei", "prev_year_vt_lei")
            if any(getattr(self, name) for name in self.standalone_fields):
                raise ValueError("Supply the IMCA indicators for each member only.")
            if len(self.imca_members) < 2 or len({m.member_id for m in self.imca_members}) != len(self.imca_members):
                raise ValueError("Use the standalone fields for one company and distinct IDs for group members.")
            if (self.fiscal_result + self.artificial_adjustment_lei < 0) != self.group_consolidated_loss:
                raise ValueError("The group loss test cannot be certified across an unresolved adjustment.")
        if self.imca_comparator != "cumulative_advances_quarterly":
            self.reject_fields("current_quarter_advance_lei")
        elif (self.current_quarter_advance_lei > self.ytd_advances_lei or
              (self.assessment_day.month <= 3 and self.current_quarter_advance_lei != self.ytd_advances_lei)):
            raise ValueError("Current advances cannot exceed the cumulative amount and must equal it in Q1.")
        if self.imca_comparator not in ("cumulative_advances", "cumulative_advances_quarterly"):
            self.reject_fields("ytd_advances_lei")
        if self.rd_relief_kind == "none":
            self.reject_fields("rd_relief_amount_lei")
        return self


# ---------------------------------------------------------------------------
# Engine 5: dividend_2025_vs_2026 (RoFiscal.Calculations.AnnualReturn)
# ---------------------------------------------------------------------------
class DividendCompareInput(FactInput):
    gross_dividend_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    minimum_wage_jan1_lei: Decimal = Field(..., ge=1, le=Decimal("100000"))
    other_bucket_b_income_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    exempt_art154_1_a_or_b: bool = False

    @field_validator("gross_dividend_lei", "minimum_wage_jan1_lei", "other_bucket_b_income_lei", mode="before")
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @model_validator(mode="after")
    def _check_jan1_min_wage(self) -> "DividendCompareInput":
        wages = {Decimal(dated_value("minimumGrossWage", date(year, 1, 1))) for year in (2025, 2026)}
        if wages != {self.minimum_wage_jan1_lei}:
            raise ValueError(
                f"Under Fiscal Code Art. 135^1(3), the statutory January 1 minimum wage "
                f"governing FY 2025 vs FY 2026 dividend CASS ceilings is "
                f"{' and '.join(f'{wage} lei' for wage in sorted(wages))} "
                f"(not {self.minimum_wage_jan1_lei} lei); a minimum wage that starts later in 2026 does not "
                f"change FY 2025 or FY 2026 CASS ceilings."
            )
        return self


# ---------------------------------------------------------------------------
# Engine 6: cpf_deadlines_and_accessories (RoFiscal.Procedure.CpfBridge)
# ---------------------------------------------------------------------------
class CpfDeadlinesAccessoriesInput(FactInput):
    declaration_kind: Literal["d100", "d101", "d101_modified", "d212", "assessment_decision"]
    d100_regime: Literal[
        "micro_oug153_2020",
        "profit_tax_quarterly_art41_1",
        "profit_advance_art41_8",
        "regular_quarterly",
        "monthly_withholding",
    ] | None = None
    tax_year: CalendarYear = Field(..., ge=2024, le=2032)
    period: int | None = Field(default=None, ge=1, le=12)
    under_oug153: bool | None = None
    assessment_comm_date: date | None = None
    principal_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    due_date_override: date | None = None
    pay_date: date | None = None
    d212_filed_by_may25: bool | None = None
    art181_regime: Literal[
        "none",
        "standard",
        "reduced75",
        "evasion_increased_100",
        "reliance_exempt",
        "omitted_from_report",
    ] | None = None

    @staticmethod
    def conditional_facts(get):
        kind = get("declaration_kind")
        needed = {"d100": ["d100_regime", "period"], "d101": ["under_oug153"],
                  "d101_modified": ["period", "under_oug153"], "assessment_decision": ["assessment_comm_date"]}.get(kind, [])
        if get("principal_lei") not in (None, 0, "0", "0.00") or any(
                get(k) is not None for k in ("pay_date", "art181_regime", "due_date_override", "d212_filed_by_may25")):
            needed.extend(("principal_lei", "pay_date", "art181_regime"))
            if kind == "d212" and get("due_date_override") is None:
                needed.append("d212_filed_by_may25")
            if kind == "assessment_decision":
                needed.append("due_date_override")
        return needed

    @field_validator("period", mode="before")
    @classmethod
    def _val_period(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("principal_lei", mode="before")
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @model_validator(mode="after")
    def _check_comm_date(self) -> "CpfDeadlinesAccessoriesInput":
        if self.declaration_kind != "d100":
            self.reject_fields("d100_regime")
        if self.declaration_kind not in ("d101", "d101_modified"):
            self.reject_fields("under_oug153")
        if self.declaration_kind != "d212" or self.due_date_override is not None:
            self.reject_fields("d212_filed_by_may25")
        if self.pay_date and not self.principal_lei:
            raise ValueError("Accessories require a positive principal.")
        if self.declaration_kind == "assessment_decision" and self.principal_lei and self.pay_date is not None:
            if self.due_date_override is None:
                raise ValueError("Original tax maturity due_date_override is required for assessment accessories (CPF 174, 181).")
            if self.assessment_comm_date and self.due_date_override > self.assessment_comm_date:
                raise ValueError("Original tax maturity cannot follow assessment communication.")
        if self.declaration_kind == "d101_modified" and self.tax_year <= 2026 and not self.under_oug153:
            raise ValueError("Confirm eligibility for a modified financial year and OUG 153 before the FC 45(21^4) transition.")
        min_d, max_d = date(2024, 1, 1), date(2032, 12, 31)
        for fld in ("pay_date", "due_date_override", "assessment_comm_date"):
            val = getattr(self, fld)
            if val is not None and (val < min_d or val > max_d):
                raise ValueError(
                    f"{fld} ({val.isoformat()}) must lie within the verified Romanian statutory holiday "
                    f"table window [2024-01-01, 2032-12-31] (Codul muncii Art. 139)."
                )
        return self


# ---------------------------------------------------------------------------
# Engine 7: cpf_prescription (RoFiscal.Procedure.CpfBridge)
# ---------------------------------------------------------------------------
class PrescriptionEventInput(FactInput):
    kind: Literal["interruption", "suspension"]
    event_date: date | None = None
    start_date: date | None = None
    end_date_excl: date | None = None

    @model_validator(mode="after")
    def _check_event_dates(self) -> "PrescriptionEventInput":
        if self.kind == "interruption" and self.event_date is None:
            raise ValueError("interruption event requires event_date.")
        if self.kind == "suspension" and (self.start_date is None or self.end_date_excl is None):
            raise ValueError("suspension event requires start_date and end_date_excl.")
        if self.kind == "suspension" and self.start_date and self.end_date_excl and self.end_date_excl <= self.start_date:
            raise ValueError("end_date_excl must be after start_date.")
        if (self.kind == "suspension" and self.event_date is not None) or (
            self.kind == "interruption" and (self.start_date is not None or self.end_date_excl is not None)
        ):
            raise ValueError("Supply only the dates applicable to the selected prescription event.")
        return self


class CpfPrescriptionInput(FactInput):
    mode: Literal["standard_5y", "criminal_10y"]
    tax_year: CalendarYear | None = Field(default=None, ge=2015, le=2030)
    offense_date: date | None = Field(default=None, description="Only for criminal_10y. Null for standard_5y.")
    has_final_criminal_judgment: bool | None = Field(
        default=None, description="Only for criminal_10y. Null for standard_5y, including explicit non-criminal cases.",
    )
    assessment_date: date
    events: list[PrescriptionEventInput] = Field(...)

    @model_validator(mode="after")
    def _check_mode(self) -> "CpfPrescriptionInput":
        if self.mode == "standard_5y":
            self.reject_fields("offense_date", "has_final_criminal_judgment")
        else:
            self.reject_fields("tax_year")
        if self.mode == "criminal_10y" and "has_final_criminal_judgment" not in self.model_fields_set:
            raise ValueError("Confirm whether there is a final criminal judgment.")
        if self.mode == "criminal_10y" and self.offense_date is None:
            raise ValueError("criminal_10y mode requires offense_date.")
        if self.mode == "standard_5y" and "tax_year" not in self.model_fields_set:
            raise ValueError("tax_year required for standard_5y")
        for event in self.events:
            start = event.event_date or event.start_date
            if start and start > self.assessment_date:
                raise ValueError("Only events that have started on or before assessment_date may be applied.")
        return self


# ---------------------------------------------------------------------------
# Engine 8: vat_housing_and_sme (RoFiscal.OtherActs.VatDirectiveBridge)
# ---------------------------------------------------------------------------
class VatHousingSmallEnterpriseInput(FactInput):
    query_kind: Literal["residential_housing", "legea_161_refund", "eu_sme_headroom", "cross_border_sme"]
    delivery_date: date | None = None
    eval_date: date | None = None
    meets_pre_aug2025_criteria: bool | None = Field(
        default=None, description="Dwelling meets the applicable area, price including land and habitability requirements."
    )
    advance_contract_date: date | None = None
    no_prior_reduced_purchase_since_2023: bool | None = None
    no_prior_reduced_purchase_since_2024: bool | None = None
    july_advance_proof: bool | None = Field(
        default=None, description="For 3–31 July 2025 contracts, proof of 20% of the VAT-exclusive value paid by 31 July 2025."
    )
    has_pre_aug2025_advance_contract: bool | None = None
    is_first_qualifying_purchase: bool | None = Field(
        default=None, description="Earliest VAT chargeable event among qualifying standard-rate purchases on 1–6 August 2026."
    )
    claim_date: date | None = None
    is_qualifying_municipality: bool | None = None
    paid_standard_21_vat: bool | None = None
    ecb_eur_ron: Decimal | None = None
    prior_year_union_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    current_year_union_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_year_ro_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    current_year_ro_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    has_confirmed_ex_identifier: bool | None = None

    @staticmethod
    def conditional_facts(get):
        return ["ecb_eur_ron"] if get("query_kind") == "eu_sme_headroom" else []

    @field_validator("delivery_date", "eval_date", "claim_date", "advance_contract_date", mode="before")
    @classmethod
    def _val_eval_date(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator(
        "meets_pre_aug2025_criteria",
        "no_prior_reduced_purchase_since_2023",
        "no_prior_reduced_purchase_since_2024",
        "july_advance_proof",
        "has_pre_aug2025_advance_contract",
        "is_first_qualifying_purchase",
        "is_qualifying_municipality",
        "paid_standard_21_vat",
        "has_confirmed_ex_identifier",
        mode="before",
    )
    @classmethod
    def _val_vat_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @field_validator("ecb_eur_ron", mode="before")
    @classmethod
    def _val_fx(cls, v: Any) -> Decimal:
        return _check_fx_4dp(v)

    @field_validator(
        "prior_year_union_eur",
        "current_year_union_eur",
        "prior_year_ro_lei",
        "current_year_ro_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @model_validator(mode="after")
    def _check_cross_border_sme_facts(self) -> "VatHousingSmallEnterpriseInput":
        if self.ecb_eur_ron is not None and self.ecb_eur_ron != Decimal("4.6480"):
            raise ValueError("Directive 2006/112/EC Art. 284(6) fixes the conversion at 4.6480 RON/EUR.")
        if self.query_kind in ("residential_housing", "legea_161_refund"):
            missing_housing = [
                fld
                for fld in (
                    "delivery_date",
                    "meets_pre_aug2025_criteria",
                    "has_pre_aug2025_advance_contract",
                )
                if getattr(self, fld) is None
            ]
            if missing_housing:
                raise fact_missing(*missing_housing)
            if (
                self.no_prior_reduced_purchase_since_2023 is True
                and self.no_prior_reduced_purchase_since_2024 is False
            ):
                raise ValueError(
                    "Contradictory reduced-rate purchase history: no_prior_reduced_purchase_since_2023=true "
                    "cannot be combined with no_prior_reduced_purchase_since_2024=false."
                )
            if (
                self.query_kind == "residential_housing"
                and self.delivery_date is not None
                and date(2025, 1, 1) <= self.delivery_date < date(2025, 8, 1)
                and self.is_qualifying_municipality is not True
                and self.meets_pre_aug2025_criteria is True
                and self.no_prior_reduced_purchase_since_2024 is None
                and self.no_prior_reduced_purchase_since_2023 is not True
            ):
                raise ValueError(
                    "residential_housing before 2025-08-01 with meets_pre_aug2025_criteria=true requires explicit "
                    "no_prior_reduced_purchase_since_2024 (or no_prior_reduced_purchase_since_2023=true) to verify "
                    "the Art. 291(2)(m) pct. 3 single-dwelling condition from 1 January 2024."
                )
            if self.no_prior_reduced_purchase_since_2024 is False:
                self.no_prior_reduced_purchase_since_2023 = False
            if self.advance_contract_date is not None:
                if (self.advance_contract_date < date(2025, 8, 1)) != self.has_pre_aug2025_advance_contract:
                    raise ValueError("The advance contract date must agree with the pre-August 2025 declaration.")
            if self.is_qualifying_municipality is None:
                raise fact_missing("is_qualifying_municipality")
            if (
                self.query_kind in ("residential_housing", "legea_161_refund")
                and self.is_qualifying_municipality is True
                and self.delivery_date is not None
                and date(2026, 8, 1) <= self.delivery_date <= date(2026, 8, 6)
                and self.paid_standard_21_vat is None
            ):
                raise ValueError(
                    f"{self.query_kind} with is_qualifying_municipality=true during the 2026-08-01..2026-08-06 "
                    "Legea 161/2026 gap requires explicit paid_standard_21_vat (true or false)."
                )
        if self.query_kind == "cross_border_sme":
            self.reject_fields("delivery_date")
            eff_date = self.eval_date
            if eff_date is None:
                raise ValueError("cross_border_sme requires explicit eval_date (YYYY-MM-DD).")
            if eff_date < date(2025, 1, 1):
                raise ValueError(
                    f"Art. 310^2 cross-border EU SME VAT scheme (Directive (EU) 2020/285) entered into force "
                    f"on 2025-01-01; date {eff_date.isoformat()} precedes its legal period."
                )
            if self.has_confirmed_ex_identifier is None:
                raise ValueError(
                    "cross_border_sme requires explicit has_confirmed_ex_identifier (true or false); "
                    "unknown EX-ID confirmation is never silently defaulted to true."
                )
            missing_turnovers = [
                fld
                for fld in (
                    "prior_year_union_eur",
                    "current_year_union_eur",
                    "prior_year_ro_lei",
                    "current_year_ro_lei",
                )
                if getattr(self, fld) is None
            ]
            if missing_turnovers:
                raise fact_missing(*missing_turnovers)
            check_union_turnover(self.prior_year_union_eur, self.prior_year_ro_lei)
            check_union_turnover(self.current_year_union_eur, self.current_year_ro_lei)
        return self


# ---------------------------------------------------------------------------
# Engine 9: corpus_lookup (RoFiscal.Resolve.Resolve + corpus13)
# ---------------------------------------------------------------------------
class CorpusLookupInput(FactInput):
    article: str = Field(..., min_length=1, max_length=12)
    paragraph: str | None = Field(default=None, min_length=1, max_length=12)
    eval_date: date
    fiscal_year_type: Literal["calendar", "modified"]
    modified_fiscal_year_start: date | None = None
    modified_fiscal_year_end_excl: date | None = None

    @staticmethod
    def conditional_facts(get):
        return ["modified_fiscal_year_start", "modified_fiscal_year_end_excl"] if get("fiscal_year_type") == "modified" else []

    @field_validator("article", "paragraph")
    @classmethod
    def _val_desig(cls, v: str | None) -> str | None:
        if v is None:
            return None
        parse_desig_to_nat(v)
        return v.strip()

    @model_validator(mode="after")
    def _check_mod_fy(self) -> "CorpusLookupInput":
        if self.article == "7" and self.paragraph is not None:
            raise ValueError("Art. 7 is organized by points. Request the whole article, including point 36.")
        if self.fiscal_year_type == "modified":
            if parse_desig_to_nat(self.article) == 4601:
                raise ValueError("Art. 46^1 uses calendar periods for credit institutions (Law 82/1991 Art. 27).")
            if self.modified_fiscal_year_start is None or self.modified_fiscal_year_end_excl is None:
                raise ValueError("modified fiscal_year_type requires modified_fiscal_year_start and modified_fiscal_year_end_excl.")
            start, end = self.modified_fiscal_year_start, self.modified_fiscal_year_end_excl
            if not start <= self.eval_date < end:
                raise ValueError("eval_date must fall within the specified fiscal year, excluding the end date.")
            if start.month == 1 or start.day != 1 or (end.year, end.month, end.day) != (start.year + 1, start.month, 1):
                raise ValueError("Modified-year lookup supports a non-calendar 12-month year of complete months.")
        elif self.modified_fiscal_year_start is not None or self.modified_fiscal_year_end_excl is not None:
            raise ValueError("Set fiscal_year_type to modified when providing fiscal-year boundaries.")
        return self


# ---------------------------------------------------------------------------
# Engine 30: norme_lookup (RoFiscal.Examples.MethodologicalNormsBridge.checkNormRef)
# ---------------------------------------------------------------------------
_HG_TITLE_ROMAN: dict[int, str] = {
    1: "Titlul I",
    2: "Titlul II",
    3: "Titlul III",
    4: "Titlul IV",
    5: "Titlul V",
    6: "Titlul VI",
    7: "Titlul VII",
    8: "Titlul VIII",
    9: "Titlul IX",
    10: "Titlul X",
}
_HG_TITLE_IDX_BY_ROMAN: dict[str, int] = {v: k for k, v in _HG_TITLE_ROMAN.items()}
_HG_POINT_KEYS_CACHE: frozenset[tuple[int, int]] | None = None


def _valid_hg_point_keys() -> frozenset[tuple[int, int]]:
    global _HG_POINT_KEYS_CACHE
    if _HG_POINT_KEYS_CACHE is None:
        raw = json.loads((ROOT / "data" / "processed" / "hg_1_2016_norme.json").read_text(encoding="utf-8"))
        keys: set[tuple[int, int]] = set()
        for pt in raw.get("points", []):
            t_idx = _HG_TITLE_IDX_BY_ROMAN.get(pt.get("title_label", ""))
            if t_idx is not None:
                keys.add((t_idx, int(pt["desig_num"])))
        _HG_POINT_KEYS_CACHE = frozenset(keys)
    return _HG_POINT_KEYS_CACHE


class MethodologicalNormsLookupInput(FactInput):
    title_idx: int = Field(
        ...,
        ge=1,
        le=10,
        description="HG nr. 1/2016 Title index (1..10 corresponding to Titlul I..X).",
    )
    point: str = Field(
        ...,
        min_length=1,
        max_length=12,
        description="HG nr. 1/2016 norm point designation (e.g. '1', '4^1', '8', '16', '36', '40^1', '79').",
    )
    target_article: str = Field(
        ...,
        min_length=1,
        max_length=12,
        description="Fiscal Code (Legea 227/2015) article designation referenced by the norm point (e.g. '18^3', '47', '120', '148', '291', '305').",
    )
    target_paragraph: str | None = Field(
        default=None,
        min_length=1,
        max_length=12,
        description="Optional Fiscal Code paragraph designation (e.g. '1', '2', '11', '5^2'); omit for article-level reference.",
    )

    @field_validator("title_idx", mode="before")
    @classmethod
    def _strict_title_idx(cls, v: Any) -> int:
        if isinstance(v, bool) or not isinstance(v, int):
            raise ValueError("title_idx must be a JSON integer between 1 and 10.")
        return v

    @field_validator("target_paragraph", mode="before")
    @classmethod
    def _empty_para_to_none(cls, v: Any) -> Any:
        if isinstance(v, str) and not v.strip():
            return None
        return v

    @field_validator("point", "target_article", "target_paragraph")
    @classmethod
    def _val_desig(cls, v: str | None) -> str | None:
        if v is None:
            return None
        parse_desig_to_nat(v)
        return v.strip()

    @model_validator(mode="after")
    def _check_point_exists(self) -> "MethodologicalNormsLookupInput":
        point_nat = parse_desig_to_nat(self.point)
        if (self.title_idx, point_nat) not in _valid_hg_point_keys():
            roman = _HG_TITLE_ROMAN.get(self.title_idx, f"Titlul {self.title_idx}")
            raise ValueError(f"HG nr. 1/2016 has no {roman} pct. {self.point}.")
        return self


# ---------------------------------------------------------------------------
# Engine 10: title6_nonresidents (RoFiscal.Articles.TitleVI.evalTitleVI)
# ---------------------------------------------------------------------------

class Title6NonResidentsInput(WithholdingEvidence):
    income_kind: Literal[
        "dividend",
        "interest",
        "royalties",
        "services_in_romania",
        "gambling",
        "prizes",
    ]
    beneficiary_kind: Literal["legal_person", "natural_person"]
    residence_zone: Literal["eu_member_state", "eea_member_state", "third_country"]
    gross_amount_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    payment_date: date
    dividend_distribution_date: date | None = None
    gambling_location: Literal["romania", "abroad"] | None = None
    romanian_prize_pool: bool | None = None
    residence_has_treaty: bool | None = None
    residence_state_has_eoi: bool | None = None
    is_negative_interest: bool = False
    treaty_cap_confirmed: bool | None = Field(
        default=None, description="A documented, applicable treaty ceiling after protocols and all eligibility tests."
    )
    treaty_rate_pct: Decimal | None = Field(default=None, ge=0, lt=100)
    has_tax_residency_cert: bool = Field(
        ..., description="Document formally valid, covering and presented by the initial withholding event."
    )
    eu_parent_sub_met: bool | None = None
    eu_interest_royalties_met: bool | None = None
    @property
    def payer_bears_tax_gross_up(self):
        return self.amount_basis == "guaranteed_net"

    @staticmethod
    def conditional_facts(get):
        income = get("income_kind")
        needed = ["amount_basis", "residence_has_treaty", "residence_state_has_eoi"]
        if income == "dividend":
            needed.extend(("dividend_distribution_date", "is_interim_dividend", "payer_fiscal_year_start", "payer_fiscal_year_end_exclusive"))
        if get("treaty_rate_pct") is not None:
            needed.append("treaty_cap_confirmed")
        if get("residence_zone") in ("eu_member_state", "eea_member_state") and get("beneficiary_kind") == "legal_person":
            if income == "dividend":
                needed.append("eu_parent_sub_met")
            if income in ("interest", "royalties") and get("residence_zone") == "eu_member_state":
                needed.append("eu_interest_royalties_met")
        return needed

    @field_validator("dividend_distribution_date", mode="before")
    @classmethod
    def _val_opt_dist_date(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("interim_dividend_fiscal_year_start_year", mode="before")
    @classmethod
    def _val_opt_fy_year(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("gross_amount_lei", mode="before")
    @classmethod
    def _val_gross(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator("treaty_rate_pct", mode="before")
    @classmethod
    def _val_dtt_rate(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @model_validator(mode="after")
    def _check_t6_bounds(self) -> "Title6NonResidentsInput":
        if self.payment_date < date(2024, 1, 1) or self.payment_date > date(2032, 12, 31):
            raise ValueError("payment_date must be between 2024-01-01 and 2032-12-31.")
        self.validate_withholding(
            self.income_kind, self.beneficiary_kind, self.payment_date, self.dividend_distribution_date,
            self.gross_amount_lei, self.payer_bears_tax_gross_up, self.eu_parent_sub_met,
            self.eu_interest_royalties_met, self.residence_zone == "eea_member_state",
            self.residence_zone == "eu_member_state",
        )
        if self.income_kind == "gambling":
            if self.gambling_location is None:
                raise ValueError("gambling_location required. Romanian play is assessed under Title IV.")
            if self.beneficiary_kind != "natural_person":
                raise ValueError("A gambling payout requires a natural-person beneficiary.")
            if self.gambling_location == "abroad" and self.romanian_prize_pool is None:
                raise ValueError("Foreign gambling requires romanian_prize_pool.")
        if self.treaty_rate_pct is not None and self.residence_has_treaty is False:
            raise ValueError("A treaty rate conflicts with residence_has_treaty=false.")
        if self.is_negative_interest and self.income_kind != "interest":
            raise ValueError("Negative-interest treatment applies only to interest.")
        if self.treaty_cap_confirmed and self.treaty_rate_pct is None:
            raise fact_missing("treaty_rate_pct")
        if self.treaty_rate_pct is not None and not self.has_tax_residency_cert:
            raise ValueError("A treaty rate requires the residence certificate.")
        return self


# ---------------------------------------------------------------------------
# Engine 11: title7_vat_operations (RoFiscal.Articles.TitleVII)
# ---------------------------------------------------------------------------
VatTerritory = Literal["romania", "other_eu", "non_eu"]


class Title7VatOperationsInput(FactInput):
    query_kind: Literal["cash_accounting", "domestic_reverse_charge", "vehicle_vat_deduction", "service_place"]
    SERVICE_FIELDS: ClassVar = {
        "service_kind", "supplier_territory", "customer_territory", "customer_vat_status",
        "service_territory", "hire_days", "single_eu_establishment", "oss_destination_option",
        "prior_oss_total_lei", "current_oss_total_lei",
    }
    service_kind: Literal[
        "general", "consulting", "immovable_property", "restaurant", "onboard_eu_catering",
        "physical_admission", "virtual_event", "passenger_transport", "land_vehicle_hire", "electronic",
    ] | None = None
    supplier_territory: VatTerritory | None = None
    customer_territory: VatTerritory | None = None
    customer_vat_status: Literal["taxable", "registered_non_taxable", "non_taxable"] | None = None
    service_territory: VatTerritory | None = Field(default=None, description=(
        "Location of the property, restaurant, event, single-territory route or vehicle handover. "
        "For catering on an intra-EU leg use the place of departure."
    ))
    hire_days: int | None = Field(default=None, ge=1, le=36500, strict=True)
    single_eu_establishment: bool | None = None
    oss_destination_option: bool | None = None
    prior_oss_total_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    current_oss_total_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)

    # Cash accounting (Art. 282 & OUG 8/2026 Art. 9)
    eval_date: date | None = None
    already_applying_cash: bool | None = None
    prior_year_turnover_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    current_year_turnover_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fiscal_period: Literal["monthly", "quarterly"] = "monthly"
    crossing_date: date | None = None
    entry_route: Literal[
        "existing_registrant",
        "in_year_at_registration",
        "in_year_later",
    ] = "existing_registrant"
    established_in_romania: bool | None = None
    registered_art316: bool | None = None
    in_single_vat_group: bool | None = None
    # Domestic reverse charge (Art. 331)
    chargeability_date: date | None = None
    category: Literal[
        "cereals",
        "timber",
        "waste",
        "electronics_mobile_pc",
        "buildings_land",
        "electricity_trader",
        "natural_gas_trader",
    ] | None = None
    invoice_base_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    supplier_registered_art316: bool | None = None
    buyer_registered_art316: bool | None = None
    place_in_romania: bool | None = None
    taxable_operation: bool | None = Field(default=None, description="For real estate, taxable by law or by effective option under Art. 292(3).")
    electronics_kind: Literal["mobile_phone", "integrated_circuit", "console_tablet_laptop", "desktop_pc"] | None = None
    trader_route: Literal["annual_list", "electricity_market_operator", "gas_market_counterparty", "first_year"] | None = None
    trader_licence: bool | None = None
    trader_declaration: bool | None = None
    buyer_on_anaf_trader_list: bool | None = None

    # Art. 298. A car taken on lease is not by itself a leasing service supplied to someone else.
    input_vat_lei: Decimal | None = Field(
        default=None, ge=0, le=MAX_MONEY_LEI,
        description="VAT on the invoice, never the gross or net lease payment. Null for a percentage only.",
    )
    vehicle_mass_kg: int | None = Field(default=None, ge=1, le=100000, strict=True)
    vehicle_seats: int | None = Field(default=None, ge=1, le=200, strict=True)
    vehicle_vat_activity: Literal[
        "ordinary", "emergency_security_courier", "sales_purchasing_agent", "paid_passenger_taxi",
        "paid_service_driving_school", "rental_or_leasing_provider", "goods_for_resale",
    ] | None = Field(default=None, description=(
        "Taxpayer's actual use. Ordinary use includes driving a leased company car. "
        "Only a business supplying the vehicle to others for rent or lease is a rental_or_leasing_provider. "
        "If use is unstated leave null."
    ))
    exclusive_business_use: bool | None = None
    document_held_art299: bool | None = None
    pro_rata_pct: int | None = Field(default=None, ge=0, le=100, strict=True, description=(
        "General input VAT entitlement BEFORE the vehicle limit. 100 for full entitlement, 0 for no right. "
        "Never infer it from VAT registration, business mileage, or the vehicle cap."
    ))
    agent_already_has_exempt_vehicle: bool | None = None

    VEHICLE_FIELDS: ClassVar = {
        "input_vat_lei", "vehicle_mass_kg", "vehicle_seats", "vehicle_vat_activity", "exclusive_business_use",
        "document_held_art299", "pro_rata_pct", "agent_already_has_exempt_vehicle",
    }

    @staticmethod
    def conditional_facts(get):
        # Before coverage Lean answers from the governing date alone, so no other fact is asked.
        day_field = "chargeability_date" if get("query_kind") == "domestic_reverse_charge" else "eval_date"
        if vat_dated_before_coverage(_excise_date(get(day_field))):
            return [day_field]
        if get("query_kind") == "service_place":
            fields = ["eval_date", "service_kind", "supplier_territory", "customer_territory"]
            service = get("service_kind")
            if service in ("general", "consulting", "electronic"):
                fields.append("customer_vat_status")
            elif service == "land_vehicle_hire":
                fields.extend(("hire_days", "service_territory"))
            elif service and service != "virtual_event":
                fields.append("service_territory")
            if (service == "electronic" and get("customer_vat_status") == "non_taxable"
                    and {get("supplier_territory"), get("customer_territory")} == {"romania", "other_eu"}):
                fields.append("single_eu_establishment")
                if get("single_eu_establishment") is not False:
                    fields.append("oss_destination_option")
                    if get("oss_destination_option") is not True:
                        fields.extend(("prior_oss_total_lei", "current_oss_total_lei"))
            return fields
        if get("query_kind") == "vehicle_vat_deduction":
            required = ["eval_date", "vehicle_mass_kg", "vehicle_seats", "vehicle_vat_activity", "document_held_art299"]
            if get("document_held_art299") is not False:
                required.append("pro_rata_pct")
            return required
        if get("query_kind") == "cash_accounting":
            return [
                "eval_date", "prior_year_turnover_lei", "current_year_turnover_lei", "already_applying_cash",
                "established_in_romania", "registered_art316", "in_single_vat_group",
            ]
        if get("query_kind") != "domestic_reverse_charge":
            return []
        required = [
            "chargeability_date", "category", "invoice_base_lei", "place_in_romania", "taxable_operation",
            "supplier_registered_art316", "buyer_registered_art316",
        ]
        if get("category") == "electronics_mobile_pc":
            required.append("electronics_kind")
        if get("category") in ("electricity_trader", "natural_gas_trader"):
            required.append("trader_route")
        if get("trader_route") == "first_year":
            required.extend(["trader_licence", "trader_declaration"])
        elif get("trader_route") == "annual_list":
            required.append("buyer_on_anaf_trader_list")
        return required

    @model_serializer(mode="wrap")
    def _query_inputs(self, handler):
        inputs = handler(self)
        if self.query_kind == "service_place":
            return {k: v for k, v in inputs.items() if v is not None and
                    (k in self.SERVICE_FIELDS or k in ("query_kind", "eval_date"))}
        for key in self.SERVICE_FIELDS:
            inputs.pop(key, None)
        if self.query_kind == "vehicle_vat_deduction":
            if self.vehicle_vat_activity != "sales_purchasing_agent":
                inputs.pop("agent_already_has_exempt_vehicle", None)
            return {k: v for k, v in inputs.items() if k in self.VEHICLE_FIELDS or k in ("query_kind", "eval_date")}
        return {k: v for k, v in inputs.items() if k not in self.VEHICLE_FIELDS}

    @field_validator(
        "prior_year_turnover_lei",
        "current_year_turnover_lei",
        "invoice_base_lei",
        "input_vat_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @field_validator("eval_date", "chargeability_date", "crossing_date", mode="before")
    @classmethod
    def _val_opt_date(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator(
        "buyer_on_anaf_trader_list", "already_applying_cash", "established_in_romania", "registered_art316",
        "in_single_vat_group", "taxable_operation", "place_in_romania", "supplier_registered_art316",
        "buyer_registered_art316", "trader_licence", "trader_declaration", "exclusive_business_use",
        "document_held_art299", "agent_already_has_exempt_vehicle", mode="before",
    )
    @classmethod
    def _val_trader_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_t7_required(self) -> "Title7VatOperationsInput":
        # Before coverage Lean answers from the governing date alone, so no other fact is checked.
        day = self.chargeability_date if self.query_kind == "domestic_reverse_charge" else self.eval_date
        if vat_dated_before_coverage(day):
            return self
        if self.query_kind == "service_place":
            allowed = {"query_kind", *self.conditional_facts(vars(self).get)}
            self.reject_fields(*(self.model_fields_set - allowed))
            if self.service_kind == "electronic" and self.supplier_territory == self.customer_territory == "other_eu":
                raise ValueError("Electronic services between two unspecified EU states are outside this calculation.")
            return self
        self.reject_fields(*self.SERVICE_FIELDS)
        if self.query_kind == "vehicle_vat_deduction":
            self.reject_fields(*(self.model_fields_set - self.VEHICLE_FIELDS - {"query_kind", "eval_date"}))
            if self.vehicle_vat_activity != "sales_purchasing_agent":
                self.reject_fields("agent_already_has_exempt_vehicle")
            return self
        self.reject_fields(*self.VEHICLE_FIELDS)
        if self.crossing_date:
            if self.query_kind != "cash_accounting" or not self.already_applying_cash:
                raise ValueError("A crossing requires an existing cash accounting registration.")
            if self.crossing_date.year != self.eval_date.year:
                if self.crossing_date.year != self.eval_date.year - 1 or self.crossing_date.month < 10:
                    raise ValueError("Only a final-quarter crossing can carry an exit into the following year.")
        if self.category not in ("electricity_trader", "natural_gas_trader"):
            self.reject_fields("trader_route")
        if self.trader_route == "electricity_market_operator" and self.category != "electricity_trader":
            raise ValueError("The electricity market route requires electricity.")
        if self.trader_route == "gas_market_counterparty" and self.category != "natural_gas_trader":
            raise ValueError("The gas counterparty route requires natural gas.")
        if self.trader_route != "first_year":
            self.reject_fields("trader_licence", "trader_declaration")
        if self.trader_route != "annual_list":
            self.reject_fields("buyer_on_anaf_trader_list")
        return self


# ---------------------------------------------------------------------------
# Engine 12: title8_excises (RoFiscal.Articles.TitleVIII)
# ---------------------------------------------------------------------------
ENERGY_QUANTITY_FIELDS = {
    "unleaded_petrol": "quantity_litres", "diesel": "quantity_litres",
    "commercial_electricity": "quantity_mwh", "noncommercial_electricity": "quantity_mwh",
    "natural_gas_commercial": "quantity_gj", "lpg_motor": "quantity_tonnes",
}
ENERGY_EXCISE_PRODUCTS = frozenset(ENERGY_QUANTITY_FIELDS)
TRAVELER_EXCISE_PRODUCTS = frozenset({"heated_tobacco", "chewing_tobacco", "nasal_tobacco"})


def _excise_date(value: Any) -> date | None:
    if isinstance(value, date):
        return value
    try:
        return date.fromisoformat(value)
    except (TypeError, ValueError):
        return None


def _warehouse_facts(get) -> list[str]:
    fields = ["eval_date", "warehouse_status"]
    if get("warehouse_status") == "initial_pending":
        return [*fields, "warehouse_application_date"]
    if get("warehouse_status") != "issued":
        return fields
    fields.extend(["warehouse_start", "warehouse_end", "warehouse_matches"])
    today, first, last = (_excise_date(get(key)) for key in ("eval_date", "warehouse_start", "warehouse_end"))
    if not today or not first or not last or get("warehouse_matches") is False or today < first:
        return fields
    start = date(2026, 3, 31)
    if first < start <= today and (last >= start or get("ordinary_renewal") == "pending"):
        fields.append("reauthorization_2026")
        status = get("reauthorization_2026")
        if last >= start and (status in (None, "pending", "decided") or (
            status == "not_filed" and today >= date(2026, 6, 1)
        )):
            return fields
    if today > last:
        fields.append("ordinary_renewal")
        if get("ordinary_renewal") in ("pending", "decided"):
            fields.append("renewal_filed_date")
    return fields


def _operator_guarantee_facts(get) -> list[str]:
    fields = ["eval_date", "excise_role"]
    role = get("excise_role")
    day = _excise_date(get("eval_date"))
    if not role or not day:
        return fields
    warehouse = role in ("fiscal_warehouse", "reserve_only")
    if (warehouse and day >= date(2026, 3, 31)) or (role == "registered_consignee" and day >= date(2025, 2, 1)):
        fields.append("high_fiscal_risk")
        if get("high_fiscal_risk") is True:
            return [*fields, "shipment_excise_lei", "assessed_damage_lei"]
        if get("high_fiscal_risk") is None:
            return fields
    if role != "reserve_only":
        fields.append("standard_guarantee_lei")
    return fields


class Title8ExcisesInput(FactInput):
    query_kind: Literal[
        "energy_excise_rate", "traveler_personal_limit", "alcohol_excise", "cigarette_excise",
        "energy_excise", "other_tobacco_excise", "nonharmonized_excise", "nonharmonized_payment",
        "small_producer_excess", "excise_relief", "warehouse_permit", "operator_guarantee",
        "production_guarantee", "nonharmonized_guarantee",
    ]
    RATE_AND_TRAVEL_FIELDS: ClassVar = {
        "query_kind", "eval_date", "product", "diesel_market", "from_eu_member_state",
        "is_occasional_personal_transport", "grams", "sticks",
    }
    tobacco_treatment: Literal[
        "standard_release", "confiscated_unknown_price", "medical_without_tobacco", "scientific_quality_test",
    ] | None = Field(default=None, description="Treatment of a release for consumption. Confiscation applies only to cigarettes with no known price.")
    cigarette_packs: int | None = Field(default=None, gt=0, le=1000000000, description="For a per-pack calculation the server proposes one pack.")
    rolls_per_pack: int | None = Field(default=None, gt=0, le=1000, description="The ordinary pack proposal uses 20 cigarettes unless otherwise stated.")
    roll_length_mm: int | None = Field(default=None, gt=0, le=1000, description="Tobacco roll alone, excluding the filter and mouthpiece. Never assume a length.")
    retail_price_per_pack_lei: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI, decimal_places=2)
    cigarette_specific_excise_per_1000_lei: Decimal | None = Field(
        default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=3,
        description="Art. 343(5) specific excise per 1,000 cigarettes. Only for a day with no published order of the minister of finance.",
    )
    tobacco_kind: Literal["cigars_and_cigarillos", "fine_cut", "other_smoking"] | None = None
    cigar_count: int | None = Field(default=None, gt=0, le=1000000000)
    quantity_litres: Decimal | None = Field(
        default=None, gt=0, le=1000000000, decimal_places=3,
        description="Fuel or beverage volume in litres as stated. For beverages use only one of quantity_litres and quantity_hl.",
    )
    measured_at_15c: bool | None = None
    excise_cpi_factor: Decimal | None = Field(
        default=None, gt=0, le=100, decimal_places=4,
        description="Art. 342(1) consumer price factor of the year. Only where the factor of the year is not stored or not published.",
    )
    quantity_tonnes: Decimal | None = Field(default=None, gt=0, le=10000000, decimal_places=4)
    quantity_mwh: Decimal | None = Field(default=None, gt=0, le=10000000, decimal_places=4)
    quantity_gj: Decimal | None = Field(default=None, gt=0, le=10000000, decimal_places=4)
    ordinary_energy_supply: bool | None = Field(default=None, description=(
        "Taxable fuel release or final electricity or natural gas supply with no exemption or exclusion."
    ))
    nonharmonized_operation: Literal[
        "eu_acquisition", "import_release", "domestic_sale", "unsold", "export_outside_eu", "eu_delivery",
        "withdrawal_or_return",
    ] | None = None
    nonharmonized_product: Literal[
        "vaping_liquid", "heated_tobacco", "substitute", "mixed_refill", "nicotine_pouches", "chewing_or_nasal",
        "soft_drink",
    ] | None = Field(
        default=None, description="For nonharmonized_excise amounts only. Payment timing needs just the event and date."
    )
    liquid_ml: Decimal | None = Field(default=None, ge=0, le=1000000000, decimal_places=4)
    heated_tobacco_g: Decimal | None = Field(default=None, ge=0, le=1000000000, decimal_places=3)
    substitute_g: Decimal | None = Field(default=None, ge=0, le=1000000000, decimal_places=3)
    pouch_substrate_g: Decimal | None = Field(default=None, gt=0, le=1000000000, decimal_places=3)
    stamps_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    sugar_g_per_100_ml: Decimal | None = Field(default=None, ge=0, le=100, decimal_places=4)
    sugar_source: Literal["added_by_producer", "naturally_occurring", "added_at_service"] | None = None
    production_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    pure_alcohol_hl: Decimal | None = Field(
        default=None, gt=0, le=10000000, decimal_places=4,
        description="Annual output of a small distillery in hl of pure alcohol. Use alcohol_product=ethyl_alcohol.",
    )
    excise_relief_kind: Literal["refund", "remission"] | None = None
    excise_relief_ground: Literal[
        "recycled_energy", "withdrawn_alcohol_tobacco", "export_or_delivery", "warehouse_return",
        "nonharmonized_return", "nonharmonized_withdrawal", "nonharmonized_warehouse",
    ] | None = None
    excise_claim_eligible: bool | None = None
    excise_claim_in_time: bool | None = None
    requested_excise_lei: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI, decimal_places=2)
    refunded_excise_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    paid_excise_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    unpaid_excise_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    annual_excise_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    clean_months: int | None = Field(default=None, ge=0, le=1200)
    production_category: Literal[
        "beerStandard", "beerSmallBrewery", "beerMicroBreweryMax5kHl", "wineMax5kHl", "wine5kTo10kHl",
        "wineOver10kHl", "fermentedMax1kHl", "fermented1kTo5kHl", "fermentedOver5kHl", "intermediateMax5kHl",
        "intermediateOver5kHl", "spiritsMax100HlPure", "spirits101To1kHlPure", "spirits1kTo5kHlPure",
        "spiritsOver5kHlPure", "smallDistillery", "manufacturedTobacco", "energyNonLpgMax10kTonnes",
        "energyNonLpg10kTo40kTonnes", "energyNonLpgOver40kTonnes", "lpgProduction", "biofuelsExclusive",
    ] | None = Field(default=None, description="For production_guarantee only. For annual excess use alcohol_product.")
    excise_role: Literal[
        "fiscal_warehouse", "reserve_only", "registered_consignee", "registered_consignor", "authorized_importer",
    ] | None = Field(default=None, description="Role for operator_guarantee only.")
    high_fiscal_risk: bool | None = None
    standard_guarantee_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    shipment_excise_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    assessed_damage_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2,
                                               description="Damage assessed by ANAF. Never infer zero.")
    warehouse_status: Literal["issued", "refused", "revoked", "initial_pending"] | None = None
    warehouse_matches: bool | None = None
    warehouse_application_date: date | None = None
    warehouse_start: date | None = None
    warehouse_end: date | None = None
    ordinary_renewal: Literal["not_filed", "pending", "decided"] | None = None
    renewal_filed_date: date | None = None
    reauthorization_2026: Literal["outside_scope", "exception", "not_filed", "pending", "decided"] | None = Field(
        default=None, description="OUG 89/2025 Art. V status. Timely reapplication means 31 March to 31 May 2026."
    )
    alcohol_product: Literal[
        "beer", "still_wine", "sparkling_wine", "intermediate", "ethyl_alcohol",
        "fermented_still", "fermented_sparkling", "special_still_recipe", "sparkling_apple_pear_cider",
    ] | None = Field(default=None, description=(
        "Use special_still_recipe only for confirmed Art. 351 qualifying still cider, mead or forest fruit recipes. "
        "Use sparkling_apple_pear_cider only for confirmed Art. 351(5) cider at 3 bar or more. "
        "Leave null if the product classification is unclear."
    ))
    quantity_hl: Decimal | None = Field(default=None, gt=0, le=10000000, decimal_places=4,
                                        description="Hectolitres of product. 100 litres = 1 hl.")
    plato_degrees: Decimal | None = Field(default=None, gt=0, le=100, decimal_places=2)
    alcohol_pct: Decimal | None = Field(default=None, gt=0, le=100, decimal_places=2)
    standard_commercial_release: bool | None = Field(default=None, description=(
        "Commercial release from duty suspension at the standard rate, without exemption or reduced producer rate."
    ))
    eval_date: date | None = None
    product: Literal[
        "unleaded_petrol",
        "diesel",
        "commercial_electricity",
        "noncommercial_electricity",
        "natural_gas_commercial",
        "lpg_motor",
        "heated_tobacco",
        "chewing_tobacco",
        "nasal_tobacco",
    ] | None = None
    diesel_market: Literal["unknown", "domestic_standard", "other_diesel"] | None = None
    from_eu_member_state: bool | None = Field(
        default=None, description="Traveler origin only. For a commercial EU acquisition use nonharmonized_operation."
    )
    is_occasional_personal_transport: bool | None = None
    grams: Decimal | None = Field(default=None, ge=0, le=Decimal("1000000"), decimal_places=4)
    sticks: int | None = Field(default=None, ge=0, le=1000000)

    @staticmethod
    def conditional_facts(get):
        if get("query_kind") == "warehouse_permit":
            return _warehouse_facts(get)
        if get("query_kind") == "operator_guarantee":
            return _operator_guarantee_facts(get)
        if get("query_kind") == "production_guarantee":
            return ["production_category", "annual_excise_lei", "clean_months"]
        if get("query_kind") == "nonharmonized_guarantee":
            return ["annual_excise_lei"]
        if get("query_kind") == "excise_relief":
            fields = ["excise_relief_kind", "excise_relief_ground", "requested_excise_lei",
                      "excise_claim_eligible", "excise_claim_in_time"]
            if get("excise_relief_kind") == "refund":
                fields.extend(["paid_excise_lei", "refunded_excise_lei"])
            elif get("excise_relief_kind") == "remission":
                fields.append("unpaid_excise_lei")
            return fields
        if get("query_kind") == "cigarette_excise":
            fields = ["eval_date", "tobacco_treatment"]
            if get("tobacco_treatment") in ("standard_release", "confiscated_unknown_price"):
                fields.extend(["roll_length_mm", "cigarette_packs", "rolls_per_pack"])
            if get("tobacco_treatment") == "standard_release":
                fields.append("retail_price_per_pack_lei")
            return fields
        if get("query_kind") == "other_tobacco_excise":
            fields = ["eval_date", "tobacco_kind", "tobacco_treatment"]
            if get("tobacco_kind"):
                fields.append("cigar_count" if get("tobacco_kind") == "cigars_and_cigarillos" else "grams")
            return fields
        if get("query_kind") == "energy_excise":
            fields = ["eval_date", "product", "ordinary_energy_supply"]
            quantity = ENERGY_QUANTITY_FIELDS.get(get("product"))
            if quantity:
                fields.append(quantity)
            if quantity == "quantity_litres":
                fields.append("measured_at_15c")
            if get("product") == "diesel":
                fields.append("diesel_market")
            return fields
        if get("query_kind") == "nonharmonized_payment":
            return ["eval_date", "nonharmonized_operation"]
        volume = "quantity_litres" if get("quantity_litres") is not None else "quantity_hl"
        if get("query_kind") == "nonharmonized_excise":
            kind = get("nonharmonized_product")
            fields = ["eval_date", "nonharmonized_operation", "nonharmonized_product"]
            fields.extend({
                "vaping_liquid": ["liquid_ml"], "heated_tobacco": ["heated_tobacco_g"],
                "substitute": ["substitute_g"], "mixed_refill": ["liquid_ml", "heated_tobacco_g", "substitute_g"],
                "nicotine_pouches": ["pouch_substrate_g"], "chewing_or_nasal": ["grams"],
                "soft_drink": [volume, "sugar_source", "sugar_g_per_100_ml"],
            }.get(kind, []))
            taxable = get("nonharmonized_operation") in ("eu_acquisition", "import_release", "domestic_sale")
            if taxable and (kind in ("heated_tobacco", "chewing_or_nasal") or (
                kind == "mixed_refill" and _safe_pos_decimal(get("heated_tobacco_g"))
            )):
                fields.append("stamps_lei")
            return fields
        if get("query_kind") in ("alcohol_excise", "small_producer_excess"):
            excess = get("query_kind") == "small_producer_excess"
            fields = ["production_year"] if excess else ["eval_date", "standard_commercial_release"]
            fields.append("alcohol_product")
            if excess and get("alcohol_product") == "ethyl_alcohol":
                return [*fields, "pure_alcohol_hl"]
            if not excess or get("alcohol_product"):
                fields.append(volume)
            if get("alcohol_product") == "beer":
                fields.append("plato_degrees")
            if get("alcohol_product") in (
                "ethyl_alcohol", "fermented_still", "fermented_sparkling", "special_still_recipe",
                "sparkling_apple_pear_cider",
            ):
                fields.append("alcohol_pct")
            return fields
        return ["diesel_market"] if get("product") == "diesel" else []

    @field_validator("eval_date", "grams", "sticks", mode="before")
    @classmethod
    def _optional_measure_or_date(cls, v: Any) -> Any:
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("from_eu_member_state", "is_occasional_personal_transport", mode="before")
    @classmethod
    def _val_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_serializer(mode="wrap")
    def _query_inputs(self, handler):
        inputs = handler(self)
        if self.query_kind in ("energy_excise_rate", "traveler_personal_limit"):
            return {k: v for k, v in inputs.items() if k in self.RATE_AND_TRAVEL_FIELDS}
        if self.query_kind in ("nonharmonized_payment", "nonharmonized_excise"):
            # The transaction already establishes origin. The deadline is independent of product.
            inputs.pop("from_eu_member_state", None)
            if self.query_kind == "nonharmonized_payment":
                inputs.pop("nonharmonized_product", None)
        return {k: v for k, v in inputs.items() if v is not None}

    @model_validator(mode="after")
    def _check_t8_product(self) -> "Title8ExcisesInput":
        if self.query_kind == "cigarette_excise":
            allowed = {"query_kind", "cigarette_packs", "rolls_per_pack", "roll_length_mm", *self.conditional_facts(vars(self).get)}
            if self.tobacco_treatment == "standard_release":
                allowed.add("cigarette_specific_excise_per_1000_lei")
            self.reject_fields(*(self.model_fields_set - allowed))
            return self
        if self.query_kind not in ("energy_excise_rate", "traveler_personal_limit"):
            allowed = {"query_kind", *self.conditional_facts(vars(self).get)}
            if self.query_kind == "energy_excise":
                allowed.add("excise_cpi_factor")
            if self.query_kind != "energy_excise" and "quantity_litres" in allowed and self.quantity_hl is not None:
                if self.quantity_litres != 100 * self.quantity_hl:
                    raise fact_conflict("The litres and hectolitres describe different volumes.",
                                        "Cantitățile în litri și hectolitri nu corespund.")
                self.quantity_hl = None
            if self.query_kind in ("nonharmonized_payment", "nonharmonized_excise"):
                if self.query_kind == "nonharmonized_payment":
                    allowed.add("nonharmonized_product")
                if (self.nonharmonized_operation, self.from_eu_member_state) in (
                    ("eu_acquisition", True), ("import_release", False)
                ):
                    allowed.add("from_eu_member_state")
            self.reject_fields(*(self.model_fields_set - allowed))
            if self.query_kind == "warehouse_permit":
                if self.warehouse_application_date and self.warehouse_application_date > self.eval_date:
                    raise fact_conflict("The initial application cannot be in the future.",
                                        "Cererea inițială nu poate fi în viitor.")
                if self.renewal_filed_date and self.renewal_filed_date > self.eval_date:
                    raise fact_conflict("The renewal cannot have been filed after the assessment date.",
                                        "Cererea de reînnoire nu poate fi depusă după data evaluării.")
            if self.query_kind == "alcohol_excise" and not self.standard_commercial_release:
                raise ValueError("Only ordinary commercial releases at standard rates are covered.")
            if self.query_kind == "energy_excise" and (
                self.product not in ENERGY_EXCISE_PRODUCTS or not self.ordinary_energy_supply
            ):
                raise fact_conflict("Choose a taxable energy supply without relief.",
                                    "Alege o livrare de energie impozabilă fără scutiri.")
            if self.query_kind == "other_tobacco_excise" and self.tobacco_treatment == "confiscated_unknown_price":
                raise fact_conflict("The unknown retail price rule applies only to cigarettes.",
                                    "Regula prețului necunoscut se aplică doar țigaretelor.")
            if self.query_kind in ("other_tobacco_excise", "nonharmonized_excise"):
                if self.nonharmonized_product == "mixed_refill" and self.eval_date < date(2026, 2, 2):
                    raise fact_conflict("The mixed refill rule applies from 2 February 2026.",
                                        "Regula rezervelor mixte se aplică de la 2 februarie 2026.")
                components = (self.liquid_ml, self.heated_tobacco_g, self.substitute_g, self.grams)
                required = 2 if self.nonharmonized_product == "mixed_refill" else 1
                if any(v is not None for v in components) and sum(_safe_pos_decimal(v) for v in components) < required:
                    raise fact_conflict("Enter positive quantities for the product components. A mix needs at least two.",
                                        "Indică valori pozitive pentru componente. Un amestec are cel puțin două.")
            return self
        self.reject_fields(*(self.model_fields_set - self.RATE_AND_TRAVEL_FIELDS))
        if self.query_kind == "energy_excise_rate":
            if self.eval_date is None:
                raise ValueError("energy_excise_rate requires explicit eval_date (YYYY-MM-DD).")
            if self.product is None:
                raise ValueError(
                    f"energy_excise_rate requires explicit product ({sorted(ENERGY_EXCISE_PRODUCTS)}); "
                    f"omitted product is never silently defaulted to diesel."
                )
            if self.product not in ENERGY_EXCISE_PRODUCTS:
                raise ValueError(
                    f"product={self.product!r} is not valid for energy_excise_rate; "
                    f"expected one of {sorted(ENERGY_EXCISE_PRODUCTS)}."
                )
        else:
            if self.product is None:
                raise ValueError(
                    f"traveler_personal_limit requires explicit product ({sorted(TRAVELER_EXCISE_PRODUCTS)}); "
                    f"omitted product is never silently defaulted to heated_tobacco."
                )
            if self.product not in TRAVELER_EXCISE_PRODUCTS:
                raise ValueError(
                    f"product={self.product!r} is not valid for traveler_personal_limit; "
                    f"expected one of {sorted(TRAVELER_EXCISE_PRODUCTS)}."
                )
            self.reject_fields("eval_date")
            if self.product != "heated_tobacco":
                self.reject_fields("sticks")
            missing_t = [
                fld
                for fld in ("from_eu_member_state", "is_occasional_personal_transport", "grams")
                if getattr(self, fld) is None
            ]
            if self.product == "heated_tobacco" and self.sticks is None:
                missing_t.append("sticks")
            if self.from_eu_member_state is False:
                raise ValueError("Art. 448^3 covers transport from another EU member state only.")
            if self.product == "heated_tobacco" and self.sticks is not None and self.grams is not None:
                if (self.grams > 250) != (self.sticks > 800):
                    raise ValueError("Art. 448^3 limits disagree. The product form requires separate review.")
            if missing_t:
                raise fact_missing(*missing_t)
        return self


# ---------------------------------------------------------------------------
# Engine 13: title9_10_local_construction (RoFiscal.Articles.TitleIX_X)
# ---------------------------------------------------------------------------
class Title910LocalConstructionInput(FactInput):
    HOME_FIELDS: ClassVar = ("home_sqm", "home_area_basis", "home_fabric", "home_utilities", "home_effective_year", "home_case")
    PLOT_FIELDS: ClassVar = ("plot_sqm", "plot_with_buildings")
    PROPERTY_FIELDS: ClassVar = ("property_kind", "property_city", "fiscal_zone", "property_eligible")

    query_kind: Literal[
        "vehicle_tax_2026",
        "property_tax_2026",
        "mixed_building_2026",
        "company_building_2026",
        "company_revaluation_2026",
        "building_instalments_2026",
        "construction_tax_title_x",
    ]
    REVALUATION_FIELDS: ClassVar = {"prior_valuation_year", "valuation_reference_year", "valuation_filed_date"}
    COMPANY_FIELDS: ClassVar = {
        *REVALUATION_FIELDS, "company_building_use", "company_base_lei", "company_residential_lei",
        "company_agricultural_lei", "company_building_status", "valuation_notice_received", "valuation_notice_date",
    }
    EXEMPTION_DOCUMENT_FIELDS: ClassVar = {"exemption_documents_issued_date", "exemption_documents_lodged_date"}
    company_building_use: Literal[
        "residential", "non_residential", "agricultural", "greenhouse_silo", "mixed", "mixed_greenhouse_silo",
    ] | None = Field(default=None, description=(
        "Use greenhouse_silo only for qualifying Art. 456(3) premises, mixed_greenhouse_silo for a qualifying "
        "agricultural component with other uses. Do not infer use from ownership."
    ))
    company_base_lei: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI, decimal_places=2,
        description="Whole building taxable value for Art. 460, including all components in mixed use.")
    company_residential_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    company_agricultural_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    company_building_status: Literal["current", "stale", "final_bankruptcy", "exempt_art456_1"] | None = Field(
        default=None, description="Only an explicit assessment status. Omit current or stale when providing years.")
    prior_valuation_year: CalendarYear | None = Field(default=None, ge=1, le=9999,
        description="Last effective update of the taxable value before the assessment year.")
    valuation_reference_year: CalendarYear | None = Field(default=None, ge=1, le=9999,
        description="Reference year of a new appraisal submitted for the assessment: the year before start_year.")
    valuation_filed_date: date | None = None
    valuation_notice_received: bool | None = Field(default=None, description=(
        "Whether an Art. 460(8) notice applies to the assessment of start_year. "
        "For a notice dated earlier than the year before start_year, require explicit confirmation that it covers start_year."
    ))
    valuation_notice_date: date | None = None

    MIXED_FIELDS: ClassVar = {
        "mixed_use_status", "building_base_lei", "total_building_sqm", "business_sqm", "ordinary_mixed_owner",
        "residential_rate_pct", "business_rate_pct", "prior_residential_rate_pct", "prior_business_rate_pct",
    }
    mixed_use_status: Literal["declared_area", "undeclared_area", "no_economic_activity"] | None = None
    building_base_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2,
        description="Full Art. 457 taxable base before allocation. Never infer it from market price or area.")
    total_building_sqm: Decimal | None = Field(default=None, gt=0, le=100000000, decimal_places=2)
    business_sqm: Decimal | None = Field(default=None, ge=0, le=100000000, decimal_places=2)
    ordinary_mixed_owner: bool | None = Field(default=None, description=(
        "One individual owner, ordinary tax with no relief or surcharge, same taxable value per square metre."
    ))
    residential_rate_pct: Decimal | None = Field(default=None, ge=0, le=100, decimal_places=4)
    business_rate_pct: Decimal | None = Field(default=None, ge=0, le=100, decimal_places=4)
    prior_residential_rate_pct: Decimal | None = Field(default=None, ge=0, le=100, decimal_places=4, description=(
        "Council rate of the floor year: the 2025 rate for a 2026 assessment, the 2026 rate from 2027 "
        "(Art. 457(1^1), Art. 458(2), Art. 460(10))."
    ))
    prior_business_rate_pct: Decimal | None = Field(default=None, ge=0, le=100, decimal_places=4, description=(
        "Council rate of the floor year: the 2025 rate for a 2026 assessment, the 2026 rate from 2027 "
        "(Art. 458(2), Art. 460(10))."
    ))
    council_supplement_pct: Decimal | None = Field(default=None, ge=0, le=100, decimal_places=2, description=(
        "Supplementary rate the local council adopted for the 2027 tax under OUG 52/2026 Art. II(2): 7.3, or 0 "
        "when it adopted none. Only for a stated council decision. Leave null when unknown or for 2026."
    ))
    # Vehicle tax (Art. 470 & Art. 472)
    propulsion: Literal["electric", "hybrid_le50", "ice"] | None = None
    vehicle_class: Literal["car", "motorcycle", "bus_minibus", "other_le12t"] | None = None
    engine_cc: int | None = Field(default=None, ge=0, le=50000)
    emission_norm: Literal["euro6", "euro5", "euro4", "euro3", "none_or_e0_e2"] | None = None
    other_vehicle_tax_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    hybrid_reduction_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("30"))
    exempt_art469: bool | None = None
    # From 2027 an exemption of Art. 456(1), 464(1) or 469(1) needs documents issued by 31 December of the prior
    # year and lodged by the first payment term (Art. 456(1^1), 464(1^1), 469(1^1)). Lean asks for the days.
    exemption_documents_issued_date: date | None = None
    exemption_documents_lodged_date: date | None = None
    # Building instalments & shared Title IX advance payment (Arts. 462, 467, 472)
    annual_tax_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    pay_date: date | None = None
    bonus_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    start_year: CalendarYear = Field(..., ge=1000, le=9999, description="Assessment year for all Title IX and X modes.")
    # Title X Construction tax (Arts. 496-499)
    taxpayer_kind: Literal[
        "romanian_company",
        "public_institution",
        "national_research_institute",
        "non_profit",
        "foreign_entity_with_ro_pe",
        "foreign_entity_without_ro_pe",
        "eu_law_company_in_ro",
        "eu_law_company_outside_ro",
        "other",
    ] | None = None
    entity_life: Literal["ongoing", "new_entity", "ceasing"] | None = None
    entity_life_event_date: date | None = None
    net_construction_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    public_domain_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    paid_by_may25: bool | None = None
    filed_by_may25: bool | None = None
    ordinary_group1_inventory: bool | None = Field(default=None, description="Calendar year, ordinary Romanian inland Group 1 assets outside Title IX, eligible own net and state/UAT rights values at the statutory observation date.")

    property_kind: Literal["home", "plot", "home_and_plot"] | None = None
    property_city: Literal[*CITIES] | None = Field(default=None, description="City proper only. Use Bucuresti for any Bucharest sector. No surrounding villages.")
    fiscal_zone: Literal["A", "B", "C", "D"] | None = Field(default=None, description="Explicit municipal tax zone. Never infer from an address, neighbourhood or sector.")
    property_eligible: bool | None = Field(default=None, description="Sole individual owner on 31 December of the year before start_year, no relief or individual penalty. Only ordinary residential floors for a home. Must be explicitly confirmed.")
    home_sqm: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI, decimal_places=2)
    home_area_basis: Literal["built", "usable"] | None = Field(default=None, description="Built gross floor area or usable area only if exterior measurement is impossible.")
    home_fabric: Literal["typeA", "typeB"] | None = Field(default=None, description="A for reinforced concrete frame, fired brick or treated walls, B for wood, natural stone, unfired brick or untreated walls.")
    home_utilities: bool | None = Field(default=None, description="All of water, sewerage, electricity and heating installed.")
    home_effective_year: CalendarYear | None = Field(default=None, ge=1, le=9999, description="Completion year after any qualifying major renovation under Art. 457.")
    home_case: Literal["ordinary", "permitBreach", "unpermitted", "sewerIncrease", "statutoryInheritance", "firstOther", "laterOther", "other"] | None = Field(default=None, description="One confirmed local treatment. Use other for a stated unsupported, overlapping or unclear treatment.")
    plot_sqm: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI, decimal_places=2)
    plot_with_buildings: bool | None = Field(default=None, description="Taxable area registered as intravilan land with buildings (Art. 465(2)).")

    @field_validator("home_effective_year", mode="before")
    @classmethod
    def _completion_year(cls, value: Any) -> Any:
        if isinstance(value, bool):
            raise ValueError("The completion year must be a year.")
        return value

    @staticmethod
    def conditional_facts(get):
        kind = get("query_kind")
        if kind in ("company_building_2026", "company_revaluation_2026"):
            tax = kind == "company_building_2026"
            fields = ["company_building_use", "company_base_lei"] if tax else []
            use = get("company_building_use")
            if use in ("mixed", "mixed_greenhouse_silo"):
                fields.extend(("company_residential_lei", "company_agricultural_lei"))
            if get("valuation_reference_year") is not None or get("valuation_filed_date") is not None:
                fields.extend(("valuation_reference_year", "valuation_filed_date"))
            elif not tax:
                fields.append("prior_valuation_year")
            elif use != "greenhouse_silo" and get("prior_valuation_year") is None:
                fields.append("company_building_status")
            return fields
        if kind == "mixed_building_2026":
            fields = ["mixed_use_status", "building_base_lei", "ordinary_mixed_owner"]
            status = get("mixed_use_status")
            if status == "declared_area":
                fields.extend(("total_building_sqm", "business_sqm", "business_rate_pct", "prior_business_rate_pct"))
            if status in ("declared_area", "no_economic_activity"):
                fields.extend(("residential_rate_pct", "prior_residential_rate_pct"))
            return fields
        if kind == "property_tax_2026":
            model = Title910LocalConstructionInput
            needed = list(model.PROPERTY_FIELDS)
            if get("property_kind") in ("home", "home_and_plot"):
                needed.extend(model.HOME_FIELDS)
            if get("property_kind") in ("plot", "home_and_plot"):
                needed.extend(model.PLOT_FIELDS)
            return needed
        if kind == "construction_tax_title_x":
            return ["public_domain_value_lei"]
        needed = ["vehicle_class"] if kind == "vehicle_tax_2026" else []
        if get("pay_date") is not None or get("bonus_pct") is not None:
            needed.extend(("pay_date", "bonus_pct"))
            if kind == "vehicle_tax_2026":
                needed.append("other_vehicle_tax_lei")
        return needed

    @field_validator(
        "public_domain_value_lei",
        mode="before",
    )
    @classmethod
    def _val_dec(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator("annual_tax_lei", "net_construction_value_lei", "bonus_pct", "hybrid_reduction_pct", "other_vehicle_tax_lei", mode="before")
    @classmethod
    def _val_bonif(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @field_validator("engine_cc", mode="before")
    @classmethod
    def _val_opt_cc(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("exempt_art469", "ordinary_group1_inventory", "paid_by_may25", "filed_by_may25",
                     "property_eligible", "home_utilities", "plot_with_buildings", mode="before")
    @classmethod
    def _val_exempt_469(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @field_validator("pay_date", "entity_life_event_date", "exemption_documents_issued_date",
                     "exemption_documents_lodged_date", mode="before")
    @classmethod
    def _val_pay_date(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @model_serializer(mode="wrap")
    def _query_inputs(self, handler):
        """Keep the original inputs for other local taxes and only the applicable facts for a property."""
        inputs = handler(self)
        if self.query_kind in ("company_building_2026", "company_revaluation_2026"):
            # The company confirms the applicable council rates. No city lookup enters Art. 460. The rates of the
            # floor year count from 2027 (Art. 460(10) as worded by OUG 52/2026).
            keys = {"query_kind", "start_year", *self.COMPANY_FIELDS, *self.EXEMPTION_DOCUMENT_FIELDS,
                    "residential_rate_pct", "business_rate_pct", "prior_residential_rate_pct", "prior_business_rate_pct"}
            if self.valuation_notice_date and self.valuation_notice_date.year >= self.start_year - 1:
                keys.discard("valuation_notice_received")
            return {key: value for key, value in inputs.items() if key in keys and value is not None}
        if self.query_kind in ("property_tax_2026", "mixed_building_2026"):
            return {key: value for key, value in inputs.items() if value is not None}
        for key in (*self.PROPERTY_FIELDS, *self.HOME_FIELDS, *self.PLOT_FIELDS, *self.MIXED_FIELDS, *self.COMPANY_FIELDS):
            inputs.pop(key, None)
        return inputs

    def company_bases(self) -> tuple[Decimal, Decimal, Decimal]:
        """Residential, ordinary non-residential and agricultural shares of the same taxable value."""
        total = self.company_base_lei
        zero = Decimal(0)
        if self.company_building_use == "residential":
            return total, zero, zero
        if self.company_building_use == "non_residential":
            return zero, total, zero
        if self.company_building_use in ("agricultural", "greenhouse_silo"):
            return zero, zero, total
        return (self.company_residential_lei, total - self.company_residential_lei - self.company_agricultural_lei,
                self.company_agricultural_lei)

    @model_validator(mode="after")
    def _check_t9_10_required(self) -> "Title910LocalConstructionInput":
        if self.query_kind in ("company_building_2026", "company_revaluation_2026"):
            allowed = {"query_kind", "start_year", "property_city", *self.REVALUATION_FIELDS}
            if self.taxpayer_kind in ("romanian_company", "eu_law_company_in_ro", "eu_law_company_outside_ro",
                                      "foreign_entity_with_ro_pe", "foreign_entity_without_ro_pe"):
                allowed.add("taxpayer_kind")
            if self.query_kind == "company_building_2026":
                allowed.update((*self.COMPANY_FIELDS, *self.EXEMPTION_DOCUMENT_FIELDS, "residential_rate_pct",
                                "business_rate_pct", "prior_residential_rate_pct", "prior_business_rate_pct"))
                if self.company_building_use not in ("mixed", "mixed_greenhouse_silo"):
                    self.reject_fields("company_residential_lei", "company_agricultural_lei")
                else:
                    bases = self.company_bases()
                    if min(bases) < 0 or sum(value > 0 for value in bases) < 2:
                        raise fact_conflict(
                            "Mixed use needs at least two positive shares within the total taxable value.",
                            "Destinația mixtă necesită cel puțin două părți pozitive în limita valorii impozabile totale.",
                        )
                    if self.company_building_use == "mixed_greenhouse_silo" and not self.company_agricultural_lei:
                        raise ValueError("The qualifying agricultural share must be positive.")
                if self.company_building_status is not None:
                    self.reject_fields(*self.REVALUATION_FIELDS)
                # A notice for an earlier year alone proves neither delivery nor non-delivery for 2026.
                # Leave delivery open for Lean to ask about only if the assessment needs it.
                if (self.valuation_notice_date and self.valuation_notice_date.year < self.start_year - 1
                        and self.valuation_notice_received is not True):
                    self.valuation_notice_date = None
                if self.valuation_notice_received is False:
                    self.reject_fields("valuation_notice_date")
            self.reject_fields(*(self.model_fields_set - allowed))
            if self.valuation_filed_date and self.valuation_filed_date.year != self.start_year:
                raise ValueError("Use the date of the new report filed in the assessment year.")
            if self.valuation_notice_date and self.valuation_notice_date.year > self.start_year:
                raise ValueError("The notice must refer to the current assessment.")
            return self
        self.reject_fields(*self.COMPANY_FIELDS)
        if self.query_kind == "mixed_building_2026":
            # A city can identify the council whose rates the owner confirms. No city lookup supplies them.
            allowed = {"query_kind", "start_year", "property_city", "council_supplement_pct",
                       *self.conditional_facts(vars(self).get)}
            if self.mixed_use_status != "declared_area":
                # Stated areas are immaterial when Art. 459 uses a single rate.
                allowed.update(("total_building_sqm", "business_sqm"))
            self.reject_fields(*(self.model_fields_set - allowed))
            if not self.ordinary_mixed_owner:
                raise ValueError("Mixed use requires ordinary individual ownership without relief or surcharges.")
            if self.mixed_use_status == "declared_area" and not 0 < self.business_sqm < self.total_building_sqm:
                raise ValueError("The business area must be a positive part of the building.")
            return self
        self.reject_fields(*self.MIXED_FIELDS)
        if self.query_kind == "property_tax_2026":
            allowed = {"query_kind", "start_year", *self.conditional_facts(vars(self).get)}
            self.reject_fields(*(self.model_fields_set - allowed))
            return self
        self.reject_fields(*self.PROPERTY_FIELDS, *self.HOME_FIELDS, *self.PLOT_FIELDS)
        if self.query_kind != "construction_tax_title_x" and self.pay_date and self.pay_date.year != self.start_year:
            raise ValueError("The advance payment must refer to the local tax year of start_year.")
        if self.query_kind != "vehicle_tax_2026":
            self.reject_fields("council_supplement_pct")
        if self.query_kind == "vehicle_tax_2026":
            if self.propulsion is None:
                raise ValueError(
                    "vehicle_tax_2026 requires explicit propulsion ('electric', 'hybrid_le50', or 'ice'); "
                    "unstated propulsion is never silently defaulted to electric."
                )
            if self.propulsion == "hybrid_le50" and self.hybrid_reduction_pct is None:
                raise ValueError("Art. 470(3) requires the local hybrid_reduction_pct, including an explicit zero.")
            if self.propulsion != "electric" and self.engine_cc is None:
                raise ValueError(
                    f"vehicle_tax_2026 with propulsion={self.propulsion!r} requires explicit engine_cc."
                )
        elif self.query_kind == "building_instalments_2026":
            if self.annual_tax_lei is None:
                raise ValueError("building_instalments_2026 requires explicit annual_tax_lei.")
        elif self.query_kind == "construction_tax_title_x":
            if self.entity_life == "ongoing":
                self.reject_fields("entity_life_event_date")
            if self.entity_life_event_date and self.entity_life_event_date.year != self.start_year:
                raise ValueError("The entity event must fall in the fiscal year of start_year.")
            if self.taxpayer_kind in ("romanian_company", "foreign_entity_with_ro_pe", "eu_law_company_in_ro") and self.paid_by_may25 is None:
                raise ValueError("Confirm paid_by_may25 for full advance payment in the ordinary calendar year.")
            if self.paid_by_may25 and self.filed_by_may25 is None:
                raise ValueError("Art. 499(4^1) requires filed_by_may25 independently of full payment.")
            if self.entity_life != "ongoing" and self.paid_by_may25:
                raise ValueError("Early settlement for special periods requires exact payment and filing dates.")
            if self.taxpayer_kind in ("romanian_company", "foreign_entity_with_ro_pe", "eu_law_company_in_ro") and self.ordinary_group1_inventory is not True:
                raise ValueError("Confirm ordinary_group1_inventory, including calendar period and Title IX exclusions.")
            missing_c = [
                fld
                for fld in ("taxpayer_kind", "entity_life", "net_construction_value_lei")
                if getattr(self, fld) is None
            ]
            if missing_c:
                raise fact_missing(*missing_c)
            if self.entity_life in ("new_entity", "ceasing") and self.entity_life_event_date is None:
                raise ValueError(
                    f"construction_tax_title_x with entity_life={self.entity_life!r} requires explicit entity_life_event_date."
                )
        return self


# ---------------------------------------------------------------------------
# Engine 14: payroll_2025_2026 (RoFiscal.Calculations.Payslip.evalMonthlyPayroll)
# ---------------------------------------------------------------------------
class Payroll20252026Input(FactInput):
    EVIDENCE: ClassVar = (
        "part_time_floor_exempt_known", "part_time_floor_documented", "public_old_age_pension",
        "special_or_nonintegrated_pension", "cumulative_employment_contract_base_lei", "employee_medical_claim",
        "employee_medical_lei", "employee_medical_documented", "employee_medical_prior_used_eur",
        "fringe_cei_d_lei", "fringe_cei_d_payment_day", "fringe_cei_d_terms_met", "employee_cei_d_lei",
        "employee_cei_d_payment_day", "employee_cei_d_documented", "employee_cei_d_former_employer_deducted_lei",
        "cei_d_holder_may_contribute",
    )
    BENEFITS: ClassVar = (
        "meal_voucher_count", "gift_amount_lei", "fringe_lodging_lei", "fringe_voluntary_pension_lei",
        "fringe_medical_lei", "fringe_sport_lei", "fringe_telework_lei",
    )
    has_payroll_benefits: bool | None = Field(default=None, description=(
        "Whether there are meal vouchers, gifts, lodging, voluntary pension, medical, sport or telework benefits. "
        "Only false if the user explicitly rules out all of them. Leave null if unknown."
    ))

    income_month_day: date
    sector: Literal["general", "it", "construction", "agri_food"]
    employment: Literal[
        "full_time_cim",
        "part_time_cim",
        "full_time_public_service",
        "part_time_public_service",
    ]
    working_conditions: Literal["normal", "deosebite", "speciale"]
    is_base_function: bool
    contract_base_salary_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    cash_bonuses_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    public_food_allowance_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    base_salary_not_reduced: bool | None = None
    total_working_days: int = Field(..., ge=1, le=31)
    active_working_days: int = Field(..., ge=0, le=31)
    meal_voucher_count: int | None = Field(default=None, ge=0, le=31)
    meal_voucher_nominal_lei: Decimal | None = Field(default=None, ge=0, le=Decimal("200"))
    holiday_vouchers_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    cultural_nursery_vouchers_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    female_employee: bool | None = None
    gift_occasion: Literal["none", "easter", "christmas", "march8", "june1", "other"] | None = None
    gift_recipient: Literal["employee", "minor_child"] | None = None
    gift_amount_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    gift_eligible_employer_terms: bool | None = None
    gift_previously_exempt_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fringe_lodging_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fringe_lodging_conditions_met: bool | None = None
    fringe_voluntary_pension_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fringe_medical_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fringe_sport_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fringe_telework_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fringe_prior_used_eur: Decimal | None = Field(default=None, ge=0, le=Decimal("10000"))
    fringe_pension_prior_used_eur: Decimal | None = Field(default=None, ge=0, le=Decimal("10000"))
    fringe_medical_prior_used_eur: Decimal | None = Field(default=None, ge=0, le=Decimal("10000"))
    fringe_sport_prior_used_eur: Decimal | None = Field(default=None, ge=0, le=Decimal("10000"))
    cumulative_employment_contract_base_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fringe_eur_documented: bool | None = None
    bnr_eur_ron: Decimal | None = None
    resident_eligible_art59: bool | None = None
    employee_age_years: int = Field(..., ge=15, le=100)
    dependants_count: int = Field(default=0, ge=0, le=20)
    enrolled_school_children: int = Field(..., ge=0, le=20)
    designated_school_children: int | None = Field(default=None, ge=0, le=20)
    union_dues_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    employee_medical_claim: bool | None = None
    employee_medical_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    employee_medical_prior_used_eur: Decimal | None = Field(default=None, ge=0, le=Decimal("400"))
    employee_medical_documented: bool | None = None
    # CEI-D savings and investment accounts (Legea nr. 202/2026). Lean decides from which month they count.
    fringe_cei_d_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    fringe_cei_d_payment_day: date | None = None
    fringe_cei_d_terms_met: bool | None = None
    employee_cei_d_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    employee_cei_d_payment_day: date | None = None
    employee_cei_d_documented: bool | None = None
    employee_cei_d_former_employer_deducted_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    cei_d_holder_may_contribute: bool | None = None
    pit_exemption: Literal["none", "severe_disability", "rd_innovation"]
    exempt_from_cas_art141: bool
    part_time_floor_exempt_known: Literal[
        "unknown",
        "not_exempt",
        "student_under26",
        "apprentice_under18",
        "reduced_hours_right",
        "pensioner",
        "multiple_cims",
    ] | None = None
    part_time_floor_documented: bool | None = None
    public_old_age_pension: bool | None = None
    special_or_nonintegrated_pension: bool | None = None

    @staticmethod
    def conditional_facts(get):
        needed = []
        amounts = Payroll20252026Input.BENEFITS
        if get("has_payroll_benefits") is not False:
            if get("has_payroll_benefits") is None and all(get(k) is None for k in amounts):
                needed.append("has_payroll_benefits")
            else:
                needed.extend(amounts)
        if get("meal_voucher_count") not in (None, 0, "0"):
            needed.append("meal_voucher_nominal_lei")
        if get("gift_amount_lei") not in (None, 0, "0", "0.00"):
            needed.extend(("gift_occasion", "gift_recipient", "gift_previously_exempt_lei"))
        if any(get(key) is not None for key in (
            "cumulative_employment_contract_base_lei", "part_time_floor_documented", "public_old_age_pension",
            "special_or_nonintegrated_pension",
        )):
            needed.append("part_time_floor_exempt_known")
        if get("part_time_floor_exempt_known") == "multiple_cims":
            needed.append("cumulative_employment_contract_base_lei")
        if (get("employee_medical_claim") or get("employee_medical_documented") is not None
                or get("employee_medical_prior_used_eur") is not None):
            needed.append("employee_medical_lei")
        if get("fringe_cei_d_payment_day") is not None or get("fringe_cei_d_terms_met") is not None:
            needed.append("fringe_cei_d_lei")
        if any(get(key) is not None for key in (
            "employee_cei_d_payment_day", "employee_cei_d_documented", "employee_cei_d_former_employer_deducted_lei",
        )):
            needed.append("employee_cei_d_lei")
        return needed

    @field_validator(
        "contract_base_salary_lei",
        "cash_bonuses_lei",
        "public_food_allowance_lei",
        "meal_voucher_nominal_lei",
        "holiday_vouchers_lei",
        "cultural_nursery_vouchers_lei",
        "gift_amount_lei",
        "gift_previously_exempt_lei",
        "fringe_lodging_lei",
        "fringe_voluntary_pension_lei",
        "fringe_medical_lei",
        "fringe_sport_lei",
        "fringe_telework_lei",
        "union_dues_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator("fringe_prior_used_eur", "fringe_pension_prior_used_eur", "fringe_medical_prior_used_eur",
                     "fringe_sport_prior_used_eur", "cumulative_employment_contract_base_lei", "employee_medical_lei",
                     "employee_medical_prior_used_eur", "fringe_cei_d_lei", "employee_cei_d_lei",
                     "employee_cei_d_former_employer_deducted_lei", mode="before")
    @classmethod
    def _val_opt_eur(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @field_validator("bnr_eur_ron", mode="before")
    @classmethod
    def _val_opt_fx(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_fx_4dp(v)

    @field_validator(
        "base_salary_not_reduced",
        "female_employee",
        "gift_eligible_employer_terms",
        "fringe_lodging_conditions_met",
        "fringe_eur_documented",
        "employee_medical_claim",
        "employee_medical_documented",
        "part_time_floor_documented",
        "public_old_age_pension",
        "special_or_nonintegrated_pension",
        "resident_eligible_art59",
        "fringe_cei_d_terms_met",
        "employee_cei_d_documented",
        "cei_d_holder_may_contribute",
        mode="before",
    )
    @classmethod
    def _val_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_payroll_bounds(self) -> "Payroll20252026Input":
        if self.has_payroll_benefits is False:
            if any(getattr(self, name) for name in self.BENEFITS):
                raise ValueError("A positive benefit conflicts with no payroll benefits.")
            for name in self.BENEFITS:
                setattr(self, name, 0 if name == "meal_voucher_count" else Decimal(0))
        elif self.has_payroll_benefits and not any(getattr(self, name) for name in self.BENEFITS):
            raise ValueError("Enter the amount of at least one reported benefit.")
        if self.gift_amount_lei:
            if self.gift_occasion == "none" or self.gift_recipient is None:
                raise ValueError("A gift requires gift_occasion and gift_recipient.")
        if self.enrolled_school_children and self.designated_school_children is None:
            raise ValueError("State the number of eligible enrolled children documented for this parent and employer.")
        if (self.designated_school_children or 0) > self.enrolled_school_children:
            raise ValueError("designated_school_children exceeds enrolled_school_children.")
        if self.part_time_floor_exempt_known == "multiple_cims" and self.cumulative_employment_contract_base_lei is None:
            raise ValueError("Multiple employment contracts require documented cumulative_employment_contract_base_lei.")
        budgets = [
            used for amount, used in (
                (self.fringe_voluntary_pension_lei, self.fringe_pension_prior_used_eur),
                (self.fringe_medical_lei, self.fringe_medical_prior_used_eur),
                (self.fringe_sport_lei, self.fringe_sport_prior_used_eur),
            ) if amount
        ]
        if len(budgets) > 1 and (None in budgets or self.fringe_prior_used_eur is not None):
            raise ValueError("Provide separate prior EUR usage for each active fringe benefit.")
        if len(budgets) == 1 and budgets[0] is not None and self.fringe_prior_used_eur is not None:
            raise ValueError("Use one prior usage amount for this benefit.")
        if self.part_time_floor_exempt_known != "multiple_cims":
            self.reject_fields("cumulative_employment_contract_base_lei")
        if self.part_time_floor_exempt_known != "pensioner":
            self.reject_fields("public_old_age_pension", "special_or_nonintegrated_pension")
        if self.part_time_floor_exempt_known in (None, "unknown", "not_exempt", "apprentice_under18"):
            self.reject_fields("part_time_floor_documented")
        if self.part_time_floor_exempt_known == "apprentice_under18" and self.employee_age_years >= 18:
            raise ValueError("The apprentice exemption requires an employee under 18.")
        if self.employee_medical_claim is False and self.employee_medical_lei:
            raise ValueError("An employee-paid amount conflicts with no employee medical claim.")
        if not self.employee_medical_lei:
            self.reject_fields("employee_medical_prior_used_eur", "employee_medical_documented")
        if self.part_time_floor_exempt_known == "student_under26" and self.employee_age_years >= 26:
            raise ValueError("The student exemption requires an employee under 26.")
        if self.enrolled_school_children > self.dependants_count:
            raise ValueError("Include enrolled dependent children in the dependent count.")
        if not self.meal_voucher_count:
            self.reject_fields("meal_voucher_nominal_lei")
        if self.active_working_days > self.total_working_days:
            raise ValueError("active_working_days cannot exceed total_working_days.")
        return self


# ---------------------------------------------------------------------------
# Engine 15: capgains_crypto_pensions (RoFiscal.Articles.CapitalGains)
# ---------------------------------------------------------------------------
ISO2_PATTERN = re.compile(r"^[A-Z]{2}$")


class BrokerAcquisitionLot(FactInput):
    lot_acquired_date: date
    lot_qty: int = Field(ge=1, le=100000000)
    lot_total_cost_lei: Decimal = Field(ge=0, le=MAX_MONEY_LEI, decimal_places=2)


class VirtualCurrencyTxInput(FactInput):
    net_gain_lei: Decimal | None = Field(
        default=None, ge=-MAX_MONEY_LEI, le=MAX_MONEY_LEI, decimal_places=2, exclude_if=lambda v: v is None,
        description="Signed net gain on this trade after direct costs, instead of all three price and fee fields.",
    )
    sale_price_lei: OptionalAmount = None
    acquisition_price_lei: OptionalAmount = None
    direct_fees_lei: OptionalAmount = None

    @model_validator(mode="after")
    def _trade_basis(self):
        components = ("sale_price_lei", "acquisition_price_lei", "direct_fees_lei")
        if self.net_gain_lei is not None:
            if any(getattr(self, key) is not None for key in components):
                raise fact_conflict(
                    "Enter either the net gain or both prices and direct fees for each trade.",
                    "Pentru fiecare tranzacție, introdu fie câștigul net, fie ambele prețuri și comisioanele directe.",
                )
        elif missing := [key for key in components if getattr(self, key) is None]:
            raise fact_missing(*missing)
        return self


class PensionMonthInput(FactInput):
    entitlement_date: date = Field(description="A date in the entitlement month, independent of the payment date.")
    entitlement_gross_lei: Decimal = Field(ge=0, le=MAX_MONEY_LEI, decimal_places=2)


class CapitalGainsVirtualCurrencyPensionsInput(FactInput):
    mode: Literal[
        "interest_income",
        "prize",
        "liquidation",
        "survivor_pension",
        "multiple_pensions",
        "pension_arrears",
        "broker_sale",
        "direct_capgains",
        "crypto",
        "pension",
        "agriculture",
        "real_estate",
        "gambling",
        "unidentified_art117",
    ]
    # Personal interest (Arts. 93, 97 and 97^1) and prizes (Arts. 108-110).
    gross_interest_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    interest_kind: Literal[
        "bank_deposit", "civil_loan", "securities_lending", "ro_corporate_bond_foreign_market",
    ] | None = None
    interest_exemption: Literal[
        "none", "public_debt", "mutual_aid_fund", "first_trade_fp", "compensation_title", "non_taxable_transfer",
    ] | None = None
    account_credit_date: date | None = Field(
        default=None, description="When the account received the interest. pay_date is the issuer's payment date.",
    )
    cei_income_during_holding: bool | None = Field(default=None, exclude_if=lambda v: v is None, description=(
        "Income realized in a CEI account while it is held (Art. 93(1)(e)). Lean asks it only for bond interest, "
        "a liquidation or a broker sale from 1 January 2027."
    ))
    cei_administrator_in_romania: bool | None = Field(default=None, exclude_if=lambda v: v is None, description=(
        "Whether the CEI account administrator is a Romanian tax resident or a non-resident with a Romanian "
        "permanent establishment (Art. 92(c), Art. 130(3^2)). Lean asks it only for CEI income of bond interest "
        "or a liquidation."
    ))
    gross_prize_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    excluded_under_art108: bool | None = Field(
        default=None, description="True for excluded advertising materials, samples or discounts. False for cash prizes.",
    )
    liquidation_kind: Literal["liquidation", "capital_reduction", "pure_contribution_return"] | None = None
    distribution_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    contribution_basis_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    pension_months: list[PensionMonthInput] | None = Field(default=None, min_length=1,
        description="Gross amounts for ONE ordinary pension right by entitlement month, including any amounts already paid.")
    pension_month: date | None = Field(default=None, description="A day in the month of the pension.")
    pension_recipient_age: int | None = Field(default=None, ge=0, le=130, description=(
        "Recipient's stated age in years during the pension month. Do not infer it from family relationships."
    ))
    pension_cass_exempt: bool | None = Field(default=None, description=(
        "Art. 154 CASS exemption on this pension, including under-18s and eligible students. "
        "Disability alone does not grant this exemption."
    ))
    survivor_total_lei: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI, decimal_places=2,
        description="Combined gross monthly survivor pension already awarded, before splitting it into equal shares.")
    survivor_count: int | None = Field(default=None, ge=1, le=1000000)
    pension_rights_lei: list[Annotated[Decimal, Field(gt=0, le=MAX_MONEY_LEI, decimal_places=2)]] | None = Field(
        default=None, min_length=2,
        description="Gross amounts of distinct monthly public pension rights held by the same person in the same month.",
    )
    pension_non_contributory: bool | None = Field(default=None, exclude_if=lambda v: v is None, description=(
        "Whether the public pension has a non-contributory part. Lean asks it only for a pension taxed under "
        "Art. 101(2) as worded until 12 March 2025."
    ))
    arrears_payment_date: date | None = Field(default=None, exclude_if=lambda v: v is None, description=(
        "Day the pension arrears were paid. Lean asks it only when a month is before 2025, because arrears paid "
        "until 12 March 2025 are taxed by the law of the payment day (Art. 101(5) as worded then)."
    ))
    pension_cass_fields: ClassVar = {"pension_cass_exempt", "pension_recipient_age"}
    # Facts Lean asks for after it has tested the date. The form never requires them.
    PENSION_LEAN_FIELDS: ClassVar = {"pension_non_contributory"}
    cei_modes: ClassVar = {"interest_income", "liquidation", "broker_sale"}
    cei_administrator_modes: ClassVar = {"interest_income", "liquidation"}
    PERSONAL_INCOME_FIELDS: ClassVar = {
        "liquidation": ("income_year", "liquidation_kind", "distribution_lei", "contribution_basis_lei",
                        "cei_income_during_holding", "cei_administrator_in_romania"),
        "survivor_pension": ("pension_month", "survivor_total_lei", "survivor_count", "has_severe_disability",
                             "pension_cass_exempt", "pension_recipient_age", "pension_non_contributory"),
        "multiple_pensions": ("pension_month", "pension_rights_lei", "has_severe_disability",
                              "pension_cass_exempt", "pension_recipient_age", "pension_non_contributory"),
        "pension_arrears": ("pension_months", "pension_kind", "has_severe_disability", "pension_non_contributory",
                            "arrears_payment_date"),
        "interest_income": ("pay_date", "account_credit_date", "gross_interest_lei", "interest_kind", "interest_exemption",
                            "cei_income_during_holding", "cei_administrator_in_romania"),
        "prize": ("income_year", "gross_prize_lei", "excluded_under_art108"),
    }
    PERSONAL_INCOME_ONLY: ClassVar = {
        "liquidation_kind", "distribution_lei", "contribution_basis_lei", "pension_months",
        "pension_month", "survivor_total_lei", "survivor_count", "pension_rights_lei", *pension_cass_fields,
        *PENSION_LEAN_FIELDS, "arrears_payment_date",
        "gross_interest_lei", "gross_prize_lei", "account_credit_date", "interest_kind",
        "interest_exemption", "excluded_under_art108",
    }

    # Broker sale (Art. 97(8^1)-(8^5))
    sale_date: date | None = None
    acquisition_lots: list[BrokerAcquisitionLot] | None = Field(
        default=None, min_length=1,
        description="Open lots of one symbol. Each cost is the total basis for that lot including acquisition fees. "
                    "Use the list instead of the three individual lot fields when there are several purchases.",
    )
    lot_acquired_date: date | None = None
    lot_qty: int | None = Field(default=None, ge=1, le=100000000)
    lot_total_cost_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    qty_sold: int | None = Field(default=None, ge=0, le=100000000)
    gross_proceeds_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    sell_fee_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    is_public_debt_title: bool | None = None
    # Direct / foreign capital gains (Arts. 94, 96, 119, 123(1^2), 133(27))
    income_year: CalendarYear | None = Field(default=None, ge=1, le=9999)
    source_country: str | None = Field(
        default=None, min_length=2, max_length=2,
        description="ISO 3166-1 alpha-2 code only for direct_capgains. Leave null for all other modes.",
    )
    gain_nature: Literal["securities", "derivatives", "investment_gold"] | None = None
    annual_net_gain_lei: Decimal | None = Field(default=None, ge=-MAX_MONEY_LEI, le=MAX_MONEY_LEI)
    prior_loss_year: CalendarYear | None = Field(default=None, ge=1, le=9999)
    prior_loss_eligible_same_source: bool | None = None
    prior_loss_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Crypto (Art. 116(2^1)) — never pre-populated with example transactions!
    virtual_currency_tx_count: int | None = Field(
        default=None, ge=1, description="Number of transactions if explicitly stated by the user.",
    )
    virtual_currency_txs: list[VirtualCurrencyTxInput] | None = None
    # Pensions (Arts. 100-101, 157^6) & shared pay_date for gambling
    pension_kind: Literal["public_monthly", "private_pillar2_3"] | None = None
    pay_date: date | None = None
    gross_pension_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    private_net_contributions_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    has_severe_disability: bool | None = None
    # Agriculture norm (Arts. 105-107, 122(5))
    plant_category: Literal[
        "none",
        "cereals",
        "oilseeds",
        "potatoes",
        "sugar_beet",
        "tobacco",
        "hops_bearing",
        "field_vegetables",
        "protected_vegetables",
        "grain_legumes",
        "orchards_bearing",
        "vineyards_bearing",
        "fruit_shrubs",
        "flowers_ornamentals",
        "medicinal_aromatic",
        "strawberries",
        "fodder_crops",
    ] | None = None
    plant_ares: int | None = Field(default=None, ge=0, le=10000000)
    plant_norm_per_ha_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    plant_damage_pct: int | None = Field(default=None, ge=0, le=100)
    plant_for_own_livestock_fodder: bool | None = None
    animal_category: Literal[
        "none",
        "cows",
        "buffaloes",
        "sheep",
        "goats",
        "pigs",
        "bees",
        "poultry",
    ] | None = None
    animal_count: int | None = Field(default=None, ge=0, le=10000000)
    animal_norm_per_unit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    animal_damage_pct: int | None = Field(default=None, ge=0, le=100)
    disability_exempt_days: int | None = Field(default=None, ge=0, le=366)
    tax_year_days: int | None = Field(default=None, ge=0, le=366)
    # Real estate (Art. 111)
    transfer_kind: Literal["inter_vivos", "inheritance"] | None = None
    start_date: date | None = None
    transfer_date: date | None = None
    procedure: Literal["notarial", "judicial_or_foreclosure", "other_procedure"] | None = None
    right_kind: Literal["full_ownership", "dismemberment", "bare_ownership"] | None = None
    declared_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    notary_grid_min_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    exemption: Literal[
        "none",
        "restitution",
        "family_donation",
        "annulment",
        "possession_legea7",
        "first_dare_in_plata",
        "subsequent_dare_in_plata",
    ] | None = None
    is_suspensive_dismemberment: bool | None = None
    suspensive_recipient: Literal["unknown", "original_transferor", "heir_or_successor"] | None = None
    payer_keeps_accounts: bool | None = None
    timely_90day_application: bool | None = None
    has_registry_cert: bool | None = None
    # Gambling (Art. 110)
    gambling_kind: Literal["general", "online_withdrawal", "casino_poker_slot_scratch"] | None = None
    gross_payout_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Unidentified income (Art. 117)
    adjusted_base_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)

    @staticmethod
    def conditional_facts(get):
        mode = get("mode")
        if mode == "interest_income" and get("interest_exemption") == "public_debt":
            return ("interest_exemption", "pay_date", "account_credit_date")
        if mode == "liquidation" and get("liquidation_kind") == "pure_contribution_return":
            return ("income_year", "liquidation_kind", "distribution_lei")
        if mode in ("survivor_pension", "multiple_pensions"):
            return tuple(k for k in CapitalGainsVirtualCurrencyPensionsInput.PERSONAL_INCOME_FIELDS[mode]
                         if k not in ("has_severe_disability", "pension_cass_exempt", "pension_recipient_age",
                                      *CapitalGainsVirtualCurrencyPensionsInput.PENSION_LEAN_FIELDS))
        if mode in CapitalGainsVirtualCurrencyPensionsInput.PERSONAL_INCOME_FIELDS:
            # Lean asks these itself: an exempt CEI liquidation answers before its contribution is known.
            return tuple(k for k in CapitalGainsVirtualCurrencyPensionsInput.PERSONAL_INCOME_FIELDS[mode]
                         if k not in (*CapitalGainsVirtualCurrencyPensionsInput.PENSION_LEAN_FIELDS, "cei_income_during_holding",
                                      "cei_administrator_in_romania", "arrears_payment_date", "excluded_under_art108",
                                      "contribution_basis_lei"))
        if mode == "broker_sale":
            lot_fields = BrokerAcquisitionLot.model_fields if get("acquisition_lots") is None else ()
            return ("sale_date", *lot_fields, "qty_sold", "gross_proceeds_lei", "sell_fee_lei", "is_public_debt_title")
        needed = {
            "direct_capgains": ["income_year", "source_country", "gain_nature", "prior_loss_lei"],
            "crypto": ["income_year"],
            # Lean blocks a payment before the first pension rate before it reads the kind and the disability.
            "pension": ["pension_kind", "has_severe_disability"]
            if dated_value("pensionIncomeTaxRate", given_day(get("pay_date")) or date.max) else [],
            "agriculture": ["income_year", "plant_category", "animal_category", "disability_exempt_days", "tax_year_days"],
            "real_estate": ["transfer_kind", "procedure", "right_kind", "exemption", "is_suspensive_dismemberment"],
            "unidentified_art117": ["income_year"],
        }.get(mode, [])
        if mode == "real_estate" and get("transfer_kind") == "inheritance":
            needed.append("has_severe_disability")
        if mode == "agriculture":
            if get("plant_category") not in (None, "none"):
                needed.extend(("plant_ares", "plant_damage_pct", "plant_for_own_livestock_fodder"))
            if get("animal_category") not in (None, "none"):
                needed.extend(("animal_count", "animal_damage_pct"))
        return needed

    @field_validator("source_country", mode="before")
    @classmethod
    def _val_iso2(cls, v: Any) -> str:
        s = str(v or "").strip().upper()
        if not ISO2_PATTERN.match(s):
            raise ValueError(f"source_country must be a 2-letter uppercase ISO code (e.g. 'RO', 'US'), got {v!r}.")
        return s

    @field_validator(
        "sell_fee_lei",
        "prior_loss_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "gross_interest_lei",
        "gross_prize_lei",
        "lot_total_cost_lei",
        "gross_proceeds_lei",
        "annual_net_gain_lei",
        "gross_pension_lei",
        "animal_norm_per_unit_lei",
        "plant_norm_per_ha_lei",
        "private_net_contributions_lei",
        "declared_value_lei",
        "notary_grid_min_lei",
        "gross_payout_lei",
        "adjusted_base_lei",
        mode="before",
    )
    @classmethod
    def _val_opt_money(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @field_validator("sale_date", "lot_acquired_date", "pay_date", "start_date", "transfer_date", mode="before")
    @classmethod
    def _val_opt_date(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("prior_loss_year", "lot_qty", "qty_sold", mode="before")
    @classmethod
    def _val_opt_int(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("payer_keeps_accounts", "timely_90day_application", "has_registry_cert", mode="before")
    @classmethod
    def _val_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_serializer(mode="wrap")
    def _income_inputs(self, handler):
        inputs = handler(self)
        if self.virtual_currency_tx_count is None:
            inputs.pop("virtual_currency_tx_count", None)
        if self.acquisition_lots is None:
            inputs.pop("acquisition_lots", None)
        else:
            for key in BrokerAcquisitionLot.model_fields:
                inputs.pop(key, None)
        if self.mode in ("pension", "survivor_pension", "multiple_pensions"):
            # Show the ordinary public pension assumption on the confirmation card.
            if self.mode == "pension" and self.pension_kind == "public_monthly" and self.pension_cass_exempt is None:
                inputs["pension_cass_exempt"] = False
            return {k: v for k, v in inputs.items() if v is not None}
        if self.mode in self.PERSONAL_INCOME_FIELDS:
            return {k: v for k, v in inputs.items() if k in self.PERSONAL_INCOME_FIELDS[self.mode]
                    or k == "mode" or (k == "income_year" and v is not None)}
        return {k: v for k, v in inputs.items() if k not in self.PERSONAL_INCOME_ONLY}

    @property
    def pension_recipient_is_minor(self) -> bool:
        """Skip the personal exemption question only when Lean checks both answers."""
        return self.pension_recipient_age is not None and self.pension_recipient_age < 18

    @model_validator(mode="after")
    def _check_mode_required_facts(self) -> "CapitalGainsVirtualCurrencyPensionsInput":
        if self.mode != "broker_sale":
            self.reject_fields("acquisition_lots", *BrokerAcquisitionLot.model_fields)
        elif self.acquisition_lots is not None:
            self.reject_fields(*BrokerAcquisitionLot.model_fields)
        if self.mode not in self.cei_modes:
            self.reject_fields("cei_income_during_holding")
        if self.mode not in self.cei_administrator_modes:
            self.reject_fields("cei_administrator_in_romania")
        if self.mode != "crypto":
            self.reject_fields("virtual_currency_tx_count", "virtual_currency_txs")
        # Lean asks for the trades after it has tested the income year.
        elif self.virtual_currency_txs is not None and (
                not self.virtual_currency_txs or (self.virtual_currency_tx_count and len(self.virtual_currency_txs) != self.virtual_currency_tx_count)):
            if self.income_year is None or dated_value("virtualCurrencyGainTaxRate", date(self.income_year, 1, 1)):
                raise fact_missing("virtual_currency_txs")
        public_pension = self.mode == "pension" and self.pension_kind == "public_monthly"
        if (public_pension or self.mode in ("survivor_pension", "multiple_pensions")) and self.pension_recipient_is_minor:
            if self.pension_cass_exempt is False:
                raise fact_conflict(
                    "A pension recipient under 18 is exempt from CASS. Check the recipient's age and exemption.",
                    "Beneficiarul sub 18 ani este scutit de CASS la pensie. Verifică vârsta și scutirea.",
                )
            self.pension_cass_exempt = True
        if self.mode in ("survivor_pension", "multiple_pensions"):
            self.reject_fields(*(self.model_fields_set - {"mode", *self.PERSONAL_INCOME_FIELDS[self.mode]}))
            # Lean blocks a month before the first pension rate before it reads the shares.
            covered = dated_value("pensionIncomeTaxRate", self.pension_month) is not None
            if self.mode == "survivor_pension":
                if covered and lei_to_bani(self.survivor_total_lei) % self.survivor_count:
                    raise fact_conflict(
                        "The total cannot split equally to the ban. Enter your awarded gross share for one survivor.",
                        "Totalul nu se poate împărți egal la nivel de ban. Introdu suma brută care îți revine pentru un singur urmaș.",
                    )
                largest = self.survivor_total_lei / self.survivor_count
            else:
                largest = max(self.pension_rights_lei)
            # Lean certifies every combination of omitted exemptions. A month before the first pension rate
            # blocks in Lean before it reads them.
            if largest > 3000 and covered:
                missing = []
                if self.has_severe_disability is None:
                    missing.append("has_severe_disability")
                # Pension CASS of Art. 157^6 runs from 1 August 2025 until 1 January 2028 (Legea 141/2025).
                if date(2025, 8, 1) <= self.pension_month < date(2028, 1, 1) and self.pension_cass_exempt is None:
                    missing.append("pension_cass_exempt")
                if missing:
                    raise fact_missing(*missing)
            return self
        if self.mode == "pension_arrears":
            # The ordinary arrears evaluator already applies CASS without a personal exemption.
            if self.pension_cass_exempt:
                raise fact_conflict(
                    "This arrears calculation only covers pension months without a personal CASS exemption.",
                    "Acest calcul al restanțelor acoperă doar lunile de pensie fără scutire personală de CASS.",
                )
            allowed = {"mode", "pension_cass_exempt", *self.PERSONAL_INCOME_FIELDS[self.mode]}
            self.reject_fields(*(self.model_fields_set - allowed))
            if self.pension_kind != "public_monthly":
                raise ValueError("Arrears cover a single public pension right.")
            return self
        if self.mode == "liquidation" and self.liquidation_kind == "pure_contribution_return":
            if self.contribution_basis_lei is not None and self.distribution_lei > self.contribution_basis_lei:
                raise ValueError("A pure return cannot exceed the contribution.")
        if self.mode in self.PERSONAL_INCOME_FIELDS:
            allowed = {"mode", "income_year", *self.PERSONAL_INCOME_FIELDS[self.mode]}
            self.reject_fields(*(self.model_fields_set - allowed))
        elif public_pension:
            self.reject_fields(*(self.PERSONAL_INCOME_ONLY - self.pension_cass_fields - self.PENSION_LEAN_FIELDS))
        else:
            self.reject_fields(*self.PERSONAL_INCOME_ONLY)
        required_by_mode: dict[str, tuple[str, ...]] = {
            "direct_capgains": ("annual_net_gain_lei",),
            "pension": ("pay_date", "gross_pension_lei"),
            "real_estate": ("start_date", "transfer_date", "declared_value_lei"),
            "gambling": ("pay_date", "gross_payout_lei"),
            "unidentified_art117": ("adjusted_base_lei",),
        }
        missing = [fld for fld in required_by_mode.get(self.mode, ()) if getattr(self, fld) is None]
        if missing:
            raise fact_missing(*missing)
        event = {
            "interest_income": self.account_credit_date,
            "broker_sale": self.sale_date,
            "real_estate": self.transfer_date,
            "pension": self.pay_date,
            "gambling": self.pay_date,
        }.get(self.mode)
        event_year = event.year if event else self.income_year
        if self.mode == "interest_income" and self.interest_exemption == "public_debt" and None in (
                self.interest_kind, self.gross_interest_lei):
            # Without the kind, Lean answers from the two days alone when both fall on the same side of coverage.
            covered = {dated_value("interestIncomeTaxRate", day) is not None
                       for day in (self.pay_date, self.account_credit_date)}
            if len(covered) == 2:
                raise fact_missing(*(key for key in ("interest_kind", "gross_interest_lei") if getattr(self, key) is None))
            return self
        # Lean blocks a sale before the first intermediary rate before it reads the lots.
        if (self.mode == "broker_sale" and dated_value("intermediaryShortHoldingGainTaxRate", self.sale_date) is not None
                and any(lot.lot_acquired_date > self.sale_date for lot in self.acquisition_lots or [self])):
            raise fact_conflict(
                "Each lot must have been acquired on or before the sale date.",
                "Fiecare lot trebuie să fie dobândit cel târziu la data vânzării.",
            )
        if self.mode == "direct_capgains" and self.prior_loss_lei:
            if self.prior_loss_year is None or self.prior_loss_year >= self.income_year:
                raise ValueError("Positive prior_loss_lei requires a loss year before the gain year.")
            if self.prior_loss_eligible_same_source is None:
                raise ValueError("Confirm loss eligibility, matching country and nature, and the absence of final withholding.")
        if self.mode == "pension" and self.pension_kind == "private_pillar2_3":
            if self.private_net_contributions_lei is None:
                raise ValueError("State the net contributions attributable to this pension payout.")
        if event and self.income_year is not None and self.income_year != event.year:
            raise ValueError("The income year must match the taxable event.")
        if self.pension_kind != "private_pillar2_3":
            self.reject_fields("private_net_contributions_lei")
        if self.is_suspensive_dismemberment and self.right_kind != "dismemberment":
            raise ValueError("A suspensive right must be a dismemberment.")
        if not self.is_suspensive_dismemberment:
            self.reject_fields("suspensive_recipient", "payer_keeps_accounts")
        # Lean blocks a transfer before the first art. 111 rate before it reads the other date.
        if self.mode == "real_estate" and dated_value("propertyTransferLongHoldingTaxRate", self.transfer_date) is not None:
            if self.start_date > self.transfer_date:
                raise ValueError("The transfer cannot precede acquisition or death.")
        if self.mode == "agriculture":
            self.reject_fields("has_severe_disability")
            # Lean blocks a year before the first stored rate before it reads the days and the categories.
            if dated_value("agricultureNormIncomeTaxRate", date(self.income_year, 1, 1)) is None:
                return self
            if self.plant_for_own_livestock_fodder and not self.animal_count:
                raise ValueError("Fodder for own livestock requires livestock.")
            if self.tax_year_days != (366 if calendar.isleap(self.income_year) else 365):
                raise ValueError("tax_year_days must be the number of calendar days of the income year.")
            if self.disability_exempt_days > self.tax_year_days:
                raise ValueError("The disability exempt days cannot exceed the days of the income year.")
            if bool(self.plant_ares) != (self.plant_category != "none") or bool(self.animal_count) != (self.animal_category != "none"):
                raise ValueError("Supply both the agricultural category and its quantity.")
            if (self.plant_ares and not self.plant_norm_per_ha_lei) or (self.animal_count and not self.animal_norm_per_unit_lei):
                raise ValueError("This calculation requires a positive local annual norm for each reported category. "
                                 "A zero local assessment requires separate review.")
        return self


# ---------------------------------------------------------------------------
# Engine 16: profit_deep_atad (RoFiscal.Articles.ProfitDeep)
# ---------------------------------------------------------------------------
class ProfitDeepAtadInput(FactInput):
    mode: Literal[
        "art25_deductibility",
        "art26_reserves",
        "art28_depreciation",
        "art28_vehicle_depreciation",
        "art28_vehicle_disposal",
        "art28_vehicle_cap",
        "art40_2_atad_interest",
        "art40_3_exit_tax",
        "art40_5_cfc",
    ]
    # Art. 25 deductibility sub-selector
    art25_subkind: Literal["protocol", "social", "vehicle_m1", "sponsorship"] | None = None
    accounting_profit_lei: Decimal | None = Field(default=None, ge=-MAX_MONEY_LEI, le=MAX_MONEY_LEI)
    cit_expense_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    protocol_expense_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    salary_expense_fund_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    other_social_expenses_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    early_education_child_month_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    private_scholarship_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    vehicle_mass_kg: int | None = Field(default=None, ge=100, le=50000)
    vehicle_seats: int | None = Field(default=None, ge=1, le=100)
    vehicle_activity: Literal[
        "ordinary",
        "emergency_security_courier",
        "sales_purchasing_agent",
        "paid_passengers_taxi",
        "paid_services_rental",
        "operating_lease",
        "commercial_stock",
        "test_drive_demo",
    ] | None = None
    exclusive_business_use: bool | None = None
    is_extra_management_car: bool | None = None
    vehicle_base_expense_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    vehicle_non_deductible_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    sponsorship_amount_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    turnover_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    cit_before_credit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    sponsorship_beneficiary_kind: Literal[
        "non_profit_or_cult",
        "public_institution_or_mecenat",
        "unicef_or_intl_org",
    ] | None = None
    registered_in_anaf_at_contract: bool | None = None
    # Art. 26 reserves & receivables
    art26_subkind: Literal["legal_reserve", "receivable_impairment"] | None = Field(
        default=None,
        description="Art. 26 subkind. Legacy receivable_impairment applies only to pre-screened ordinary taxpayers outside Art. 26(1)(d)-(f),(h)-(i); use evalArt26ReceivableImpairmentFull for unscreened or special-sector screening.",
    )
    booked_reserve_addition_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    opening_reserve_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    paid_in_capital_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    receivable_gross_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    recorded_adjustment_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    is_client_receivable: bool | None = None
    receivable_registered_date: date | None = None
    days_overdue: int | None = Field(default=None, ge=0, le=10000)
    is_guaranteed_by_third_party: bool | None = None
    is_affiliated_debtor: bool | None = None
    debtor_proceeding: Literal[
        "ordinary",
        "company_bankruptcy",
        "individual_insolvency_plan",
        "individual_liquidation",
        "individual_simplified",
    ] | None = None
    VEHICLE_MODES: ClassVar = {"art28_vehicle_depreciation", "art28_vehicle_disposal", "art28_vehicle_cap"}
    VEHICLE_EXPENSE_FIELDS: ClassVar = (
        "vehicle_mass_kg", "vehicle_seats", "vehicle_activity", "vehicle_base_expense_lei", "vehicle_non_deductible_vat_lei",
    )
    VEHICLE_ONLY: ClassVar = {
        "monthly_depreciation_lei", "unamortized_value_lei", "remaining_months", "is_m1", "exclusive_service_use",
    }
    monthly_depreciation_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2,
        description="Tax depreciation for one month before the vehicle cap, never the purchase price or lease payment.")
    unamortized_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    remaining_months: int | None = Field(default=None, ge=0, le=1200)
    is_m1: bool | None = Field(default=None, description="Explicit M1 classification of the passenger vehicle.")
    exclusive_service_use: bool | None = Field(default=None,
        description="Exclusive emergency, security, protection or courier service, beyond general business use.")

    # Art. 28 depreciation (OUG 8/2026 5,000 lei threshold & 65% super-accelerated)
    fiscal_year_start_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    entry_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    useful_life_years: int | None = Field(default=None, ge=1, le=100)
    asset_category: Literal[
        "building",
        "tech_equipment_sub21",
        "computers_peripherals",
        "animals_plantations_sub24",
        "patent",
        "software",
        "other_tangible",
        "other_intangible",
        "non_depreciable",
    ] | None = None
    depreciation_method: Literal[
        "linear",
        "declining_balance",
        "accelerated",
        "super_accelerated_2026",
    ] | None = None
    used_in_business: bool | None = Field(default=None, description="Assume a capitalized asset used in business.")
    is_new_commissioned_2026: bool | None = Field(default=None, description="New asset acquired or produced and commissioned in the 2026 statutory window.")
    elected_y1_rate_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    # Art. 40^2 ATAD borrowing costs
    in_consolidated_group: bool | None = None
    has_associated_enterprise: bool | None = None
    has_permanent_establishment: bool | None = None
    is_financial_inst_exempt_subcap: bool | None = None
    bnr_eur_ron: Decimal | None = None
    eu_public_infra_ebc_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    opening_cf_affiliated_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    opening_cf_other_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    current_ebc_affiliated_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    current_ebc_other_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    affiliated_sheltered_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    accounting_rev_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    accounting_exp_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    non_taxable_rev_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    tax_depreciation_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Art. 40^3 Exit tax
    exit_route: Literal[
        "head_office_to_foreign_pe",
        "ro_pe_to_foreign",
        "residence_abroad",
        "ro_pe_business_abroad",
    ] | None = None
    loses_ro_tax_right: bool | None = None
    asset_still_linked_to_ro_permanent_establishment: bool | None = None
    temp_finance_return_months: int | None = Field(default=None, ge=0, le=120)
    exit_destination: Literal[
        "eu_member_state",
        "eea_with_mutual_assistance",
        "eea_without_mutual_assistance",
        "third_country",
    ] | None = None
    market_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    tax_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    offsettable_cpf_art167_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    elect_instalments: bool | None = None
    in_bankruptcy_or_liquidation: bool | None = None
    oldest_arrears_days: int | None = Field(default=None, ge=0, le=10000)
    other_arrears_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    joint_liability_art42_10: bool | None = None
    guarantee_provided_10days: bool | None = None
    # Art. 40^5 CFC
    cfc_subject_kind: Literal["foreign_company", "own_foreign_pe"] | None = None
    cfc_control_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    cfc_participation_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    cfc_permanent_establishment_exempt_in_ro: bool | None = None
    foreign_actual_cit_paid_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    notional_ro_cit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    total_entity_revenues_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    total_listed_passive_rev_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    undistributed_listed_passive_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    is_financial_undertaking: bool | None = None
    listed_rev_from_taxpayer_assoc_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    cfc_location: Literal[
        "eu_member_state",
        "eea_with_mutual_assistance",
        "eea_without_mutual_assistance",
        "third_country",
    ] | None = None
    has_substantive_economic_activity: bool | None = None
    has_applicable_treaty_art39: bool | None = None
    foreign_tax_proof_art39_6: bool | None = None
    previously_included_distributed_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    previously_included_disposal_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)

    @staticmethod
    def conditional_facts(get):
        mode = get("mode")
        if mode == "art25_deductibility":
            return {"social": ["early_education_child_month_lei", "private_scholarship_lei"],
                    "vehicle_m1": ["is_extra_management_car"]}.get(get("art25_subkind"), [])
        if mode == "art26_reserves" and get("art26_subkind") == "receivable_impairment":
            return ["is_guaranteed_by_third_party", "is_affiliated_debtor"]
        if mode in ("art28_vehicle_depreciation", "art28_vehicle_disposal"):
            fields = ["is_m1", "vehicle_seats", "is_extra_management_car"]
            seats = get("vehicle_seats")
            above_limit = isinstance(seats, int) and seats > 9
            if get("is_extra_management_car") is not True and get("is_m1") is not False and not above_limit:
                fields.append("vehicle_activity")
                if get("vehicle_activity") == "emergency_security_courier":
                    fields.append("exclusive_service_use")
            if mode == "art28_vehicle_disposal":
                fields.extend(("unamortized_value_lei", "remaining_months"))
            elif get("monthly_depreciation_lei") is None and any(get(field) is not None for field in (
                "entry_value_lei", "useful_life_years", "depreciation_method", "used_in_business",
            )):
                fields.extend(("entry_value_lei", "useful_life_years", "fiscal_year_start_year", "depreciation_method", "used_in_business"))
            else:
                fields.append("monthly_depreciation_lei")
            return fields
        if mode == "art28_depreciation":
            return ["used_in_business"]
        if mode == "art40_2_atad_interest":
            return ["is_financial_inst_exempt_subcap"]
        if mode == "art40_3_exit_tax":
            return ["offsettable_cpf_art167_lei", "elect_instalments", "in_bankruptcy_or_liquidation",
                    "oldest_arrears_days", "other_arrears_lei", "joint_liability_art42_10", "guarantee_provided_10days"]
        if mode == "art40_5_cfc":
            return ["cfc_subject_kind", "cfc_location", "is_financial_undertaking", "listed_rev_from_taxpayer_assoc_lei"]
        return []

    @field_validator(
        "early_education_child_month_lei",
        "private_scholarship_lei",
        "eu_public_infra_ebc_lei",
        "opening_cf_affiliated_lei",
        "opening_cf_other_lei",
        "offsettable_cpf_art167_lei",
        "other_arrears_lei",
        "listed_rev_from_taxpayer_assoc_lei",
        "previously_included_distributed_lei",
        "previously_included_disposal_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "accounting_profit_lei",
        "cit_expense_lei",
        "protocol_expense_lei",
        "salary_expense_fund_lei",
        "other_social_expenses_lei",
        "vehicle_base_expense_lei",
        "vehicle_non_deductible_vat_lei",
        "sponsorship_amount_lei",
        "turnover_lei",
        "cit_before_credit_lei",
        "booked_reserve_addition_lei",
        "opening_reserve_lei",
        "paid_in_capital_lei",
        "receivable_gross_lei",
        "recorded_adjustment_lei",
        "entry_value_lei",
        "elected_y1_rate_pct",
        "current_ebc_affiliated_lei",
        "current_ebc_other_lei",
        "affiliated_sheltered_lei",
        "accounting_rev_lei",
        "accounting_exp_lei",
        "non_taxable_rev_lei",
        "tax_depreciation_lei",
        "market_value_lei",
        "tax_value_lei",
        "cfc_control_pct",
        "cfc_participation_pct",
        "foreign_actual_cit_paid_lei",
        "notional_ro_cit_lei",
        "total_entity_revenues_lei",
        "total_listed_passive_rev_lei",
        "undistributed_listed_passive_lei",
        mode="before",
    )
    @classmethod
    def _val_opt_money(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @field_validator("bnr_eur_ron", mode="before")
    @classmethod
    def _val_opt_fx(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_fx_4dp(v)

    @field_validator("receivable_registered_date", mode="before")
    @classmethod
    def _val_opt_date(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator(
        "temp_finance_return_months",
        "vehicle_mass_kg",
        "vehicle_seats",
        "days_overdue",
        "fiscal_year_start_year",
        "useful_life_years",
        mode="before",
    )
    @classmethod
    def _val_opt_int(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator(
        "art25_subkind",
        "art26_subkind",
        "vehicle_activity",
        "sponsorship_beneficiary_kind",
        "debtor_proceeding",
        "asset_category",
        "depreciation_method",
        "exit_route",
        "exit_destination",
        mode="before",
    )
    @classmethod
    def _val_opt_str(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator(
        "exclusive_business_use",
        "registered_in_anaf_at_contract",
        "is_client_receivable",
        "in_consolidated_group",
        "has_associated_enterprise",
        "has_permanent_establishment",
        "loses_ro_tax_right",
        "asset_still_linked_to_ro_permanent_establishment",
        "has_substantive_economic_activity",
        "has_applicable_treaty_art39",
        "foreign_tax_proof_art39_6",
        mode="before",
    )
    @classmethod
    def _val_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @property
    def vehicle_expenses(self) -> bool:
        return self.mode == "art25_deductibility" and self.art25_subkind == "vehicle_m1"

    @model_serializer(mode="wrap")
    def _profit_inputs(self, handler):
        inputs = handler(self)
        if self.vehicle_expenses:
            # Art. 25 can certify both answers when the user does not know whether use was exclusively for business.
            keys = {"mode", "art25_subkind", *self.VEHICLE_EXPENSE_FIELDS, "exclusive_business_use", "is_extra_management_car"}
            return {key: value for key, value in inputs.items() if key in keys}
        if self.mode in self.VEHICLE_MODES:
            # Only the straight-line schedule uses the fiscal year. Art. 28 uses service-specific exclusivity.
            keys = {"mode", *self.conditional_facts(vars(self).get)}
            if self.mode != "art28_vehicle_cap":
                keys.add("vehicle_activity")
            return {key: value for key, value in inputs.items() if key in keys and value is not None}
        return {key: value for key, value in inputs.items() if key not in self.VEHICLE_ONLY}

    @model_validator(mode="after")
    def _check_mode_required_fields(self) -> "ProfitDeepAtadInput":
        if self.mode in self.VEHICLE_MODES:
            allowed = {"mode", "fiscal_year_start_year", *self.conditional_facts(vars(self).get)}
            allowed.update(("vehicle_activity", "exclusive_business_use"))
            if self.mode == "art28_vehicle_cap":
                allowed.update(("is_m1", "vehicle_seats", "is_extra_management_car"))
                if (self.is_m1 is False or self.is_extra_management_car or self.vehicle_activity not in (None, "ordinary")
                        or (self.vehicle_seats is not None and self.vehicle_seats > 9)):
                    raise fact_conflict(
                        "The standard cap assumes an ordinary M1 car with up to nine seats, within the management limit.",
                        "Plafonul standard presupune un autoturism M1 obișnuit cu cel mult nouă locuri, în limita pentru conducere.",
                    )
            if self.exclusive_service_use and self.exclusive_business_use is False:
                raise fact_conflict(
                    "A vehicle used privately cannot be reserved exclusively for this service.",
                    "Un vehicul folosit și în scop personal nu poate fi rezervat exclusiv acestui serviciu.",
                )
            if self.mode == "art28_vehicle_depreciation":
                if self.asset_category == "other_tangible":
                    allowed.add("asset_category")
                if self.monthly_depreciation_lei is not None:
                    allowed.add("depreciation_method")
                    if self.used_in_business is False:
                        raise fact_conflict(
                            "Monthly tax depreciation requires a business asset.",
                            "Amortizarea fiscală lunară necesită un activ folosit în activitate.",
                        )
                    allowed.add("used_in_business")
                elif self.depreciation_method != "linear":
                    raise fact_conflict(
                        "For a vehicle, give straight-line inputs or the depreciation for the month before the cap.",
                        "Pentru vehicul, indică datele amortizării liniare sau amortizarea lunară înainte de plafonare.",
                    )
            self.reject_fields(*(self.model_fields_set - allowed))
            return self
        if self.vehicle_expenses:
            self.reject_fields(*(self.VEHICLE_ONLY - {"is_m1"}))
            if self.is_m1 is False:
                raise fact_conflict(
                    "The M1 expense calculation conflicts with the stated vehicle category.",
                    "Calculul cheltuielilor pentru M1 nu corespunde categoriei declarate a vehiculului.",
                )
        else:
            self.reject_fields(*self.VEHICLE_ONLY)
        missing: list[str] = []
        if self.mode == "art25_deductibility":
            if self.art25_subkind is None:
                missing.append("art25_subkind")
            elif self.art25_subkind == "protocol":
                req = ("accounting_profit_lei", "cit_expense_lei", "protocol_expense_lei")
                missing.extend(f for f in req if getattr(self, f) is None)
            elif self.art25_subkind == "social":
                req = ("salary_expense_fund_lei", "other_social_expenses_lei")
                missing.extend(f for f in req if getattr(self, f) is None)
            elif self.art25_subkind == "vehicle_m1":
                missing.extend(f for f in self.VEHICLE_EXPENSE_FIELDS if getattr(self, f) is None)
            elif self.art25_subkind == "sponsorship":
                req = ("sponsorship_amount_lei", "turnover_lei", "cit_before_credit_lei", "sponsorship_beneficiary_kind")
                missing.extend(f for f in req if getattr(self, f) is None)
        elif self.mode == "art26_reserves":
            if self.art26_subkind is None:
                missing.append("art26_subkind")
            elif self.art26_subkind == "legal_reserve":
                req = (
                    "accounting_profit_lei",
                    "cit_expense_lei",
                    "booked_reserve_addition_lei",
                    "opening_reserve_lei",
                    "paid_in_capital_lei",
                )
                missing.extend(f for f in req if getattr(self, f) is None)
            elif self.art26_subkind == "receivable_impairment":
                req = (
                    "receivable_gross_lei",
                    "recorded_adjustment_lei",
                    "is_client_receivable",
                    "receivable_registered_date",
                    "days_overdue",
                    "debtor_proceeding",
                )
                missing.extend(f for f in req if getattr(self, f) is None)
        elif self.mode == "art28_depreciation":
            req = ("fiscal_year_start_year", "entry_value_lei", "asset_category", "depreciation_method")
            if self.asset_category == "software":
                self.reject_fields("useful_life_years")
            else:
                req += ("useful_life_years",)
            missing.extend(f for f in req if getattr(self, f) is None)
            if self.depreciation_method in ("accelerated", "super_accelerated_2026") and self.elected_y1_rate_pct is None:
                missing.append("elected_y1_rate_pct")
            if self.fiscal_year_start_year is not None and self.fiscal_year_start_year not in (2025, 2026):
                raise ValueError("Art. 28 supports FY 2025 and FY 2026 only.")
            if self.depreciation_method == "super_accelerated_2026" and self.is_new_commissioned_2026 is None:
                missing.append("is_new_commissioned_2026")
            if self.useful_life_years == 1 and self.asset_category != "software" and self.depreciation_method != "linear":
                raise ValueError("Non-linear recovery requires at least two years.")
            limit = 65 if self.depreciation_method == "super_accelerated_2026" else 50
            if self.elected_y1_rate_pct is not None and self.elected_y1_rate_pct > limit:
                raise ValueError(f"Year-one rate exceeds {limit}% under Art. 28.")
        elif self.mode == "art40_2_atad_interest":
            req = (
                "in_consolidated_group",
                "has_associated_enterprise",
                "has_permanent_establishment",
                "current_ebc_affiliated_lei",
                "current_ebc_other_lei",
                "accounting_rev_lei",
                "accounting_exp_lei",
                "non_taxable_rev_lei",
                "cit_expense_lei",
                "tax_depreciation_lei",
            )
            missing.extend(f for f in req if getattr(self, f) is None)
        elif self.mode == "art40_3_exit_tax":
            req = ("exit_route", "exit_destination", "market_value_lei", "tax_value_lei")
            missing.extend(f for f in req if getattr(self, f) is None)
            if self.exit_route == "residence_abroad":
                if self.asset_still_linked_to_ro_permanent_establishment is None:
                    missing.append("asset_still_linked_to_ro_permanent_establishment")
            elif self.loses_ro_tax_right is None:
                missing.append("loses_ro_tax_right")
        elif self.mode == "art40_5_cfc":
            if self.cfc_subject_kind == "own_foreign_pe" and "cfc_permanent_establishment_exempt_in_ro" not in self.model_fields_set:
                missing.append("cfc_permanent_establishment_exempt_in_ro")
            if self.total_listed_passive_rev_lei is not None and self.total_entity_revenues_lei is not None:
                if not self.listed_rev_from_taxpayer_assoc_lei <= self.total_listed_passive_rev_lei <= self.total_entity_revenues_lei:
                    raise ValueError("Check related, listed and total revenue components.")
            req = (
                "foreign_actual_cit_paid_lei",
                "notional_ro_cit_lei",
                "total_entity_revenues_lei",
                "total_listed_passive_rev_lei",
                "undistributed_listed_passive_lei",
            )
            missing.extend(f for f in req if getattr(self, f) is None)
            if self.cfc_subject_kind == "foreign_company":
                for f in ("cfc_control_pct", "cfc_participation_pct"):
                    if getattr(self, f) is None:
                        missing.append(f)
        if missing:
            raise fact_missing(*missing)
        if self.mode == "art40_2_atad_interest" and not self.has_associated_enterprise:
            if self.current_ebc_affiliated_lei or self.opening_cf_affiliated_lei:
                raise ValueError("Affiliated borrowing costs require an associated enterprise.")
        if self.mode == "art40_3_exit_tax" and self.oldest_arrears_days and not self.other_arrears_lei:
            raise ValueError("Arrears cannot have an age without an outstanding amount.")
        if self.mode == "art40_5_cfc":
            if self.undistributed_listed_passive_lei > self.total_listed_passive_rev_lei:
                raise ValueError("Undistributed listed income exceeds total listed income.")
            if self.cfc_subject_kind == "foreign_company" and self.cfc_control_pct < self.cfc_participation_pct:
                raise ValueError("Aggregate control cannot be below the participation included in it.")
        return self


# ---------------------------------------------------------------------------
# Engine 17: banks_icas_luxury (RoFiscal.Articles.TitleIIs1_Xs1)
# ---------------------------------------------------------------------------
class BankShareObservation(FactInput):
    bank_lei: Decimal = Field(ge=0, le=10**12, decimal_places=2)
    sector_lei: Decimal = Field(gt=0, le=10**12, decimal_places=2)


class BanksIcasLuxuryInput(FactInput):
    prior_year_observations: list[BankShareObservation] | None = Field(default=None)
    complete_prior_year_mean: bool | None = Field(default=None, description="All prior-year observations supplied, or the single ratio exactly represents their arithmetic mean.")
    h2_2025_turnover_lei: Decimal | None = Field(default=None, ge=-MAX_MONEY_LEI, le=MAX_MONEY_LEI, decimal_places=2,
        description="July through quarter end. Supply January-June only in the ordinary turnover fields.")
    additional_active_caens: list[int] | None = Field(default=None)
    regulated_vt_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    vs_kind: Literal["nonTaxableArt23_24", "productInventoryCostRev", "wipServicesCostRev",
                     "selfConstructedAssetRev", "subsidyRev", "insuranceIndemnityRev", "exciseOffsetRev"] | None = None
    icas_assets_date: date | None = None
    icas_assets_eligible: bool | None = Field(default=None, description="Eligible under the applicable OMF order, non-regulated and no overlap between I and A.")
    notice_valid: bool | None = Field(default=None, description="Local Art. 500^2 notice received and verified, including all mandatory particulars.")
    mode: Literal[
        "bank_turnover_art46_1",
        "icas_oil_gas_art46_2",
        "luxury_building_art500_1",
        "luxury_car_art500_1",
    ]
    # Shared FY / quarter for Title II^1
    fiscal_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    quarter: Literal["q1", "q2", "q3", "q4"] | None = None
    prior_quarters_tax_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Bank turnover tax (Art. 46^1)
    bank_entity_kind: Literal[
        "ro_credit_institution",
        "foreign_credit_branch",
        "non_credit_institution",
    ] | None = None
    ref_date: date | None = None
    bank_net_assets_lei: Decimal | None = Field(default=None, ge=0, le=Decimal("1000000000000"))
    sector_total_net_assets_lei: Decimal | None = Field(default=None, ge=0, le=Decimal("1000000000000"))
    interest_income_lei: Decimal | None = Field(default=None, ge=-MAX_MONEY_LEI, le=MAX_MONEY_LEI)
    fee_commission_income_lei: Decimal | None = Field(default=None, ge=-MAX_MONEY_LEI, le=MAX_MONEY_LEI)
    other_turnover_net_lei: Decimal | None = Field(default=None, ge=-MAX_MONEY_LEI, le=MAX_MONEY_LEI)
    # ICAS oil & gas (Art. 46^2)
    icas_entity_status: Literal[
        "ro_legal_person",
        "ro_art15_exempt",
        "foreign_with_pe",
        "foreign_without_pe_eu",
        "foreign_without_pe_non_eu",
    ] | None = None
    supplies_in_or_from_romania: bool | None = None
    principal_caen: int | None = Field(default=None, ge=100, le=9999)
    active_caen: int | None = Field(default=None, ge=100, le=9999)
    anre_status: Literal["unregulated", "mixed_regulated", "exclusively_regulated"] | None = None
    para1_3_sales: Literal[
        "no_listed_ancillary",
        "only_listed_ancillary",
        "mixed_listed_and_motor_fuel",
    ] | None = None
    prior_quarter_activity: Literal[
        "unknown",
        "never_had",
        "conducted_prior_q",
        "ceased_prior_or_earlier",
    ] | None = None
    vt_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    vs_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    indicator_i_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    indicator_a_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Title X^1 Luxury building & car (Arts. 500^1-500^3)
    tax_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    owner_kind: Literal["individual", "legal_person"] | None = None
    located_in_romania: bool | None = None
    is_residential: bool | None = None
    owned_on_dec31_prior_year: bool | None = None
    taxable_value_art457_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    communicated_taxable_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    share_num: int | None = Field(default=None, ge=0, le=10000)
    share_den: int | None = Field(default=None, ge=1, le=10000)
    registered_in_romania: bool | None = None
    acquisition_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    handover_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)

    @staticmethod
    def conditional_facts(get):
        mode = get("mode")
        if banks_luxury_dated_before_coverage(mode, get("fiscal_year"), get("tax_year")):
            return []
        if mode == "bank_turnover_art46_1":
            return ["fiscal_year", "quarter", "bank_entity_kind", "fee_commission_income_lei", "other_turnover_net_lei"]
        if mode == "icas_oil_gas_art46_2":
            return ["fiscal_year", "quarter", "icas_entity_status", "principal_caen", "active_caen", "additional_active_caens",
                    "anre_status", "para1_3_sales", "vs_lei", "indicator_i_lei", "indicator_a_lei"]
        if mode == "luxury_building_art500_1":
            # Art. 500^1 (1) a): only individuals owe the building tax, so a legal person's other facts are not asked.
            if get("owner_kind") == "legal_person":
                return ["tax_year", "owner_kind"]
            return ["tax_year", "owner_kind", "located_in_romania", "is_residential", "owned_on_dec31_prior_year",
                    "share_num", "share_den", "notice_valid"]
        return ["tax_year", "owner_kind", "registered_in_romania"]

    @field_validator(
        "fee_commission_income_lei",
        "other_turnover_net_lei",
        "vs_lei",
        "indicator_i_lei",
        "indicator_a_lei",
        mode="before",
    )
    @classmethod
    def _val_money(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "prior_quarters_tax_lei",
        "bank_net_assets_lei",
        "sector_total_net_assets_lei",
        "interest_income_lei",
        "vt_lei",
        "taxable_value_art457_lei",
        "communicated_taxable_value_lei",
        "acquisition_value_lei",
        mode="before",
    )
    @classmethod
    def _val_opt_money(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @field_validator("ref_date", mode="before")
    @classmethod
    def _val_opt_date(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("handover_year", mode="before")
    @classmethod
    def _val_opt_int(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("supplies_in_or_from_romania", mode="before")
    @classmethod
    def _val_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @property
    def dated_before_coverage(self) -> bool:
        return banks_luxury_dated_before_coverage(self.mode, self.fiscal_year, self.tax_year)

    @model_validator(mode="after")
    def _check_share(self) -> "BanksIcasLuxuryInput":
        if self.mode.startswith("luxury_"):
            self.reject_fields("fiscal_year", "quarter")
        else:
            self.reject_fields("tax_year")
        if self.dated_before_coverage:
            return self  # Lean answers a year before coverage before it reads any other fact.
        if self.mode == "luxury_building_art500_1" and self.owner_kind == "legal_person":
            return self  # Lean answers zero for a legal person before it reads the building facts.
        if self.mode == "bank_turnover_art46_1":
            if self.ref_date:
                end = {"q1": (3, 31), "q2": (6, 30), "q3": (9, 30), "q4": (12, 31)}[self.quarter]
                if self.ref_date != date(self.fiscal_year, *end):
                    raise ValueError("ref_date must be the calendar quarter end.")
            split = self.fiscal_year == 2025 and self.quarter in ("q3", "q4")
            if split != (self.h2_2025_turnover_lei is not None):
                raise ValueError("Separate H1 and h2_2025_turnover_lei for Q3/Q4 2025 only.")
            if self.prior_year_observations and (self.bank_net_assets_lei is not None or self.sector_total_net_assets_lei is not None):
                raise ValueError("Supply a series or one certified annual ratio.")
            if (self.fiscal_year == 2026 or split) and self.bank_entity_kind != "non_credit_institution":
                if self.complete_prior_year_mean is not True:
                    raise ValueError("Confirm complete_prior_year_mean under Art. 46^1.")
                if not self.prior_year_observations and (self.bank_net_assets_lei is None or not self.sector_total_net_assets_lei or self.bank_net_assets_lei > self.sector_total_net_assets_lei):
                    raise ValueError("Supply prior_year_observations or a valid annual ratio.")
                if any(obs.bank_lei > obs.sector_lei for obs in self.prior_year_observations or []):
                    raise ValueError("Bank assets exceed sector assets.")
        elif self.mode == "icas_oil_gas_art46_2":
            if not {"principal_caen", "active_caen", "anre_status"} <= self.model_fields_set:
                raise ValueError("Supply principal_caen, active_caen and anre_status.")
            if any(not 100 <= code <= 9999 for code in self.additional_active_caens):
                raise ValueError("Invalid active CAEN.")
            if self.anre_status == "mixed_regulated" and self.regulated_vt_lei is None:
                raise ValueError("Separate regulated_vt_lei from total VT. Vs, I and A must exclude regulated amounts.")
            if self.anre_status == "mixed_regulated" and self.vt_lei is not None and not 0 < self.regulated_vt_lei < self.vt_lei:
                raise ValueError("Mixed activities require positive regulated and unregulated revenue.")
            if self.regulated_vt_lei is not None and self.anre_status != "mixed_regulated":
                raise ValueError("Use regulated_vt_lei only for mixed activities.")
            if self.vt_lei is not None and (self.regulated_vt_lei or 0) + self.vs_lei > self.vt_lei:
                raise ValueError("Regulated revenue plus unregulated Vs exceeds VT.")
            if self.vs_lei and not self.vs_kind:
                raise ValueError("Supply one non-regulated vs_kind per calculation.")
            if (self.indicator_i_lei or self.indicator_a_lei) and (not self.icas_assets_date or self.icas_assets_eligible is None):
                raise ValueError("Supply icas_assets_date and icas_assets_eligible for the asset cohort.")
            if self.icas_entity_status.startswith("foreign_without_pe") and self.additional_active_caens:
                raise ValueError("Foreign non-PE calculation requires a single documented Romanian supply activity.")
        elif self.mode == "luxury_building_art500_1":
            if self.notice_valid:
                if self.communicated_taxable_value_lei is None:
                    raise fact_missing("communicated_taxable_value_lei")
                if self.taxable_value_art457_lei is not None and self.taxable_value_art457_lei != self.communicated_taxable_value_lei:
                    raise ValueError("The valid notice must match the assessed building value.")
                self.taxable_value_art457_lei = self.communicated_taxable_value_lei
        if self.mode == "luxury_building_art500_1" and self.share_num > self.share_den:
            raise ValueError("share_num cannot exceed share_den.")
        required_by_mode: dict[str, tuple[str, ...]] = {
            "bank_turnover_art46_1": ("ref_date", "interest_income_lei"),
            "icas_oil_gas_art46_2": ("vt_lei",),
            "luxury_building_art500_1": ("taxable_value_art457_lei",),
            "luxury_car_art500_1": ("acquisition_value_lei", "handover_year"),
        }
        missing = [fld for fld in required_by_mode.get(self.mode, ()) if getattr(self, fld) is None]
        if missing:
            raise fact_missing(*missing)
        return self


# ---------------------------------------------------------------------------
# Engine 18: title9_permits_ads_shows (RoFiscal.Articles.TitleIX_Rem)
# ---------------------------------------------------------------------------
class Title9PermitsAdsShowsInput(FactInput):
    mode: Literal[
        "urbanism_cert",
        "building_permit",
        "horeca_visa",
        "advertising_contract",
        "display_board",
        "shows_tax",
        "permit_refund_deadline",
    ]
    # Shared LocalTaxContext (Arts. 489, 491)
    fiscal_year: CalendarYear = Field(..., ge=1000, le=9999, description="Fiscal year of the local fee. The council rates, the indexation factor and its adoption are those of this year.")
    cumulative_index_factor: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    hcl_adopted_indexation: bool | None = None
    hcl_additional_quota_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("200"))
    hcl_rate_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    hcl_rate_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    mandatory_exemption: Literal[
        "none",
        "war_veteran",
        "place_of_worship",
        "public_institution",
        "concession_motorway_railway",
        "natural_disaster",
        "persecuted_dl118_og105",
        "state_transport_infrastructure",
        "public_interest_works",
        "education_youth_sports",
        "testamentary_foundation",
        "free_social_services_ngo",
    ] | None = None
    # Urbanism cert & HoReCa shared area
    urbanism_zone: Literal["urban", "rural"] | None = None
    area_sqm: Decimal | None = Field(default=None, ge=0, le=Decimal("10000000"))
    # Building permit (Art. 474(5)-(7))
    permit_kind: Literal["residential_or_annex", "non_residential_or_other"] | None = None
    owner_type: Literal["natural_person", "legal_person"] | None = None
    permit_stage: Literal["issuance", "regularization"] | None = None
    works_value_excl_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    art457_taxable_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # HoReCa visa (Art. 475(3))
    caen_group_3digit: int | None = Field(default=None, ge=100, le=999)
    # Advertising contract (Art. 477)
    advertising_channel: Literal[
        "other_contractual_publicity",
        "written_press",
        "radio",
        "television",
        "internet",
    ] | None = None
    contract_value_excl_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    decoration_maintenance_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    is_public_institution: bool | None = None
    advertises_economic_activity: bool | None = None
    contract_month: int | None = Field(default=None, ge=1, le=12)
    # Outdoor display board (Art. 478)
    display_exclusion: Literal["none", "art477_contract", "leased_to_third_party", "inside_building", "public_information", "non_dedicated_vehicle"] | None = None
    is_final_display_user: bool | None = None
    placed_in_public_place: bool | None = None
    sole_board_in_budget: bool | None = None
    display_placement_kind: Literal[
        "at_place_of_economic_activity",
        "other_display_or_panel",
    ] | None = None
    board_length_m: Decimal | None = Field(default=None, ge=0, le=Decimal("1000"))
    board_width_m: Decimal | None = Field(default=None, ge=0, le=Decimal("1000"))
    billed_months: int | None = Field(default=None, ge=1, le=12)
    placement_date: date | None = None
    # Shows tax (Arts. 480-483)
    show_category: Literal["theatre_concert_cinema_sports", "other_artistic_event"] | None = None
    ticket_receipts_excl_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    charity_contribution_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI)
    written_charity_contract_before_sales: bool | None = None
    is_humanitarian_show: bool | None = None
    humanitarian_sponsorship_registered_prior: bool | None = None
    show_month: int | None = Field(default=None, ge=1, le=12)
    # Permit refund & CPC Art. 181(1)(2) free-day deadline (HG pct. 141(d))
    initial_paid_fee_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    permit_expiry_date: date | None = None
    request_date: date | None = None
    works_started: bool | None = None
    extension_requested: bool | None = None
    non_commencement_certified: bool | None = None

    @staticmethod
    def conditional_facts(get):
        return ["advertising_channel"] if get("mode") == "advertising_contract" else []

    @field_validator(
        "decoration_maintenance_lei",
        "charity_contribution_lei",
        mode="before",
    )
    @classmethod
    def _val_dec2(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "area_sqm",
        "works_value_excl_vat_lei",
        "contract_value_excl_vat_lei",
        "board_length_m",
        "board_width_m",
        "ticket_receipts_excl_vat_lei",
        "initial_paid_fee_lei",
        "hcl_additional_quota_pct",
        "hcl_rate_lei",
        "hcl_rate_pct",
        "art457_taxable_value_lei",
        mode="before",
    )
    @classmethod
    def _val_opt_dec2(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return _check_decimal_2dp(v)

    @field_validator("cumulative_index_factor", mode="before")
    @classmethod
    def _val_opt_factor(cls, v: Any) -> Decimal | None:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        try:
            d = Decimal(str(v))
        except (InvalidOperation, ValueError) as exc:
            raise ValueError(f"Invalid decimal factor: {v!r}") from exc
        if not d.is_finite() or d < 0 or d > Decimal("100"):
            raise ValueError(f"cumulative_index_factor must be in [0, 100], got {d}.")
        scaled = d * Decimal(10000)
        if scaled != scaled.to_integral_value():
            raise ValueError("cumulative_index_factor must have at most 4 decimal places.")
        return d

    @field_validator("placement_date", "permit_expiry_date", "request_date", mode="before")
    @classmethod
    def _val_opt_date(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator("caen_group_3digit", "contract_month", "billed_months", "show_month", mode="before")
    @classmethod
    def _val_opt_int(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator(
        "urbanism_zone",
        "permit_kind",
        "owner_type",
        "permit_stage",
        "show_category",
        mode="before",
    )
    @classmethod
    def _val_opt_str(cls, v: Any) -> Any:
        if v is None:
            return None
        if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
            return None
        return v

    @field_validator(
        "hcl_adopted_indexation",
        "is_public_institution",
        "advertises_economic_activity",
        "is_final_display_user",
        "placed_in_public_place",
        "written_charity_contract_before_sales",
        "is_humanitarian_show",
        "humanitarian_sponsorship_registered_prior",
        "works_started",
        "extension_requested",
        "non_commencement_certified", "sole_board_in_budget",
        mode="before",
    )
    @classmethod
    def _val_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_material_relief_facts(self) -> "Title9PermitsAdsShowsInput":
        if self.mode == "display_board" and self.placement_date and self.placement_date.year == self.fiscal_year:
            if self.billed_months and self.billed_months > 13 - self.placement_date.month:
                raise ValueError("Billed months cannot include months before placement.")
        if self.mode in ("urbanism_cert", "building_permit", "horeca_visa"):
            self.reject_fields("is_public_institution")
        if self.owner_type == "legal_person" and self.mandatory_exemption in ("war_veteran", "persecuted_dl118_og105"):
            raise ValueError("A personal exemption requires a natural person.")
        if self.is_humanitarian_show is False and self.humanitarian_sponsorship_registered_prior:
            raise ValueError("Humanitarian sponsorship requires a humanitarian show.")
        if self.mode == "display_board" and self.placement_date and self.placement_date.year > self.fiscal_year:
            raise ValueError("The display cannot be placed after the tax year.")
        if self.mode == "permit_refund_deadline" and self.permit_expiry_date and self.permit_expiry_date.year != self.fiscal_year:
            raise ValueError("The refund calculation covers permits expiring in the fiscal year. The request can follow in the next year.")
        required_by_mode: dict[str, tuple[str, ...]] = {
            "urbanism_cert": ("urbanism_zone", "area_sqm", "mandatory_exemption"),
            "building_permit": ("permit_kind", "owner_type", "permit_stage", "works_value_excl_vat_lei", "mandatory_exemption"),
            "horeca_visa": ("caen_group_3digit", "area_sqm", "mandatory_exemption"),
            "advertising_contract": ("contract_value_excl_vat_lei", "contract_month", "is_public_institution"),
            "display_board": ("board_length_m", "board_width_m", "billed_months", "is_public_institution"),
            "shows_tax": ("show_category", "ticket_receipts_excl_vat_lei", "show_month", "is_humanitarian_show"),
            "permit_refund_deadline": ("initial_paid_fee_lei", "permit_expiry_date", "request_date"),
        }
        missing = [fld for fld in required_by_mode.get(self.mode, ()) if getattr(self, fld) is None]
        if self.mode == "display_board":
            hg151_non_liable = (self.is_final_display_user is False) or (self.placed_in_public_place is False)
            decisive_excl = self.display_exclusion in (
                "leased_to_third_party",
                "inside_building",
                "public_information",
                "non_dedicated_vehicle",
            )
            if (
                self.is_public_institution
                and self.advertises_economic_activity is None
                and not hg151_non_liable
                and not decisive_excl
            ):
                missing.append("advertises_economic_activity")
            if (
                not hg151_non_liable
                and not (self.is_public_institution and self.advertises_economic_activity is False)
                and self.display_exclusion is None
            ):
                missing.append("display_exclusion")
            if (
                not hg151_non_liable
                and self.display_exclusion == "none"
                and self.display_placement_kind is None
                and not (self.is_public_institution and self.advertises_economic_activity is False)
            ):
                missing.append("display_placement_kind")
        if self.mode == "building_permit" and self.permit_stage == "regularization" and self.initial_paid_fee_lei is None:
            missing.append("initial_paid_fee_lei")
        if missing:
            raise fact_missing(*missing)
        return self


# ---------------------------------------------------------------------------
# Calculation names and input models
# ---------------------------------------------------------------------------


EngineName = Literal[
    "fiscal_rule",
    "d212",
    "pfa_vs_micro",
    "micro_eligibility",
    "profit_imca",
    "dividend_2025_vs_2026",
    "cpf_deadlines_and_accessories",
    "cpf_prescription",
    "vat_housing_and_sme",
    "corpus_lookup",
    "title6_nonresidents",
    "title7_vat_operations",
    "title8_excises",
    "title9_10_local_construction",
    "payroll_2025_2026",
    "capgains_crypto_pensions",
    "profit_deep_atad",
    "banks_icas_luxury",
    "title9_permits_ads_shows",
    "vat_special_regimes",
    "cit_intl_and_pillar2",
    "dtt_and_eu_a1",
    "title9_full_exemptions",
    "cpf_full_procedure",
    "compliance_efactura_saft_etransport",
    "vat_residual_and_eu_sme",
    "proc_sanctions",
    "cit_residual_and_bonus_3pct",
    "pit_ssc_residual_and_cei",
    "company_payout_comparison",
    "norme_lookup",
]

# The inputs that say which calculation an engine runs. The model reads them from the question; no user is asked.
CALCULATION_SELECTORS = frozenset({"mode", "query_kind", "rule"})

ENGINE_INPUT_MODELS: dict[str, type[BaseModel]] = {
    "fiscal_rule": RuleSelection,
    "d212": D212Input,
    "pfa_vs_micro": PfaVsMicroInput,
    "micro_eligibility": MicroEligibilityInput,
    "profit_imca": ProfitImcaInput,
    "dividend_2025_vs_2026": DividendCompareInput,
    "cpf_deadlines_and_accessories": CpfDeadlinesAccessoriesInput,
    "cpf_prescription": CpfPrescriptionInput,
    "vat_housing_and_sme": VatHousingSmallEnterpriseInput,
    "corpus_lookup": CorpusLookupInput,
    "title6_nonresidents": Title6NonResidentsInput,
    "title7_vat_operations": Title7VatOperationsInput,
    "title8_excises": Title8ExcisesInput,
    "title9_10_local_construction": Title910LocalConstructionInput,
    "payroll_2025_2026": Payroll20252026Input,
    "capgains_crypto_pensions": CapitalGainsVirtualCurrencyPensionsInput,
    "profit_deep_atad": ProfitDeepAtadInput,
    "banks_icas_luxury": BanksIcasLuxuryInput,
    "title9_permits_ads_shows": Title9PermitsAdsShowsInput,
    "norme_lookup": MethodologicalNormsLookupInput,
    **TIER2_3_ENGINE_INPUT_MODELS,
}

def input_model(engine: str, params: dict) -> type[BaseModel]:
    if engine == "fiscal_rule":
        selected = RuleSelection.model_validate({"rule": params.get("rule")})
        return model_for(selected.rule)
    return ENGINE_INPUT_MODELS[engine]


AnyEngineInput = Union[
    RuleSelection,
    D212Input,
    PfaVsMicroInput,
    MicroEligibilityInput,
    ProfitImcaInput,
    DividendCompareInput,
    CpfDeadlinesAccessoriesInput,
    CpfPrescriptionInput,
    VatHousingSmallEnterpriseInput,
    CorpusLookupInput,
    Title6NonResidentsInput,
    Title7VatOperationsInput,
    Title8ExcisesInput,
    Title910LocalConstructionInput,
    Payroll20252026Input,
    CapitalGainsVirtualCurrencyPensionsInput,
    ProfitDeepAtadInput,
    BanksIcasLuxuryInput,
    Title9PermitsAdsShowsInput,
    VatSpecialRegimesInput,
    CitIntlPillar2Input,
    TreatyAndEuA1Input,
    Title9FullExemptionsInput,
    CpfFullProcedureInput,
    Compliance2026Input,
    VatResidualEuSmallEnterpriseInput,
    ProcSanctionsInput,
    CitResidualBonus3PctInput,
    PitSscResidualCeiInput,
    CompanyPayoutInput,
    MethodologicalNormsLookupInput,
]
