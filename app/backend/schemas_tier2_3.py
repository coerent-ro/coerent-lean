# ABOUTME: Strict Pydantic input contracts for the 10 Tier 2 and Tier 3 live Lean 4.36.0 tax engines.
# ABOUTME: Enforces zero silent defaults on mode-specific amounts, dates, rates, and legal flags.

from __future__ import annotations

import re
from datetime import date
from decimal import Decimal, InvalidOperation
from typing import Any, Literal, get_args

from pydantic import Field, field_validator, model_serializer, model_validator

from app.backend.counties import county_directory, county_norms_year
from app.backend.schema_common import (
    CalendarYear,
    DayText,
    MAX_MONEY_LEI,
    FactInput,
    StrictModel,
    _check_decimal_2dp,
    _check_fx_4dp,
    _coerce_tribool,
    _safe_pos_decimal,
    check_union_turnover,
    fact_conflict,
    fact_missing,
)

ISO2_PATTERN = re.compile(r"^[A-Z]{2}$")
ISO_DATE_PATTERN = re.compile(r"^\d{4}-\d{2}-\d{2}$")

# Exact 90 bilateral DTT partner ISO2 codes pinned in RoFiscal.OtherActs.TreatyCrossBorder.
OFFICIAL_DTT_ISO2_CODES: frozenset[str] = frozenset(
    {
        "AD", "AE", "AL", "AM", "AT", "AU", "AZ", "BA", "BD", "BE",
        "BG", "BY", "CA", "CH", "CN", "CY", "CZ", "DE", "DK", "DZ",
        "EC", "EE", "EG", "ES", "ET", "FI", "FR", "GB", "GE", "GR",
        "HK", "HR", "HU", "ID", "IE", "IL", "IN", "IR", "IS", "IT",
        "JO", "JP", "KP", "KR", "KW", "KZ", "LB", "LI", "LK", "LT",
        "LU", "LV", "MA", "MD", "ME", "MK", "MT", "MX", "MY", "NA",
        "NG", "NL", "NO", "PH", "PK", "PL", "PT", "QA", "RS", "RU",
        "SA", "SD", "SE", "SG", "SI", "SK", "SM", "SY", "TH", "TJ",
        "TM", "TN", "TR", "UA", "US", "UY", "UZ", "VN", "ZA", "ZM",
    }
)


def _opt_str(v: Any) -> Any:
    if v is None:
        return None
    if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
        return None
    return v


def _opt_offense_kind(v: Any) -> Any:
    """Preserve literal 'none' (no offense) while still mapping blank/unknown/null to None."""
    if v is None:
        return None
    if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null"):
        return None
    return v


def _opt_money(v: Any) -> Decimal | None:
    if v is None:
        return None
    if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
        return None
    return _check_decimal_2dp(v)


def _opt_fx(v: Any) -> Decimal | None:
    if v is None:
        return None
    if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
        return None
    return _check_fx_4dp(v)


def _opt_purity(v: Any) -> Decimal | None:
    if v is None:
        return None
    if isinstance(v, bool):
        raise ValueError("Purity must be a number, not a boolean.")
    if isinstance(v, str):
        s = v.strip()
        if s.lower() in ("", "unknown", "null", "none"):
            return None
        v = s
    try:
        d = Decimal(str(v))
    except Exception as exc:
        raise ValueError("Purity must be a valid decimal number.") from exc
    if not d.is_finite():
        raise ValueError("Purity must be finite.")
    return d


def _opt_int(v: Any) -> Any:
    if v is None:
        return None
    if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
        return None
    return v


def _opt_date(v: Any) -> Any:
    if v is None:
        return None
    if isinstance(v, str) and v.strip().lower() in ("", "unknown", "null", "none"):
        return None
    return v


def _get_field(obj: Any, key: str) -> Any:
    if isinstance(obj, dict):
        return obj.get(key)
    return getattr(obj, key, None)


def _validate_required_mode_fields(engine: str, obj: Any) -> None:
    mode = _get_field(obj, "mode")
    req = get_tier2_3_required_fields(engine, obj)
    missing = [fld for fld in req if getattr(obj, fld) is None]
    if missing:
        raise fact_missing(*missing)


# ---------------------------------------------------------------------------
# Engine 19: vat_special_regimes (RoFiscal.Articles.VatSpecial)
# ---------------------------------------------------------------------------
VAT_SPECIAL_REQUIRED: dict[str, tuple[str, ...]] = {
    "toms_art311": ("supply_date", "standalone_passenger_transport"),
    "second_hand_margin_art312": (
        "supply_date",
        "goods_category",
        "acquisition_channel",
        "rate_track",
    ),
    "investment_gold_art313": ("supply_date", "gold_item_kind", "gold_supplier_kind", "taxable_base_lei"),
    "oss_ioss_art314_315": ("oss_scheme", "reporting_year"),
    "vat_fiscal_group_art269_9": ("formation_date", "member_count"),
    "capital_goods_art305": (
        "event_date",
        "capital_asset_class",
        "start_year",
        "initial_deductible_vat_lei",
        "initial_deducted_vat_lei",
        "art305_event_kind",
    ),
}


class VatSpecialRegimesInput(FactInput):
    mode: Literal[
        "toms_art311",
        "second_hand_margin_art312",
        "investment_gold_art313",
        "oss_ioss_art314_315",
        "vat_fiscal_group_art269_9",
        "capital_goods_art305",
    ]
    # Shared supply / event dates
    supply_date: date | None = None
    event_date: date | None = None
    formation_date: date | None = None
    # TOMS Art. 311 (all Option Bool fields default None -> Lean blocks if omitted!)
    intermediary_under_286_4e: bool | None = None
    acts_in_own_name: bool | None = None
    uses_supplies_of_others: bool | None = None
    agency_in_ro: bool | None = None
    supplying_est_in_ro: bool | None = None
    traveller_is_natural_person: bool | None = None
    has_components_outside_ro: bool | None = None
    opted_normal_regime: bool | None = None
    standalone_passenger_transport: bool | None = None
    trip_scope: Literal["inside_eu", "outside_eu", "mixed_eu_non_eu"] | None = None
    outside_eu_share_num: int | None = Field(default=None, ge=0, le=10000)
    outside_eu_share_den: int | None = Field(default=None, ge=1, le=10000)
    customer_payment_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    direct_costs_incl_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Art. 312 Second-hand margin
    goods_category: Literal["second_hand_good", "work_of_art", "collectible", "antique"] | None = None
    antique_age_years: int | None = Field(default=None, ge=0, le=10000)
    acquisition_channel: Literal[
        "from_non_taxable_person",
        "from_exempt_art292_2g",
        "from_small_enterprise_capital_good",
        "from_dealer_under_margin",
        "art_from_author",
        "other_purchase",
    ] | None = None
    rate_track: Literal["standard", "reduced_11"] | None = None
    reduced_basis_art291: Literal["qualifying_publication"] | None = None
    second_hand_eligible_hg86: bool | None = None
    is_taxable_dealer: bool | None = None
    bought_inside_eu: bool | None = None
    prior_exemption_or_refund_art312_11a: bool | None = None
    is_exempt_ics_new_transport_art312_11b: bool | None = None
    opted_art312_3: bool | None = None
    is_exempt_export: bool | None = None
    sale_price_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    purchase_price_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Art. 313 Investment gold
    bullion_market_accepted: bool | None = None
    coin_legal_tender: bool | None = None
    normal_sale_price_lei: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI)
    contained_gold_value_lei: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI)
    gold_item_kind: Literal["investment_bar", "investment_coin", "raw_gold_325", "ordinary_gold"] | None = None
    gold_purity_per_thousand: Decimal | None = Field(default=None, ge=0, le=1000, decimal_places=6, allow_inf_nan=False)
    gold_weight_mg: int | None = Field(default=None, ge=1, le=1000000000)
    gold_coin_mint_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    gold_supplier_kind: Literal["producer_or_transformer", "industrial_trader", "intermediary", "other"] | None = None
    buyer_is_taxable_person: bool | None = None
    option_to_tax_notified: bool | None = None
    option_notice_date: date | None = None
    same_day_notice_prior_to_supply: bool | None = None
    supply_place_in_ro: bool | None = None
    is_exempt_export_or_ics: bool | None = None
    supplier_vat_reg_art316: bool | None = None
    buyer_vat_reg_art316: bool | None = None
    taxable_base_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Art. 314 / 315 / 315^2 OSS & IOSS
    supplier_established_in_consumption_ms: bool | None = None
    payment_accepted_date: date | None = None
    agreement_country: bool | None = None
    dispatched_from_agreement_country: bool | None = None
    customs_valid_id_provided: bool | None = None
    import_declaration_date: date | None = None
    customs_id_date: date | None = None
    customs_id_timely_same_day: bool | None = None
    oss_scheme: Literal["union_oss", "ioss"] | None = None
    oss_supply_kind: Literal[
        "intra_eu_distance_sale",
        "domestic_deemed_supplier",
        "cross_border_b2c_service",
    ] | None = None
    is_margin_scheme_good: bool | None = None
    supplier_has_eu_seat: bool | None = None
    registered_in_ro_msid: bool | None = None
    uses_art310_1_small_enterprise_in_consumption_ms: bool | None = None
    reporting_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    reporting_quarter: int | None = Field(default=None, ge=1, le=4)
    reporting_month: int | None = Field(default=None, ge=1, le=12)
    consignment_value_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    is_excisable_good: bool | None = None
    ioss_supplier_route: Literal[
        "established_in_eu",
        "eu_intermediary_single",
        "non_eu_without_intermediary",
    ] | None = None
    # Art. 269(9) VAT Fiscal Group
    member_count: int | None = Field(default=None, ge=1, le=50)
    all_members_in_ro: bool | None = None
    all_taxable_persons: bool | None = None
    all_legally_independent: bool | None = None
    close_links_org_fin_econ: bool | None = None
    minimum_common_capital_pct: Decimal | None = Field(
        default=None, ge=0, le=100, decimal_places=4,
        description="Lowest direct or indirect capital percentage held by the same owners across all members.",
    )
    exclusive_group_membership: bool | None = None
    group_commitment_years: int | None = Field(default=None, ge=0, le=100, strict=True)
    same_vat_period: bool | None = None
    # Art. 305 Capital goods adjustment
    capital_asset_class: Literal["movable_5yr", "immovable_20yr", "repair_or_maintenance"] | None = None
    start_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    initial_deductible_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    initial_deducted_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    art305_event_kind: Literal[
        "annual_change_to_exempt",
        "annual_pro_rata",
        "one_shot_transition_to_sme",
        "one_shot_exempt_sale",
        "one_shot_taxable_sale_recovery",
        "cessation_scrapping",
    ] | None = None
    current_definitive_pro_rata_pct: int | None = Field(default=None, ge=0, le=100)
    collected_sale_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)

    @field_validator(
        "customer_payment_lei",
        "direct_costs_incl_vat_lei",
        "sale_price_lei",
        "purchase_price_lei",
        "taxable_base_lei",
        "normal_sale_price_lei", "contained_gold_value_lei",
        "consignment_value_eur",
        "initial_deductible_vat_lei",
        "initial_deducted_vat_lei",
        "collected_sale_vat_lei",
        mode="before",
    )
    @classmethod
    def _v_money(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator("supply_date", "event_date", "formation_date", "option_notice_date", "payment_accepted_date", "import_declaration_date", "customs_id_date", mode="before")
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator("gold_purity_per_thousand", mode="before")
    @classmethod
    def _v_purity(cls, v: Any) -> Decimal | None:
        return _opt_purity(v)

    @field_validator(
        "outside_eu_share_num",
        "outside_eu_share_den",
        "antique_age_years",
        "gold_weight_mg",
        "gold_coin_mint_year",
        "reporting_year",
        "reporting_quarter",
        "reporting_month",
        "member_count",
        "start_year",
        "current_definitive_pro_rata_pct",
        mode="before",
    )
    @classmethod
    def _v_int(cls, v: Any) -> Any:
        return _opt_int(v)

    @field_validator(
        "trip_scope",
        "goods_category",
        "acquisition_channel",
        "rate_track",
        "gold_item_kind",
        "gold_supplier_kind",
        "oss_scheme",
        "oss_supply_kind",
        "ioss_supplier_route",
        "capital_asset_class",
        "art305_event_kind",
        mode="before",
    )
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator(
        "intermediary_under_286_4e",
        "acts_in_own_name",
        "uses_supplies_of_others",
        "agency_in_ro",
        "supplying_est_in_ro",
        "traveller_is_natural_person",
        "has_components_outside_ro",
        "opted_normal_regime",
        "is_taxable_dealer",
        "bought_inside_eu",
        "prior_exemption_or_refund_art312_11a",
        "is_exempt_ics_new_transport_art312_11b",
        "opted_art312_3",
        "is_exempt_export",
        "buyer_is_taxable_person",
        "option_to_tax_notified",
        "standalone_passenger_transport", "second_hand_eligible_hg86",
        "bullion_market_accepted", "coin_legal_tender", "supplier_established_in_consumption_ms",
        "agreement_country", "dispatched_from_agreement_country", "customs_valid_id_provided", "customs_id_timely_same_day",
        "same_day_notice_prior_to_supply",
        "supply_place_in_ro",
        "is_exempt_export_or_ics",
        "supplier_vat_reg_art316",
        "buyer_vat_reg_art316",
        "is_margin_scheme_good",
        "supplier_has_eu_seat",
        "registered_in_ro_msid",
        "uses_art310_1_small_enterprise_in_consumption_ms",
        "is_excisable_good",
        "all_members_in_ro",
        "all_taxable_persons",
        "all_legally_independent",
        "close_links_org_fin_econ",
        "exclusive_group_membership",
        "same_vat_period",
        mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "VatSpecialRegimesInput":
        _validate_required_mode_fields("vat_special_regimes", self)
        if self.mode == "vat_fiscal_group_art269_9":
            if self.minimum_common_capital_pct is not None and self.close_links_org_fin_econ is not None:
                if self.close_links_org_fin_econ != (self.minimum_common_capital_pct > 50):
                    raise ValueError("Conflicting VAT group ownership and close links.")
        else:
            self.reject_fields("minimum_common_capital_pct", "exclusive_group_membership",
                               "group_commitment_years", "same_vat_period")
        if self.mode == "toms_art311":
            if self.trip_scope == "mixed_eu_non_eu":
                if self.outside_eu_share_num is None or self.outside_eu_share_den is None:
                    raise fact_missing("outside_eu_share_num", "outside_eu_share_den")
                if not 0 < self.outside_eu_share_num < self.outside_eu_share_den:
                    raise ValueError("A mixed trip needs a strictly partial non-EU share.")
            else:
                self.reject_fields("outside_eu_share_num", "outside_eu_share_den")
            if self.intermediary_under_286_4e and self.acts_in_own_name:
                raise ValueError("An intermediary cannot also act in its own name.")
        if self.buyer_vat_reg_art316:
            if self.buyer_is_taxable_person is False:
                raise ValueError("Art. 316 registration requires a taxable buyer.")
            self.buyer_is_taxable_person = True
        if self.oss_scheme == "ioss":
            self.reject_fields("supply_date")
            if not self.customs_valid_id_provided:
                self.reject_fields("import_declaration_date", "customs_id_date", "customs_id_timely_same_day")
        if self.oss_scheme == "union_oss" and self.oss_supply_kind != "intra_eu_distance_sale":
            self.reject_fields("is_margin_scheme_good")
        if self.mode == "toms_art311" and self.standalone_passenger_transport:
            raise ValueError("Standalone passenger transport requires separate treatment under HG VII point 85(6).")
        if self.mode == "second_hand_margin_art312":
            if self.goods_category == "second_hand_good" and not self.second_hand_eligible_hg86:
                raise ValueError("Confirm second-hand eligibility including exclusions in HG VII point 86(2).")
            if self.rate_track == "reduced_11" and self.goods_category != "second_hand_good":
                raise ValueError("Only an Art. 291(2) qualifying used publication is modelled at 11%.")
            if self.rate_track == "standard" and self.reduced_basis_art291 is not None:
                raise ValueError("The reduced-rate classification conflicts with rate_track.")
        if self.mode == "investment_gold_art313":
            if self.gold_supplier_kind == "intermediary":
                raise ValueError("Art. 313(6)-(7) intermediary services require a separate principal-option analysis.")
            if self.option_to_tax_notified is False and self.option_notice_date:
                raise ValueError("An option notice date contradicts option_to_tax_notified=false.")
            if self.gold_item_kind == "investment_coin" and self.gold_coin_mint_year > self.supply_date.year:
                raise ValueError("The mint year cannot follow supply.")
        return self


# ---------------------------------------------------------------------------
# Engine 20: cit_intl_and_pillar2 (RoFiscal.Articles.CitIntlPillar2)
# ---------------------------------------------------------------------------
CIT_INTL_REQUIRED: dict[str, tuple[str, ...]] = {
    "cit_fiscal_group_art42": (
        "filed_date",
        "next_fiscal_year_start_date",
        "group_route",
        "subsidiary_holding_pct",
        "two_member_group_confirmed", "any_other_group", "any_art18_tax", "fraud_or_evasion",
        "holding_continuous_from",
        "both_same_payment_system",
        "any_micro_or_dissolution",
        "controlling_owner_jurisdiction_qualifies",
        "signed_joint_application",
    ),
    "foreign_pe_credit_art36_39": ("tax_year", "treaty_method", "permanent_establishment_profit_lei", "foreign_tax_paid_lei"),
    "reinvested_profit_art22": (
        "reinvested_asset_category",
        "is_new_asset",
        "is_put_into_operation",
        "used_in_economic_activity",
        "eligible_cost_lei",
        "cumulative_gross_book_profit_lei",
        "ytd_cit_before_exemption_lei",
        "art22_depreciation_method",
        "fiscal_year_2026_window",
    ),
    "transfer_pricing_art11_4": (
        "direct_ownership_pct",
        "aggregate_capital_pct", "aggregate_votes_pct", "effective_control", "related_family", "common_control",
        "tp_method",
        "tp_side",
        "observed_price_lei",
        "iqr_q1_lei",
        "iqr_median_lei",
        "iqr_q3_lei",
        "tp_adjustment_mode",
        "corresponding_adjustment_applies",
    ),
    "pillar2_qdmtt_iir_utpr_l431": (
        "fiscal_year_start_date",
        "adjusted_covered_taxes_eur",
        "net_qualified_income_eur",
        "sbie_amount_eur",
        "qdmtt_safe_harbour",
        "net_iir_ratio",
        "all_upe_under_qualified_iir",
        "utpr_applies_to_group",
    ),
}


class CitIntlPillar2Input(FactInput):
    mode: Literal[
        "cit_fiscal_group_art42",
        "foreign_pe_credit_art36_39",
        "reinvested_profit_art22",
        "transfer_pricing_art11_4",
        "pillar2_qdmtt_iir_utpr_l431",
    ]
    # Art. 42^2-42^11 CIT Fiscal Group
    filed_date: date | None = None
    next_fiscal_year_start_date: date | None = None
    group_route: Literal["domestic_parent", "romanian_individual", "foreign_common_owner"] | None = None
    two_member_group_confirmed: bool | None = Field(default=None, description="Two calendar-year Art. 13(a,b,e) CIT payers with qualifying legal forms/residence. Votes equal capital. For a common owner both holdings and start dates coincide.")
    any_other_group: bool | None = None
    any_art18_tax: bool | None = None
    fraud_or_evasion: bool | None = None
    subsidiary_holding_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    holding_continuous_from: date | None = None
    both_same_payment_system: bool | None = None
    any_micro_or_dissolution: bool | None = None
    controlling_owner_jurisdiction_qualifies: bool | None = None
    signed_joint_application: bool | None = None
    # Art. 36-39 Foreign PE & tax credit
    tax_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    treaty_method: Literal["treaty_credit", "exempt_treaty_pe", "no_applicable_treaty"] | None = None
    permanent_establishment_profit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    foreign_tax_paid_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    has_payment_document: bool | None = None
    # Art. 22 Reinvested profit
    reinvested_asset_category: Literal[
        "tech_equipment_sub21",
        "computers_peripherals",
        "software_program",
        "production_processing_omf",
        "general_patent",
        "other_ineligible",
    ] | None = None
    is_new_asset: bool | None = None
    is_put_into_operation: bool | None = None
    used_in_economic_activity: bool | None = None
    eligible_cost_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    cumulative_gross_book_profit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_book_profit_relieved_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    ytd_cit_before_exemption_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_exemption_used_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    art22_depreciation_method: Literal["straight_line_or_declining", "accelerated", "super_accelerated_2026"] | None = None
    fiscal_year_2026_window: Literal["calendar_fy_2026", "modified_fy_2026", "not_eligible_year"] | None = None
    # Art. 11(4) Transfer pricing
    aggregate_capital_pct: Decimal | None = Field(default=None, ge=0, le=100, decimal_places=2, description="Total direct and indirect participation including affiliates.")
    aggregate_votes_pct: Decimal | None = Field(default=None, ge=0, le=100, decimal_places=2)
    effective_control: bool | None = None
    related_family: bool | None = Field(default=None, description="Spouses or relatives to third degree inclusive.")
    common_control: bool | None = Field(default=None, description="One common owner meets Art. 7 point 26 control in both parties by capital, votes or actual control.")
    direct_ownership_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    tp_method: Literal["cup", "cost_plus", "resale_price", "tnmm", "profit_split"] | None = None
    tp_side: Literal["seller_income", "buyer_expense"] | None = None
    observed_price_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    iqr_q1_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    iqr_median_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    iqr_q3_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    tp_adjustment_mode: Literal["adjust_outside_iqr", "estimate_missing_documentation", "no_adjustment"] | None = None
    corresponding_adjustment_applies: bool | None = None
    # Pillar 2 (Legea 431/2023)
    fiscal_year_start_date: date | None = None
    adjusted_covered_taxes_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    net_qualified_income_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    sbie_amount_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    additional_current_topup_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    qdmtt_amount_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    qdmtt_safe_harbour: bool | None = None
    net_iir_ratio: Decimal | None = Field(default=None, ge=0, le=1, decimal_places=8)
    uncollected_additional_art33_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    all_upe_under_qualified_iir: bool | None = None
    utpr_applies_to_group: bool | None = None

    @field_validator(
        "prior_book_profit_relieved_lei",
        "prior_exemption_used_lei",
        "additional_current_topup_eur",
        "qdmtt_amount_eur",
        mode="before",
    )
    @classmethod
    def _v_dec(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "subsidiary_holding_pct",
        "permanent_establishment_profit_lei",
        "foreign_tax_paid_lei",
        "eligible_cost_lei",
        "cumulative_gross_book_profit_lei",
        "ytd_cit_before_exemption_lei",
        "direct_ownership_pct",
        "observed_price_lei",
        "iqr_q1_lei",
        "iqr_median_lei",
        "iqr_q3_lei",
        "adjusted_covered_taxes_eur",
        "net_qualified_income_eur",
        "sbie_amount_eur",
        mode="before",
    )
    @classmethod
    def _v_opt_dec(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator("filed_date", "next_fiscal_year_start_date", "holding_continuous_from", "fiscal_year_start_date", mode="before")
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator("tax_year", mode="before")
    @classmethod
    def _v_int(cls, v: Any) -> Any:
        return _opt_int(v)

    @field_validator(
        "group_route",
        "treaty_method",
        "reinvested_asset_category",
        "art22_depreciation_method",
        "fiscal_year_2026_window",
        "tp_method",
        "tp_side",
        "tp_adjustment_mode",
        mode="before",
    )
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator(
        "both_same_payment_system",
        "any_micro_or_dissolution",
        "controlling_owner_jurisdiction_qualifies",
        "signed_joint_application",
        "has_payment_document",
        "is_new_asset",
        "is_put_into_operation",
        "used_in_economic_activity",
        "corresponding_adjustment_applies",
        "qdmtt_safe_harbour",
        "all_upe_under_qualified_iir",
        "utpr_applies_to_group",
        mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "CitIntlPillar2Input":
        _validate_required_mode_fields("cit_intl_and_pillar2", self)
        if self.mode == "cit_fiscal_group_art42" and not self.two_member_group_confirmed:
            raise ValueError("Only confirmed two-member groups with the specified common facts are supported.")
        if self.mode == "transfer_pricing_art11_4" and self.aggregate_capital_pct < self.direct_ownership_pct:
            raise ValueError("Aggregate participation must include direct ownership.")
        if self.mode == "pillar2_qdmtt_iir_utpr_l431" and self.all_upe_under_qualified_iir and self.net_iir_ratio == 0:
            raise ValueError("Full IIR coverage conflicts with a zero IIR allocation.")
        if self.mode == "pillar2_qdmtt_iir_utpr_l431":
            if self.qdmtt_safe_harbour and self.additional_current_topup_eur and self.uncollected_additional_art33_eur is None:
                raise ValueError("Supply uncollected_additional_art33_eur under the safe harbour.")
            if (self.uncollected_additional_art33_eur or 0) > self.additional_current_topup_eur:
                raise ValueError("Uncollected amount exceeds the Art. 33 additional tax.")
        return self


# ---------------------------------------------------------------------------
# Engine 21: dtt_and_eu_a1 (RoFiscal.OtherActs.TreatyCrossBorder)
# ---------------------------------------------------------------------------
DTT_A1_REQUIRED: dict[str, tuple[str, ...]] = {
    "dtt_wht_country_lookup": (
        "partner_iso2",
        "income_category",
        "beneficiary_kind",
        "payment_date",
        "has_tax_residency_cert",
    ),
    "eu_a1_posting_reg883": (
        "home_state",
        "host_state",
        "activity_date",
        "anticipated_months",
        "recruited_with_view_to_posting",
    ),
}

COORD_MEMBER_STATES = Literal[
    "RO", "AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU",
    "IE", "IT", "LV", "LT", "LU", "MT", "NL", "PL", "PT", "SK", "SI", "ES", "SE",
    "IS", "LI", "NO", "CH",
]


class WithholdingEvidence(FactInput):
    """Evidence for a Romanian-source payment or the initial unpaid-dividend assessment."""

    amount_basis: Literal["gross", "guaranteed_net"] | None = None
    payer_fiscal_year_start: date | None = None
    payer_fiscal_year_end_exclusive: date | None = None
    is_interim_dividend: bool | None = None
    interim_dividend_fiscal_year_start_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    is_artificial_txn: bool | None = Field(default=None, description="Art. 11 determination of artificiality.")
    payment_account_has_eoi: bool | None = None
    chapter_v_interest: bool | None = None
    holding_pct: Decimal | None = Field(default=None, ge=0, le=100)
    holding_since: date | None = Field(default=None, description="Start of continuous qualifying ownership.")
    beneficial_owner: bool | None = None
    payer_qualifies: bool | None = Field(default=None, description="Required legal form and tax status of payer.")
    recipient_qualifies: bool | None = Field(
        default=None, description="Recipient legal form, residence, liable tax and any applicable taxable PE conditions."
    )
    beneficiary_declaration: bool | None = None
    anti_abuse_passed: bool | None = None
    contract_attestation_valid: bool | None = Field(
        default=None, description="Art. 255(11)-(12) attestation for this contract, in force on the tax date."
    )
    no_third_state_permanent_establishment: bool | None = None
    excluded_instrument: bool | None = None
    association: Literal["recipient_holds_payer", "payer_holds_recipient", "common_eu_parent"] | None = None
    parent_holding_in_recipient_pct: Decimal | None = Field(default=None, ge=0, le=100)
    parent_holding_in_recipient_since: date | None = None
    wholly_arms_length: bool | None = None
    arms_length_limit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)

    @field_validator("holding_pct", "parent_holding_in_recipient_pct", "arms_length_limit_lei", mode="before")
    @classmethod
    def _v_wht_decimal(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    def validate_withholding(
        self, income: str, beneficiary: str, paid: date, distributed: date | None, amount: Decimal | None,
        gross_up: bool, parent: bool, interest_royalty: bool, eea: bool, eu: bool,
    ) -> None:
        if not date(2024, 1, 1) <= paid <= date(2032, 12, 31):
            raise ValueError("payment_date must be between 2024-01-01 and 2032-12-31.")
        if gross_up != (self.amount_basis == "guaranteed_net"):
            raise ValueError("Payer-borne tax requires amount_basis=guaranteed_net, otherwise use gross.")
        if income == "interest" and beneficiary == "legal_person" and (eu or eea) and gross_up:
            if self.chapter_v_interest is None:
                raise ValueError("chapter_v_interest required for EU/EEA corporate interest with payer-borne tax.")
        if self.chapter_v_interest and income != "interest":
            raise ValueError("chapter_v_interest applies only to interest.")
        if self.arms_length_limit_lei is not None:
            if self.wholly_arms_length or amount is None or self.arms_length_limit_lei > amount:
                raise ValueError("arms_length_limit_lei conflicts with wholly_arms_length or exceeds the consideration.")
        if income in ("dividends", "dividend"):
            if distributed is None or not date(2024, 1, 1) <= distributed <= paid:
                raise ValueError("dividend_distribution_date must be between 2024-01-01 and payment_date.")
            start, end = self.payer_fiscal_year_start, self.payer_fiscal_year_end_exclusive
            if (start is None) != (end is None):
                raise ValueError("A modified fiscal year requires payer_fiscal_year_start and payer_fiscal_year_end_exclusive.")
            if start and end:
                if start.day != 1 or end.day != 1 or not start <= distributed < end or (end - start).days > 731:
                    raise ValueError("The fiscal year must start and end on month boundaries and contain the distribution.")
            if self.is_interim_dividend != (self.interim_dividend_fiscal_year_start_year is not None):
                raise ValueError("An interim distribution requires both its interim flag and statement fiscal year.")
            if self.interim_dividend_fiscal_year_start_year and self.interim_dividend_fiscal_year_start_year > (start or distributed).year:
                raise ValueError("Interim statements cannot come from a later fiscal year.")
        elif distributed or self.is_interim_dividend or self.payer_fiscal_year_start or self.payer_fiscal_year_end_exclusive:
            raise ValueError("Distribution dates and fiscal years apply only to dividends.")
        if (self.holding_since is None) != (self.holding_pct is None):
            raise fact_missing("holding_since" if self.holding_since is None else "holding_pct")
        if self.association != "common_eu_parent":
            self.reject_fields("parent_holding_in_recipient_pct", "parent_holding_in_recipient_since")
        if not (parent or interest_royalty):
            self.reject_fields("association", "payer_qualifies", "recipient_qualifies", "beneficiary_declaration",
                               "contract_attestation_valid", "no_third_state_permanent_establishment", "excluded_instrument", "anti_abuse_passed")
            return
        if parent and interest_royalty or beneficiary != "legal_person":
            raise ValueError("One qualifying legal-person directive claim is permitted per payment.")
        if parent and (income not in ("dividend", "dividends") or not (eu or eea)):
            raise ValueError("Parent relief requires dividends to a qualifying EU or non-EU EEA recipient.")
        if interest_royalty and (income not in ("interest", "royalties") or not eu):
            raise ValueError("Interest and royalty relief requires EU interest or royalties.")
        if self.is_artificial_txn or self.beneficial_owner is False:
            raise ValueError("An artificial transaction or denied beneficial ownership conflicts with the directive claim.")
        required = ["holding_pct", "holding_since", "recipient_qualifies", "payer_qualifies", "anti_abuse_passed"]
        if parent:
            required.append("beneficiary_declaration")
        else:
            required.extend(["association", "beneficial_owner", "no_third_state_permanent_establishment", "contract_attestation_valid", "excluded_instrument"])
            if self.association == "common_eu_parent":
                required.extend(["parent_holding_in_recipient_pct", "parent_holding_in_recipient_since"])
        missing = [key for key in required if getattr(self, key) is None]
        if missing:
            raise fact_missing(*missing)


class TreatyAndEuA1Input(WithholdingEvidence):
    mode: Literal["dtt_wht_country_lookup", "eu_a1_posting_reg883"]
    # DTT 90-treaty lookup + MLI PPT
    partner_iso2: str | None = Field(default=None, min_length=2, max_length=2)
    income_category: Literal["dividends", "interest", "royalties", "commissions"] | None = None
    beneficiary_kind: Literal["legal_person", "natural_person"] | None = None
    payment_date: date | None = None
    dividend_distribution_date: date | None = None
    gross_amount_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    dividend_rate_only: bool | None = Field(default=None, description=(
        "True for a percentage-only dividend question without an amount. Never use for an amount due."
    ))
    has_tax_residency_cert: bool | None = Field(
        default=None, description="Document formally valid, covering and presented by the initial withholding event."
    )
    mli_ppt_passed: bool | None = None
    qualifying_company: bool | None = Field(default=None, description="Company eligible for the treaty participation tier.")
    voting_power_pct: Decimal | None = Field(default=None, ge=0, le=100)
    indirect_capital_pct: Decimal | None = Field(default=None, ge=0, le=100)
    government_ownership_pct: Decimal | None = Field(default=None, ge=0, le=100)
    remaining_capital_held_by_resident_nationals: bool | None = None
    qualifying_government_agency: bool | None = None
    payer_prior_tax_year_start: date | None = None
    payer_has_no_prior_tax_year: bool | None = None
    deductible_profit_participation: bool | None = Field(
        default=None, description="German Protocol 2 profit-linked right or debt deductible by the debtor."
    )
    german_reciprocity_declaration: bool | None = Field(
        default=None, description="German beneficial company declares zero German tax on the identical reverse contract throughout."
    )
    @property
    def payer_bears_tax(self):
        return self.amount_basis == "guaranteed_net"

    eu_parent_sub_claimed: bool | None = None
    eu_interest_royalties_claimed: bool | None = None
    # Explicit DTT optional limbs (default None -> passed as `none` to Lean; Lean only consults if treaty has that limb)
    payer_profits_subject_to_ro_cit: bool | None = None
    payer_industrial_undertaking: bool | None = None
    is_reit_distribution: bool | None = None
    is_pension_scheme: bool | None = None
    is_government_recipient: bool | None = None
    is_sovereign_or_central_bank_debt: bool | None = None
    qualifies_reduced_interest: bool | None = None
    qualifies_mid_tier_interest: bool | None = None
    qualifies_reduced_royalty: bool | None = None
    qualifies_mid_tier_royalty: bool | None = None
    commissions_art7_business_profits: bool | None = None
    has_romanian_permanent_establishment: bool | None = None
    effectively_connected_to_ro_permanent_establishment: bool | None = None
    # EU Reg. 883/2004 A1 posting
    home_state: COORD_MEMBER_STATES | None = None
    host_state: COORD_MEMBER_STATES | None = None
    activity_date: date | None = None
    anticipated_months: int | None = Field(default=None, ge=1, le=120)
    recruited_with_view_to_posting: bool | None = None
    employer_substantial_in_home: bool | None = None
    direct_link_maintained: bool | None = None
    prior_home_affiliation_months: int | None = Field(default=None, ge=0, le=600)
    replacement_status: Literal["not_replacing", "replacing_completed", "replacing_incomplete", "unknown"] | None = None
    cooling_off_satisfied: bool | None = None
    a1_issued_by: COORD_MEMBER_STATES | None = None
    a1_status: Literal["unknown", "none_issued", "valid", "withdrawn", "invalidated"] | None = None
    a1_valid_from: date | None = None
    a1_valid_to: date | None = None
    posting_start_date: date | None = None
    short_prior_affiliation_approved: bool | None = None
    predecessor_months: int | None = Field(default=None, ge=1, le=120)
    art16_state: COORD_MEMBER_STATES | None = None
    art16_signed_by_both: bool | None = None
    art16_agreed_months: int | None = Field(default=None, ge=1, le=600)

    @field_validator("partner_iso2", mode="before")
    @classmethod
    def _v_iso2(cls, v: Any) -> Any:
        s = _opt_str(v)
        if s is None:
            return None
        code = str(s).strip().upper()
        if not ISO2_PATTERN.match(code):
            raise ValueError(f"Invalid partner_iso2 {v!r}: must match ^[A-Z]{{2}}$.")
        if code not in OFFICIAL_DTT_ISO2_CODES:
            raise ValueError(
                f"Unsupported partner_iso2 {code!r}: not in Romania's pinned ANAF bilateral DTT registry."
            )
        return code

    @field_validator("gross_amount_lei", "voting_power_pct", "indirect_capital_pct", "government_ownership_pct", mode="before")
    @classmethod
    def _v_dec(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator("payment_date", "dividend_distribution_date", "holding_since", "activity_date", mode="before")
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator("anticipated_months", "prior_home_affiliation_months", mode="before")
    @classmethod
    def _v_int(cls, v: Any) -> Any:
        return _opt_int(v)

    @field_validator(
        "income_category",
        "beneficiary_kind",
        "home_state",
        "host_state",
        "replacement_status",
        "a1_issued_by",
        mode="before",
    )
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator(
        "has_tax_residency_cert",
        "mli_ppt_passed",
        "beneficial_owner",
        "payment_account_has_eoi",
        "is_artificial_txn",
        "payer_profits_subject_to_ro_cit",
        "payer_industrial_undertaking",
        "is_reit_distribution",
        "is_pension_scheme",
        "is_government_recipient",
        "is_sovereign_or_central_bank_debt",
        "qualifies_reduced_interest",
        "qualifies_mid_tier_interest",
        "qualifies_reduced_royalty",
        "qualifies_mid_tier_royalty",
        "commissions_art7_business_profits",
        "effectively_connected_to_ro_permanent_establishment",
        "recruited_with_view_to_posting",
        "employer_substantial_in_home",
        "direct_link_maintained",
        "cooling_off_satisfied",
        mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "TreatyAndEuA1Input":
        _validate_required_mode_fields("dtt_and_eu_a1", self)
        if self.dividend_rate_only:
            if self.mode != "dtt_wht_country_lookup" or self.income_category != "dividends":
                raise ValueError("Only a dividend lookup supports dividend_rate_only.")
            self.reject_fields("gross_amount_lei", "arms_length_limit_lei")
            if self.amount_basis == "guaranteed_net":
                raise ValueError("A net payment requires an actual amount.")
        if self.mode == "dtt_wht_country_lookup":
            eu = self.partner_iso2 in {
                "AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE",
                "IT", "LV", "LT", "LU", "MT", "NL", "PL", "PT", "SK", "SI", "ES", "SE",
            }
            self.validate_withholding(
                self.income_category, self.beneficiary_kind, self.payment_date, self.dividend_distribution_date,
                self.gross_amount_lei, self.payer_bears_tax, self.eu_parent_sub_claimed,
                self.eu_interest_royalties_claimed, self.partner_iso2 in {"NO", "IS", "LI"}, eu,
            )
            if self.payer_has_no_prior_tax_year and self.payer_prior_tax_year_start:
                raise ValueError("A first-year payer cannot have an earlier taxable year.")
            if self.qualifying_company is False and self.eu_parent_sub_claimed:
                raise ValueError("Conflicting company qualifications for dividend relief.")
            if self.effectively_connected_to_ro_permanent_establishment and not self.has_romanian_permanent_establishment:
                raise ValueError("A connected payment requires an established Romanian PE.")
            if self.deductible_profit_participation and self.german_reciprocity_declaration:
                raise ValueError("German Protocol 2 prevents reciprocal interest relief.")
            if self.qualifying_government_agency is not None or self.remaining_capital_held_by_resident_nationals is not None:
                if self.government_ownership_pct is None:
                    raise fact_missing("government_ownership_pct")
        else:
            if self.replacement_status != "replacing_incomplete":
                self.reject_fields("predecessor_months")
            if self.a1_status not in ("valid", "withdrawn", "invalidated"):
                self.reject_fields("a1_issued_by", "a1_valid_from", "a1_valid_to")
            if self.posting_start_date and self.posting_start_date > self.activity_date:
                raise ValueError("posting_start_date is after activity_date.")
            if self.a1_status in {"valid", "withdrawn", "invalidated"}:
                if not (self.a1_issued_by and self.a1_valid_from and self.a1_valid_to):
                    raise ValueError("An A1 requires a1_issued_by, a1_valid_from and a1_valid_to.")
                if self.a1_valid_from > self.a1_valid_to:
                    raise ValueError("A1 validity dates are inverted.")
            elif self.a1_status == "none_issued" and (self.a1_issued_by or self.a1_valid_from or self.a1_valid_to):
                raise ValueError("No A1 was issued but certificate details were supplied.")
            if any(v is not None for v in (self.art16_state, self.art16_signed_by_both, self.art16_agreed_months)):
                if not (self.art16_state and self.art16_agreed_months):
                    raise ValueError("Article 16 agreement requires art16_state and art16_agreed_months.")
        return self


# ---------------------------------------------------------------------------
# Engine 22: title9_full_exemptions (RoFiscal.Articles.TitleIX_Exemptions)
# ---------------------------------------------------------------------------
TITLE9_EXEMPT_REQUIRED: dict[str, tuple[str, ...]] = {
    "building_exemption_art456": ("building_ground", "base_tax_lei"),
    "land_exemption_art464": ("land_ground", "base_tax_lei"),
    "vehicle_exemption_art469": ("vehicle_ground", "base_tax_lei"),
    "permit_exemption_art476": ("permit_doc_kind", "permit_ground", "base_tax_lei"),
    "special_tax_exemption_art485": (
        "special_tax_ground",
        "base_tax_lei",
        "reduction_pct",
        "grant_duration_years",
        "programme_spend_lei",
        "prior_year_local_rev_lei",
        "is_apuseni_or_danube_delta",
    ),
}


class Title9FullExemptionsInput(FactInput):
    mode: Literal[
        "building_exemption_art456",
        "land_exemption_art464",
        "vehicle_exemption_art469",
        "permit_exemption_art476",
        "special_tax_exemption_art485",
    ]
    tax_year: CalendarYear = Field(..., ge=1000, le=9999, description="Fiscal year of the relief. Lean decides which years the stored law covers.")
    disability_proof: Literal["unfiled", "valid_prior_dec31", "first_filing"] | None = Field(
        default=None, description="valid_prior_dec31 is a continuing prior exemption with valid papers. First-time claims require the filing and validity months.",
    )
    filing_month: int | None = Field(default=None, ge=1, le=12)
    valid_through_month: int | None = Field(default=None, ge=1, le=12)
    legal_person: bool | None = None
    public_transport_tariff: bool | None = None
    recorded_as_inventory: bool | None = None
    no_own_use: bool | None = None
    all_economic_with_public_law_party: bool | None = None
    nursery: bool | None = None
    is_war_veteran_or_eligible_widow: bool | None = None
    education_or_youth_institution: bool | None = None
    natural_person: bool | None = None
    base_tax_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    qualifies_condition: bool | None = None
    total_area_sqm: Decimal | None = Field(default=None, ge=1, le=Decimal("10000000"))
    excluded_economic_area_sqm: Decimal | None = Field(default=None, ge=0, le=Decimal("10000000"))
    beneficiary_share_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    spouse_share_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    # Building Art. 456
    building_ground: Literal[
        "state_or_uat_domain",
        "religious_worship",
        "education_or_nursery",
        "public_health_or_family_med",
        "war_veteran_domicile",
        "disability_severe_50pct",
        "disability_accentuated_25pct",
    ] | None = None
    # Land Art. 464
    land_ground: Literal[
        "state_or_uat_domain",
        "religious_cult",
        "education_or_nursery",
        "public_healthcare",
        "motorways_or_rail",
    ] | None = None
    # Vehicle Art. 469
    vehicle_ground: Literal[
        "public_institution",
        "historic_vehicle",
        "public_passenger_transport",
        "second_hand_dealer_inventory",
    ] | None = None
    # Permit Art. 476
    permit_doc_kind: Literal["urbanism_certificate", "building_permit", "other_certificate"] | None = None
    permit_ground: Literal[
        "war_veteran",
        "religious_worship",
        "public_institution",
        "concession_motorway_railway",
        "natural_calamity",
        "persecuted_dl118_og105",
        "state_transport_infrastructure",
        "public_interest_works",
        "education_youth_sports",
        "testamentary_foundation",
        "free_social_services_ngo",
    ] | None = None
    # Special tax Art. 485 discretionary HCL grant (zero invented grant conditions!)
    special_tax_ground: Literal[
        "war_veteran",
        "severe_or_accentuated_disability",
        "public_institution",
        "nonprofit_social_services",
        "persecuted_dl118_og105",
        "testamentary_foundation",
        "domicile_apuseni",
        "domicile_danube_delta",
    ] | None = None
    hcl_adopted: bool | None = None
    hcl_adoption_date: date | None = None
    grant_duration_years: int | None = Field(default=None, ge=1, le=2)
    reduction_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    cost_benefit_analysis_done: bool | None = None
    predefined_criteria_satisfied: bool | None = None
    programme_spend_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_year_local_rev_lei: Decimal | None = Field(
        default=None, ge=0, le=MAX_MONEY_LEI,
        description="Local tax receipts through the day before the prior-year decision under Art. 489^1(3).",
    )
    is_apuseni_or_danube_delta: bool | None = None
    docs_filed_within_deadline: bool | None = None
    paid_prior_year_tax_on_time: bool | None = None
    # Arts. 456(1^1), 464(1^1), 469(1^1): the supporting documents of a mandatory exemption from fiscal year 2027
    exemption_documents_issued_date: date | None = None
    exemption_documents_lodged_date: date | None = None

    @field_validator("excluded_economic_area_sqm", "spouse_share_pct", mode="before")
    @classmethod
    def _v_dec(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "base_tax_lei",
        "total_area_sqm",
        "beneficiary_share_pct",
        "reduction_pct",
        "programme_spend_lei",
        "prior_year_local_rev_lei",
        mode="before",
    )
    @classmethod
    def _v_opt_dec(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator("hcl_adoption_date", "exemption_documents_issued_date", "exemption_documents_lodged_date", mode="before")
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator("grant_duration_years", "filing_month", "valid_through_month", mode="before")
    @classmethod
    def _v_int(cls, v: Any) -> Any:
        return _opt_int(v)

    @field_validator(
        "building_ground",
        "land_ground",
        "vehicle_ground",
        "permit_doc_kind",
        "permit_ground",
        "special_tax_ground",
        mode="before",
    )
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator(
        "qualifies_condition",
        "legal_person", "public_transport_tariff", "recorded_as_inventory", "no_own_use",
        "all_economic_with_public_law_party", "nursery", "is_war_veteran_or_eligible_widow",
        "education_or_youth_institution", "natural_person",
        "hcl_adopted",
        "cost_benefit_analysis_done",
        "predefined_criteria_satisfied",
        "is_apuseni_or_danube_delta",
        "docs_filed_within_deadline",
        "paid_prior_year_tax_on_time",
        mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "Title9FullExemptionsInput":
        _validate_required_mode_fields("title9_full_exemptions", self)
        if self.special_tax_ground == "public_institution" and self.qualifies_condition is not None:
            if self.qualifies_condition != self.education_or_youth_institution:
                raise ValueError("Conflicting education or youth institution status.")
        if self.permit_ground == "war_veteran" or self.special_tax_ground == "war_veteran":
            if self.is_war_veteran_or_eligible_widow is not None:
                if self.qualifies_condition is not None and self.is_war_veteran_or_eligible_widow != self.qualifies_condition:
                    raise ValueError("Conflicting war veteran status.")
                self.qualifies_condition = self.is_war_veteran_or_eligible_widow
        if self.hcl_adoption_date is not None:
            if self.hcl_adopted is False:
                raise ValueError("A council decision has an adoption date only if adopted.")
            self.hcl_adopted = True
        if self.all_economic_with_public_law_party and self.excluded_economic_area_sqm:
            raise ValueError("Exclude only economic use outside the public-law exception.")
        if self.spouse_share_pct is not None and self.beneficiary_share_pct is not None:
            if self.spouse_share_pct + self.beneficiary_share_pct > 100:
                raise ValueError("The beneficiary and spouse cannot own more than the whole property.")
        if self.disability_proof == "first_filing" and self.valid_through_month and self.filing_month and self.valid_through_month < self.filing_month:
            raise ValueError("The supporting document must be valid at filing.")
        return self


# ---------------------------------------------------------------------------
# Engine 23: cpf_full_procedure (RoFiscal.Procedure.Cpf_Full)
# ---------------------------------------------------------------------------
CPF_FULL_REQUIRED: dict[str, tuple[str, ...]] = {
    "tax_inspection_art113_133": ("taxpayer_size", "inspection_start_date", "eval_date"),
    "payment_rescheduling_esalonare": (
        "rescheduling_track",
        "rescheduling_bars",
        "debtor_kind",
        "requested_months",
        "in_insolvency_or_dissolution",
        "all_returns_filed",
    ),
    "forced_execution_art220_265": (
        "summons_comm_date",
        "eval_date",
        "claims_plus_costs_lei",
        "has_communicated_title_past_due",
    ),
    "administrative_appeal_art268_281": (
        "issuing_authority",
        "act_comm_date",
        "appeal_filing_date",
        "contested_value_lei",
        "has_art46_appeal_instructions",
    ),
    "fiscal_inactivity_art92": (
        "entity_form",
        "insolvency_status",
        "inactivity_ground",
        "ground_present",
        "declaration_date",
        "cured_within_notice_window",
    ),
}


DebtExclusion = Literal["revoked_plan", "excise", "unpaid_state_aid", "other_excluded_debt", "withholding", "gambling"]


class ReschedulingLine(StrictModel):
    amount_lei: Decimal = Field(gt=0, le=MAX_MONEY_LEI)
    debt_exclusions: list[DebtExclusion] = Field(description=(
        "All exclusion grounds for this outstanding amount. Use [] only for a confirmed ordinary debt."
    ))

    @field_validator("amount_lei", mode="before")
    @classmethod
    def _amount(cls, value: Any) -> Decimal:
        return _check_decimal_2dp(value)


class CpfFullProcedureInput(FactInput):
    mode: Literal[
        "tax_inspection_art113_133",
        "payment_rescheduling_esalonare",
        "forced_execution_art220_265",
        "administrative_appeal_art268_281",
        "fiscal_inactivity_art92",
    ]
    # Tax inspection Arts. 113-133
    taxpayer_size: Literal["large", "medium", "other"] | None = None
    has_secondary_establishments: bool | None = None
    is_non_resident: bool | None = None
    inspection_start_date: date | None = None
    eval_date: date | None = None
    suspension_days: int | None = Field(default=None, ge=0, le=3650)
    # Rescheduling (esalonare clasica vs simplificata)
    rescheduling_track: Literal["classic_art186", "simplified_art209_1"] | None = None
    debtor_kind: Literal["legal_person", "natural_person", "association"] | None = None
    debt_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    debt_lines: list[ReschedulingLine] | None = Field(default=None, min_length=1, description=(
        "For mixed debts leave debt_lei null and list each nonoverlapping amount once with all its exclusions. "
        "Use rescheduling_bars only for restrictions on the application as a whole."
    ))
    requested_months: int | None = Field(default=None, ge=1, le=60)
    guarantee_position: Literal["full_required", "public_entity_exempt", "no_assets", "low_fiscal_risk"] | None = None
    in_insolvency_or_dissolution: bool | None = None
    all_returns_filed: bool | None = None
    has_financial_difficulty: bool | None = None
    has_repayment_capacity: bool | None = None
    rescheduling_bars: list[Literal[
        "insolvency_prevention", "unchanged_rejection", "missing_documents", "open_liability", "authorization_deadline",
        DebtExclusion,
    ]] | None = Field(default=None, description="All applicable bars for this debt. Use [] only after checking none apply.")
    bankruptcy_or_dissolution: bool | None = None
    has_suretyship_or_exempt_art193_1: bool | None = None
    # Simplified rescheduling explicit dates & statutory conditions (Art. 209^1)
    filed_on: date | None = None
    resolution_day: date | None = None
    oldest_overdue_due_day: date | None = None
    incorporated_on: date | None = None
    certified_undisputed_public_receivables_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    excluded_obligations_paid: bool | None = None
    # Forced execution Arts. 220-265
    has_communicated_title_past_due: bool | None = None
    summons_comm_date: date | None = None
    mediation_notice_date: date | None = None
    mediation_ended_date: date | None = None
    mediation_still_open: bool | None = None
    facility_requested_date: date | None = None
    claims_plus_costs_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    pending_refund_ge_debt: bool | None = None
    suspended_art233_or_235: bool | None = None
    # Administrative appeal Arts. 268-281
    issuing_authority: Literal["central_anaf", "local_tax_authority", "other_public_authority"] | None = None
    act_comm_date: date | None = None
    appeal_filing_date: date | None = None
    has_art46_appeal_instructions: bool | None = None
    contested_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)

    # Fiscal inactivity Art. 92 (incl. Legea 239/2025 Art. 92(1^2))
    entity_form: Literal["legal_person_or_entity", "legal_person", "unincorporated_entity", "natural_person"] | None = None
    insolvency_status: Literal[
        "not_insolvent", "in_insolvency_simplified", "in_insolvency_general", "bankruptcy", "dissolution_decided"
    ] | None = None
    inactivity_ground: Literal[
        "no_filing_in_semester",
        "evades_control_fake_domicile",
        "not_operating_at_domicile",
        "expired_registered_office_title",
        "no_ro_or_treasury_payment_account",
        "annual_fs_overdue_5m",
    ] | None = None
    ground_present: bool | None = None
    declaration_date: date | None = None
    notice_comm_date: date | None = None
    notice_communicated: bool | None = None
    cured_within_notice_window: bool | None = None

    @field_validator(
        "debt_lei",
        "certified_undisputed_public_receivables_lei",
        "claims_plus_costs_lei",
        "contested_value_lei",
        mode="before",
    )
    @classmethod
    def _v_dec(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator(
        "inspection_start_date",
        "eval_date",
        "filed_on",
        "resolution_day",
        "oldest_overdue_due_day",
        "incorporated_on",
        "summons_comm_date",
        "mediation_notice_date",
        "mediation_ended_date",
        "facility_requested_date",
        "act_comm_date",
        "appeal_filing_date",
        "declaration_date",
        "notice_comm_date",
        mode="before",
    )
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator("requested_months", mode="before")
    @classmethod
    def _v_int(cls, v: Any) -> Any:
        return _opt_int(v)

    @field_validator(
        "taxpayer_size",
        "rescheduling_track",
        "debtor_kind",
        "guarantee_position",
        "issuing_authority",
        "entity_form",
        "insolvency_status",
        "inactivity_ground",
        mode="before",
    )
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator(
        "in_insolvency_or_dissolution",
        "all_returns_filed",
        "has_financial_difficulty",
        "has_repayment_capacity",
        "bankruptcy_or_dissolution",
        "has_suretyship_or_exempt_art193_1",
        "excluded_obligations_paid",
        "has_communicated_title_past_due",
        "has_art46_appeal_instructions",
        "ground_present",
        "cured_within_notice_window",
        mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "CpfFullProcedureInput":
        _validate_required_mode_fields("cpf_full_procedure", self)
        if self.mode == "fiscal_inactivity_art92" and self.entity_form == "legal_person_or_entity" and (
            self.inactivity_ground in ("no_ro_or_treasury_payment_account", "annual_fs_overdue_5m")
        ):
            raise ValueError("CPF 92(1^2) requires entity_form legal_person, unincorporated_entity or natural_person.")
        if self.mediation_ended_date is not None and (not self.mediation_notice_date or self.mediation_still_open):
            raise ValueError("An end date needs prior notice and a completed mediation.")
        if self.mediation_still_open and not self.mediation_notice_date:
            raise ValueError("An open mediation requires notice.")
        if self.notice_communicated is False and self.notice_comm_date:
            raise ValueError("A notice that was not communicated cannot have a communication date.")
        if self.mode != "payment_rescheduling_esalonare":
            self.reject_fields("debt_lines")
        else:
            bars = set(self.rescheduling_bars or [])
            grounds = set()
            if self.debt_lines:
                self.reject_fields("debt_lei")
                if bars & set(get_args(DebtExclusion)):
                    raise ValueError("Put debt-specific grounds on each line in debt_exclusions.")
                grounds = {reason for line in self.debt_lines for reason in line.debt_exclusions}
            if self.rescheduling_track == "classic_art186":
                self.reject_fields("bankruptcy_or_dissolution", "excluded_obligations_paid")
                if grounds & {"gambling", "withholding"}:
                    raise ValueError("Withholding and gambling exclusions apply only on the simplified track.")
            if self.excluded_obligations_paid and (bars | grounds) & {"revoked_plan", "unpaid_state_aid"}:
                raise ValueError("Outstanding revoked-plan or state-aid debt contradicts excluded_obligations_paid.")
            if self.rescheduling_track == "simplified_art209_1":
                if "missing_documents" in bars:
                    raise ValueError("missing_documents is a classic rescheduling bar only.")
                if self.bankruptcy_or_dissolution and not self.in_insolvency_or_dissolution:
                    raise ValueError("Inconsistent insolvency and dissolution status.")
            elif bars & {"withholding", "gambling", "open_liability", "authorization_deadline", "other_excluded_debt"}:
                raise ValueError("Only classic statutory bars may be selected for classic_art186.")
        if self.mode == "tax_inspection_art113_133" and self.inspection_start_date and self.eval_date:
            if self.suspension_days > (self.eval_date - self.inspection_start_date).days:
                raise ValueError("suspension_days cannot exceed the elapsed inspection period.")
        return self


# ---------------------------------------------------------------------------
# Engine 24: compliance_efactura_saft_etransport (RoFiscal.OtherActs.Compliance)
# ---------------------------------------------------------------------------
COMPLIANCE_REQUIRED: dict[str, tuple[str, ...]] = {
    "ro_efactura_oug120": (
        "issued_date",
        "latest_issue_date",
        "supplier_identified_by_cnp",
        "efactura_relationship",
        "issuer_established_in_ro",
        "place_of_supply_in_ro",
        "buyer_vat_registered_art316",
        "document_kind",
        "supply_kind",
    ),
    "saft_d406_opanaf1783": (
        "saft_cohort",
        "saft_filer_form",
        "saft_frequency",
        "registration_date",
        "eval_date",
        "reporting_year",
        "reporting_month",
        "saft_violation",
    ),
    "ro_etransport_oug41": (
        "etransport_operation",
        "etransport_exempt_art16",
        "on_romanian_public_roads",
        "vehicle_mmta_kg",
        "gross_weight_kg",
        "goods_value_excl_vat_lei",
        "declared_start_date",
        "offense_kind",
    ),
}


class Compliance2026Input(FactInput):
    mode: Literal["ro_efactura_oug120", "saft_d406_opanaf1783", "ro_etransport_oug41"]
    # RO e-Factura (OUG 120/2021 + Legea 88/2026 + OUG 89/2025)
    issued_date: date | None = None
    latest_issue_date: date | None = Field(default=None, description="Latest lawful invoice date under FC 319(16).")
    supplier_identified_by_cnp: bool | None = None
    buyer_other_eu_vat_id: bool | None = None
    seller_optional_registry: bool | None = None
    classified_security_contract: bool | None = None
    constitutes_crime: bool | None = None
    efactura_relationship: Literal[
        "b2b_established",
        "b2b_non_established_ro_vat",
        "b2b_other",
        "b2g",
        "b2c",
    ] | None = None
    issuer_established_in_ro: bool | None = None
    place_of_supply_in_ro: bool | None = None
    buyer_vat_registered_art316: bool | None = None
    document_kind: Literal["invoice", "qualifying_fiscal_receipt", "other_simplified_invoice"] | None = None
    supply_kind: Literal["ordinary", "export_goods", "intra_eu_goods"] | None = None
    seller_farmer_art315_1: bool | None = None
    off_system_invoice_total_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # SAF-T D406 (OPANAF 1783/2021 + CPF Art. 337^1)
    saft_cohort: Literal[
        "large_existing_2021",
        "medium_at_end_2021",
        "small_continuing",
        "non_resident_vat_only",
    ] | None = None
    registration_date: date | None = None
    eval_date: date | None = None
    # OPANAF 1783/2021: the D406 obligation starts in 2022. Lean decides coverage and the holiday table.
    reporting_year: CalendarYear | None = Field(default=None, ge=2022)
    reporting_month: int | None = Field(default=None, ge=1, le=12)
    saft_violation: Literal["compliant", "non_filing", "incorrect_or_incomplete"] | None = None
    saft_frequency: Literal["monthly", "quarterly"] | None = None
    saft_filer_form: Literal[
        "listed_pt3", "pfa", "individual_enterprise", "family_enterprise", "natural_person_for_profit",
        "family_association", "lawyer_office", "notarial_practice", "individual_medical_office",
        "insolvency_practitioners", "professional_sole_limited_liability", "public_institution",
        "administrative_authority", "other_regulated_liberal_profession", "classified_disclosure",
        "nonprofit_double_entry", "nonprofit_no_double_entry", "other_legal_person_double_entry",
        "other_legal_person_no_double_entry",
    ] | None = Field(default=None, description="OPANAF 1783/2021 Annex 5 points 3 and 4 filer or exemption category.")
    corrected_before_next_deadline: bool | None = None
    corrected_non_imputable_event: bool | None = None
    initial_invalid_filed_on: date | None = None
    valid_filed_on: date | None = None
    saft_suspended_on: date | None = None
    saft_resumed_on: date | None = None
    saft_already_obliged_since: date | None = None
    # RO e-Transport (OUG 41/2022 + OUG 129/2024 + Legea 102/2025)
    etransport_operation: Literal[
        "intra_eu_acquisition",
        "intra_eu_supply",
        "import_op",
        "export_op",
        "domestic_high_risk_between_ops",
        "domestic_non_high_risk",
    ] | None = None
    on_romanian_public_roads: bool | None = None
    vehicle_mmta_kg: int | None = Field(default=None, ge=100, le=100000)
    gross_weight_kg: Decimal | None = Field(default=None, ge=0, le=Decimal("1000000"), decimal_places=3)
    goods_value_excl_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    declared_start_date: date | None = None
    offense_kind: Literal["none", "non_declaration_art9", "expired_uit_art11_2", "driver_gps_failure_art8_3"] | None = None
    offender_kind: Literal["legal_person", "natural_person", "driver"] | None = None
    prior_offense_count: int | None = Field(default=None, ge=0, le=5)
    prior_sanction_dates: list[DayText] | None = Field(default=None)
    prior_offense_dates: list[DayText] | None = Field(default=None)
    offense_date: date | None = None
    etransport_exempt_art16: bool | None = None
    domestic_exemption: Literal["agricultural_producer", "cash_and_carry_self_transport"] | None = None
    finding_after_completion: bool | None = None
    supporting_documents_in_period: bool | None = None
    recorded_in_accounts_after_completion: bool | None = None
    undeclared_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)

    @field_validator("off_system_invoice_total_lei", "undeclared_value_lei", "goods_value_excl_vat_lei", mode="before")
    @classmethod
    def _v_dec(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator(
        "issued_date", "latest_issue_date", "registration_date", "eval_date", "declared_start_date",
        "offense_date", "initial_invalid_filed_on", "valid_filed_on", "saft_suspended_on",
        "saft_resumed_on", "saft_already_obliged_since", mode="before",
    )
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator("reporting_year", "reporting_month", "vehicle_mmta_kg", "prior_offense_count", mode="before")
    @classmethod
    def _v_int(cls, v: Any) -> Any:
        return _opt_int(v)

    @field_validator("prior_sanction_dates", "prior_offense_dates", mode="before")
    @classmethod
    def _v_prior_sanction_dates(cls, v: Any) -> list[str] | None:
        if v is None:
            return None
        if isinstance(v, str):
            if v.strip().lower() in ("", "unknown", "null", "none"):
                return None
            raise ValueError("prior_sanction_dates must be a list of ISO YYYY-MM-DD date strings.")
        if not isinstance(v, list):
            raise ValueError("prior_sanction_dates must be a list of ISO YYYY-MM-DD date strings.")
        out: list[str] = []
        for item in v:
            if isinstance(item, date):
                out.append(item.isoformat())
            elif isinstance(item, str):
                s = item.strip()
                if not ISO_DATE_PATTERN.match(s):
                    raise ValueError(f"Invalid prior_sanction_dates entry {item!r}: expected YYYY-MM-DD.")
                out.append(date.fromisoformat(s).isoformat())
            else:
                raise ValueError(f"Invalid prior_sanction_dates entry {item!r}: expected YYYY-MM-DD string.")
        return out

    @field_validator(
        "efactura_relationship",
        "document_kind",
        "supply_kind",
        "saft_cohort",
        "saft_filer_form",
        "saft_frequency",
        "saft_violation",
        "etransport_operation",
        "offender_kind",
        mode="before",
    )
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator("offense_kind", mode="before")
    @classmethod
    def _v_offense_kind(cls, v: Any) -> Any:
        return _opt_offense_kind(v)

    @field_validator(
        "issuer_established_in_ro",
        "place_of_supply_in_ro",
        "buyer_vat_registered_art316",
        "on_romanian_public_roads",
        "supplier_identified_by_cnp",
        "buyer_other_eu_vat_id",
        "etransport_exempt_art16",
        "finding_after_completion",
        "supporting_documents_in_period",
        "recorded_in_accounts_after_completion",
        "corrected_before_next_deadline",
        "corrected_non_imputable_event",
        mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "Compliance2026Input":
        _validate_required_mode_fields("compliance_efactura_saft_etransport", self)
        if self.efactura_relationship == "b2b_established" and self.issuer_established_in_ro is False:
            raise ValueError("An established B2B issuer must be established in Romania.")
        if self.efactura_relationship == "b2b_non_established_ro_vat" and self.issuer_established_in_ro:
            raise ValueError("A non-established issuer cannot also be established in Romania.")
        if self.saft_violation == "incorrect_or_incomplete" and self.valid_filed_on:
            if not (self.initial_invalid_filed_on or self.corrected_before_next_deadline or self.corrected_non_imputable_event):
                raise ValueError("Use the invalid filing date for an incorrect return and identify any correction.")
        if self.mode == "saft_d406_opanaf1783":
            if self.saft_frequency == "quarterly" and self.reporting_month not in (3, 6, 9, 12):
                raise ValueError("For quarterly D406 use reporting_month 3, 6, 9 or 12, the period end month.")
            if self.saft_resumed_on and not self.saft_suspended_on:
                raise ValueError("saft_resumed_on requires saft_suspended_on.")
            if self.valid_filed_on and self.initial_invalid_filed_on and self.valid_filed_on < self.initial_invalid_filed_on:
                raise ValueError("valid_filed_on cannot precede initial_invalid_filed_on.")
            if self.eval_date and any(d and d > self.eval_date for d in (self.initial_invalid_filed_on, self.valid_filed_on)):
                raise ValueError("Filing evidence must not postdate eval_date.")
        if self.mode == "ro_etransport_oug41":
            if (
                self.offense_kind is not None
                and self.offense_kind != "none"
                and self.prior_offense_count is None
                and self.prior_sanction_dates is not None
            ):
                self.prior_offense_count = len(self.prior_sanction_dates)
            if self.prior_offense_count is not None and self.prior_offense_count > 0 and self.prior_sanction_dates is None:
                raise ValueError(
                    "compliance_efactura_saft_etransport (ro_etransport_oug41) requires explicit prior_sanction_dates "
                    "when prior_offense_count > 0."
                )
            if self.prior_offense_count is not None and self.prior_sanction_dates is not None:
                if len(self.prior_sanction_dates) != self.prior_offense_count:
                    raise ValueError(
                        f"compliance_efactura_saft_etransport (ro_etransport_oug41): len(prior_sanction_dates) "
                        f"({len(self.prior_sanction_dates)}) must equal prior_offense_count ({self.prior_offense_count})."
                    )
            if len(self.prior_offense_dates or []) != len(self.prior_sanction_dates or []):
                raise ValueError("Each prior_sanction_dates entry needs its paired prior_offense_dates entry.")
            for act, sanction in zip(self.prior_offense_dates or [], self.prior_sanction_dates or [], strict=True):
                if act > sanction or (self.offense_date and date.fromisoformat(sanction) > self.offense_date):
                    raise ValueError("Prior commission must precede or equal sanction and sanction cannot follow offense_date.")
            if self.domestic_exemption and self.etransport_operation != "domestic_high_risk_between_ops":
                raise ValueError("domestic_exemption is limited to domestic high-risk consignments.")
            if self.undeclared_value_lei is not None and self.goods_value_excl_vat_lei is not None:
                if self.undeclared_value_lei > self.goods_value_excl_vat_lei:
                    raise ValueError("Undeclared goods value cannot exceed consignment value.")
        return self


# ---------------------------------------------------------------------------
# Engine 25: vat_residual_and_eu_sme (RoFiscal.Articles.VatResidual)
# ---------------------------------------------------------------------------
VAT_RESIDUAL_REQUIRED: dict[str, tuple[str, ...]] = {
    "eu_sme_cross_border_art310_2": (
        "direction",
        "established_in_origin_ms",
        "prior_union_eur",
        "current_union_eur",
        "has_ex_number",
    ),
    "vat_rate_291_live": ("supply_date", "rate_item_kind"),
    "vat_refund_303_or_reg_316": (
        "output_vat_lei", "deductible_vat_lei", "refund_requested", "prior_credit_lei",
        "prior_refund_requested", "opening_insolvency", "inspection_credit_lei", "inspection_credit_stayed",
        "unpaid_prior_and_assessed_lei", "excluded_prior_debits_lei", "registered_and_in_time",
    ),
    "bad_debt_or_cash_accounting": ("deferred_vat_lei", "reduction_lei", "is_bad_debt", "adjustment_established"),
}


class VatResidualEuSmallEnterpriseInput(FactInput):
    mode: Literal[
        "eu_sme_cross_border_art310_2",
        "vat_rate_291_live",
        "vat_refund_303_or_reg_316",
        "bad_debt_or_cash_accounting",
    ]
    # EU SME Art. 310^1 / 310^2
    direction: Literal["inbound_to_ro_art310_2", "outbound_from_ro_art310_1"] | None = None
    established_in_origin_ms: bool | None = None
    prior_union_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    current_union_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_ro_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    current_ro_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    has_ex_number: bool | None = None
    other_member_iso2: Literal[
        "AT", "BE", "BG", "CY", "CZ", "DE", "DK", "EE", "ES", "FI", "FR", "GR", "HR",
        "HU", "IE", "IT", "LT", "LU", "LV", "MT", "NL", "PL", "PT", "SE", "SI", "SK",
    ] | None = None
    host_currency: str | None = Field(default=None, pattern=r"^[A-Z]{3}$")
    prior_host_turnover: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    current_host_turnover: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_host_ceiling: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI)
    current_host_ceiling: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI)
    host_other_conditions_met: bool | None = Field(
        default=None, description="User-confirmed local conditions at the supply date, including sector, any second prior year and applicable tolerance. Never infer from turnover or an EX number."
    )
    ex_valid_for_host: bool | None = Field(default=None, description="The EX identifier covers the named destination.")
    host_notification_effective_date: date | None = Field(
        default=None, description="Date of official communication of the EX identifier or confirmation extending it to the destination. An application date is insufficient."
    )
    exemption_ceased: bool | None = None
    # Live VAT rate Art. 291 (19%->21%, 9%->11%, 5%->11% under Legea 141/2025)
    supply_date: date | None = None
    rate_item_kind: Literal[
        "standard",
        "human_medicine",
        "food_basic",
        "food_high_sugar_10g",
        "publication_books",
        "lodging_hotel",
        "catering_restaurant",
        "cultural_admission",
        "district_heat_listed",
    ] | None = None
    net_amount_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    food_listed_cn: bool | None = None
    alcoholic_beverage: bool | None = None
    cn2202: bool | None = None
    added_sugar: bool | None = None
    infant_milk_powder: bool | None = None
    food_supplement: bool | None = None
    total_sugar_mg_per_100g: int | None = Field(default=None, ge=0, le=100000)
    publication_excluded: bool | None = None
    admission_kind: Literal["castle", "museum", "memorial_house", "monument", "zoo", "botanical_garden", "cinema", "other_taxable"] | None = None
    heat_listed_consumer: bool | None = None
    # Art. 303 D300 settlement for registered filers within the limitation period.
    inspection_credit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    inspection_credit_stayed: bool | None = None
    unpaid_prior_and_assessed_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    excluded_prior_debits_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    registered_and_in_time: bool | None = None
    output_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    deductible_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_credit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_refund_requested: bool | None = None
    opening_insolvency: bool | None = None
    refund_requested: bool | None = None
    # Art. 282 / 287 cash accounting & bad debt reduction
    deferred_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    reduction_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    is_bad_debt: bool | None = None

    adjustment_established: bool | None = Field(default=None, description="VAT adjustment already established under Art. 287(d) for bad debt or Art. 287(a)-(c),(e) otherwise.")

    @field_validator(
        "prior_credit_lei", "inspection_credit_lei", "unpaid_prior_and_assessed_lei", "excluded_prior_debits_lei",
        "prior_host_turnover", "current_host_turnover", "prior_host_ceiling", "current_host_ceiling",
        "prior_union_eur",
        "current_union_eur",
        "prior_ro_lei",
        "current_ro_lei",
        "net_amount_lei",
        "output_vat_lei",
        "deductible_vat_lei",
        "deferred_vat_lei",
        "reduction_lei",
        mode="before",
    )
    @classmethod
    def _v_opt_dec(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator("supply_date", mode="before")
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator("direction", "rate_item_kind", mode="before")
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator(
        "established_in_origin_ms", "has_ex_number", "refund_requested", "is_bad_debt", "adjustment_established",
        "host_other_conditions_met", "ex_valid_for_host", "exemption_ceased",
        "food_listed_cn", "alcoholic_beverage", "cn2202", "added_sugar", "infant_milk_powder",
        "food_supplement", "publication_excluded", "heat_listed_consumer", "inspection_credit_stayed",
        "prior_refund_requested", "opening_insolvency", "registered_and_in_time", mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "VatResidualEuSmallEnterpriseInput":
        _validate_required_mode_fields("vat_residual_and_eu_sme", self)
        if _vat_supply_before_coverage(self):
            return self
        if self.mode == "eu_sme_cross_border_art310_2":
            if self.has_ex_number is False and self.ex_valid_for_host:
                raise fact_conflict(
                    "An EX number must have been issued before it can cover a destination.",
                    "Codul EX trebuie emis înainte de a fi valabil pentru o destinație.",
                )
            if self.direction == "inbound_to_ro_art310_2":
                check_union_turnover(self.prior_union_eur, self.prior_ro_lei)
                check_union_turnover(self.current_union_eur, self.current_ro_lei)
            if self.direction == "outbound_from_ro_art310_1":
                if self.other_member_iso2 == "AT" and (
                    self.host_currency != "EUR" or self.prior_host_ceiling != 55000 or self.current_host_ceiling != 60500
                ):
                    raise ValueError("Austria requires EUR 55,000 prior and 60,500 current including the 10% tolerance.")
                if self.host_currency == "EUR" and (
                    self.prior_host_turnover > self.prior_union_eur or self.current_host_turnover > self.current_union_eur
                ):
                    raise ValueError("Euro-denominated host turnover cannot exceed Union turnover.")
        if self.mode == "vat_rate_291_live":
            if self.rate_item_kind == "food_high_sugar_10g" and (
                not self.added_sugar or self.total_sugar_mg_per_100g < 10000
            ):
                raise ValueError("Use food_basic for no added sugar or total sugar below 10g/100g.")
        if self.mode == "vat_refund_303_or_reg_316":
            if not self.registered_and_in_time:
                raise ValueError("Art. 303 requires a registered filer and unexpired claims. Registration is outside this calculation.")
            if self.excluded_prior_debits_lei > self.unpaid_prior_and_assessed_lei:
                raise ValueError("Excluded debits may not exceed unpaid prior and assessed balances.")
        if self.mode == "bad_debt_or_cash_accounting":
            if not self.adjustment_established:
                raise ValueError("An established Art. 287 adjustment is required. Private-debtor Art. 287(f) is outside scope.")
            if self.is_bad_debt and self.reduction_lei > self.deferred_vat_lei:
                raise ValueError("Art. 287(d) adjustment cannot exceed remaining deferred VAT.")
        return self


# ---------------------------------------------------------------------------
# Engine 26: proc_sanctions (RoFiscal.Procedure.ProcSanctions)
# ---------------------------------------------------------------------------
PROC_SANCTIONS_REQUIRED: dict[str, tuple[str, ...]] = {
    "cpf_nondecl_penalty_art181": ("undeclared_principal_lei", "delay_days", "nondecl_modifier"),
    "cpf_compensation_art167": ("gross_refund_lei", "arrears_lei", "cash_requested_by_taxpayer"),
    "ro_etva_oug70_2024": ("eval_date", "vat_return_due_date", "prefilled_vat_lei", "declared_vat_lei"),
    "cash_limits_l70_2015": ("eval_date", "cash_channel", "cash_amount_lei"),
    "amef_sanctions_oug28_1999": (
        "offense_date", "sanction_date", "as_of_knowledge_date", "amef_offense", "qualifying_vending_contract",
    ),
    "disability_quota_l448_art78": (
        "period_date",
        "total_employees",
        "employed_disabled_staff",
        "min_gross_wage_lei",
        "disability_option",
    ),
    "og2_early_payment_appeal": (
        "sector",
        "fine_min_lei",
        "fine_max_lei",
        "applied_fine_lei",
        "served_date",
        "pay_or_appeal_date",
    ),
}


class ProcSanctionsInput(FactInput):
    mode: Literal[
        "cpf_nondecl_penalty_art181",
        "cpf_compensation_art167",
        "ro_etva_oug70_2024",
        "cash_limits_l70_2015",
        "amef_sanctions_oug28_1999",
        "disability_quota_l448_art78",
        "og2_early_payment_appeal",
    ]
    # CPF Art. 181 non-declaration penalty
    undeclared_principal_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    delay_days: int | None = Field(default=None, ge=0, le=10000)
    nondecl_modifier: Literal[
        "standard",
        "paid_within_deadline_75pct_cut",
        "tax_evasion_doubled",
        "applied_published_interpretation",
    ] | None = None
    # CPF Art. 167/168 refund & arrears offset
    gross_refund_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_retained_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    arrears_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    is_protected_transfer_art168_12: bool | None = None
    is_income_or_social_diff: bool | None = None
    cash_requested_by_taxpayer: bool | None = None
    same_public_authority: bool | None = None
    claims_certain_liquid_due: bool | None = None
    entitled_recipient: bool | None = None
    # RO e-TVA (OUG 70/2024 + OUG 89/2025 2026 repeals!)
    eval_date: date | None = None
    vat_return_due_date: date | None = None
    uses_cash_vat: bool | None = None
    prefilled_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    declared_vat_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    etva_row_excluded: bool | None = Field(
        default=None, description="Regularization, material error, insufficient/uncorrelated data or ministerial exclusion."
    )
    threshold_modified_by_order: bool | None = None
    # Cash limits Legea 70/2015 (+ ICCJ HP 51/2026!)
    cash_channel: Literal[
        "receipt_b2b",
        "payment_b2b",
        "b2c_trade",
        "associate_or_pf_financing",
        "p2p_transaction",
    ] | None = None
    cash_amount_lei: Decimal | None = Field(
        default=None, ge=0, le=MAX_MONEY_LEI,
        description="Daily total for one counterparty, single P2P transaction, or full amount under one financing resolution.",
    )
    other_payment_totals_lei: list[Decimal] | None = Field(default=None)
    advances_against_payment_cap_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    instalment_sale: bool | None = None
    constitutes_crime: bool | None = None
    is_cash_and_carry: bool | None = None
    split_above_ceiling: bool | None = None
    # AMEF cash registers OUG 28/1999 (+ QR moratorium OUG 68/2025)
    offense_date: date | None = None
    sanction_date: date | None = None
    as_of_knowledge_date: date | None = None
    qualifying_vending_contract: bool | None = None
    amef_offense: Literal[
        "no_register",
        "no_anaf_connection",
        "qr_or_receipt_id_omission",
        "other_receipt_defect",
        "electronic_register_deadline",
    ] | None = None
    # Disability quota Legea 448/2006 Art. 78
    period_date: date | None = None
    total_employees: int | None = Field(default=None, ge=0, le=1000000)
    personal_assistants: int | None = Field(default=None, ge=0, le=1000000)
    employed_disabled_staff: Decimal | None = Field(default=None, ge=0, le=Decimal("1000000"))
    min_gross_wage_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    is_defense_or_security: bool | None = None
    is_public_entity: bool | None = None
    disability_option: Literal["option_a_full_budget", "option_b_mixed_protected_units"] | None = None
    protected_purchases_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    budget_payment_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    protected_source_eligible: bool | None = Field(
        default=None, description="Authorized protected unit, qualifying own work by disabled workers and valid partnership."
    )
    general_og2_applicable: bool | None = None
    # OG 2/2001 Arts. 28 & 31 early payment (excl. L296/2023 Art. LVIII) & 15-clear-day appeal
    sector: Literal[
        "cpf",
        "fiscal_code",
        "cash_law_70",
        "amef_oug_28",
        "accounting_law_82",
        "etransport_oug_41",
        "other_legea296_exclusion",
        "urbanism_unauthorized",
        "general_other",
        "urbanism_permitted",
    ] | None = None
    fine_min_lei: int | None = Field(default=None, ge=1, le=10000000)
    fine_max_lei: int | None = Field(default=None, ge=1, le=10000000)
    applied_fine_lei: int | None = Field(default=None, ge=1, le=10000000)
    served_date: date | None = None
    pay_or_appeal_date: date | None = None

    @field_validator("prior_retained_lei", "protected_purchases_lei", mode="before")
    @classmethod
    def _v_dec(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "undeclared_principal_lei",
        "gross_refund_lei",
        "arrears_lei",
        "prefilled_vat_lei",
        "declared_vat_lei",
        "cash_amount_lei",
        "advances_against_payment_cap_lei",
        "budget_payment_lei",
        "employed_disabled_staff",
        "min_gross_wage_lei",
        mode="before",
    )
    @classmethod
    def _v_opt_dec(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator(
        "eval_date",
        "vat_return_due_date",
        "offense_date",
        "sanction_date",
        "as_of_knowledge_date",
        "period_date",
        "served_date",
        "pay_or_appeal_date",
        mode="before",
    )
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator("delay_days", "total_employees", "fine_min_lei", "fine_max_lei", "applied_fine_lei", mode="before")
    @classmethod
    def _v_int(cls, v: Any) -> Any:
        return _opt_int(v)

    @field_validator("nondecl_modifier", "cash_channel", "amef_offense", "disability_option", "sector", mode="before")
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator(
        "cash_requested_by_taxpayer", "same_public_authority", "claims_certain_liquid_due", "entitled_recipient",
        "etva_row_excluded", "threshold_modified_by_order", "qualifying_vending_contract",
        "protected_source_eligible", "general_og2_applicable", mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "ProcSanctionsInput":
        _validate_required_mode_fields("proc_sanctions", self)
        if self.is_defense_or_security and not self.is_public_entity:
            raise ValueError("A defence or security institution must be public.")
        if self.disability_option != "option_b_mixed_protected_units":
            self.reject_fields("protected_purchases_lei")
        if self.prior_retained_lei and not self.is_income_or_social_diff:
            raise ValueError("Prior retention needs an income tax or social contribution difference.")
        if self.cash_channel not in ("receipt_b2b", "payment_b2b"):
            self.reject_fields("is_cash_and_carry")
        if self.cash_channel != "b2c_trade":
            self.reject_fields("instalment_sale")
        if self.mode == "cash_limits_l70_2015":
            for other in self.other_payment_totals_lei or []:
                if not 0 <= _check_decimal_2dp(other) <= MAX_MONEY_LEI:
                    raise ValueError("Invalid daily counterparty total.")
            if self.cash_channel != "payment_b2b" and (self.other_payment_totals_lei or self.advances_against_payment_cap_lei):
                raise ValueError("Only payment_b2b permits additional counterparty totals or advances.")
        if self.mode == "og2_early_payment_appeal" and self.sector == "general_other" and not self.general_og2_applicable:
            raise ValueError("Confirm general_og2_applicable or choose the specific sector and its statutory exclusions.")
        if self.mode == "amef_sanctions_oug28_1999" and self.as_of_knowledge_date and self.sanction_date:
            if self.as_of_knowledge_date < self.sanction_date:
                raise ValueError("as_of_knowledge_date cannot precede sanction_date.")
        return self


# ---------------------------------------------------------------------------
# Engine 27: cit_residual_and_bonus_3pct (RoFiscal.Articles.CitResidual)
# ---------------------------------------------------------------------------
CIT_RESIDUAL_REQUIRED: dict[str, tuple[str, ...]] = {
    "bonification_3pct_oug8_2026": ("fiscal_year_start_year", "bonus_payer_kind", "annual_tax_or_micro_lei"),
    "rd_portfolio_art20_20s1": (
        "fiscal_year_start_year",
        "rd_choice",
        "rd_category",
        "objectives_achieved",
        "rd_eligible_expenses_lei",
        "annual_cit_lei",
    ),
    "art15_nonprofit_cit": ("listed_exempt_income_lei", "other_economic_income_lei", "bnr_eur_ron"),
    "art43_corporate_dividend": (
        "gross_dividend_lei",
        "approved_date",
        "holding_pct",
        "holding_acquired_date",
        "recipient_is_ro_cit_payer",
        "payer_is_ro_cit_payer",
    ),
    "art24_parent_sub": ("holding_pct", "holding_acquired_date", "dividend_registered_date"),
    "cit_prepayment_and_d101": ("fiscal_year_start_year", "quarter", "cit_system", "applies_oug153"),
}


class CitResidualBonus3PctInput(FactInput):
    mode: Literal[
        "bonification_3pct_oug8_2026",
        "rd_portfolio_art20_20s1",
        "art15_nonprofit_cit",
        "art43_corporate_dividend",
        "art24_parent_sub",
        "cit_prepayment_and_d101",
    ]
    # 3% Bonification OUG 8/2026 + OMF 987/2026 (all Option Bool default None -> Lean blocks if omitted!)
    fiscal_year_start_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    bonus_payer_kind: Literal["profit_tax_or_imca", "micro"] | None = None
    annual_tax_or_micro_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    redirected_sponsorship_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    all_vector_returns_filed: bool | None = None
    omitted_returns_covered_by_assessment: bool | None = None
    paid_in_full_on_time: bool | None = None
    no_other_arrears_at_deadline: bool | None = None
    # R&D Art. 20 / 20^1
    rd_choice: Literal["extra_deduction_50pct_art20", "tax_credit_10pct_art20_1", "both_art20_and_20_1"] | None = None
    rd_category: Literal["fundamental", "applied", "experimental_development"] | None = None
    rd_in_ro_eu_eea: bool | None = None
    rd_state_aid_compliant: bool | None = None
    rd_exploitable_results: bool | None = None
    rd_relevant_to_activity: bool | None = None
    objectives_achieved: bool | None = None
    rd_eligible_expenses_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    annual_cit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Art. 15 Nonprofit CIT
    listed_exempt_income_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    other_economic_income_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    bnr_eur_ron: Decimal | None = None
    ordinary_taxable_profit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    special_activity_revenue_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    special_activity_profit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Art. 43 corporate dividend & Art. 24 parent-subsidiary
    gross_dividend_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    approved_date: date | None = None
    dividend_paid: bool | None = None
    is_interim_dividend: bool | None = None
    paid_date: date | None = None
    holding_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("100"))
    holding_acquired_date: date | None = None
    recipient_is_ro_cit_payer: bool | None = None
    payer_is_ro_cit_payer: bool | None = None
    recipient_is_pension_fund: bool | None = None
    recipient_listed_form: bool | None = None
    payer_listed_form: bool | None = None
    unchanged_since_close: bool | None = None
    interim_reporting_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    continuous_one_year_holding: bool | None = None
    non_genuine_arrangement: bool | None = None
    dividend_registered_date: date | None = None
    recipient_qualifies: bool | None = None
    subsidiary_qualifies: bool | None = None
    liquidation_distribution: bool | None = None
    deductible_at_subsidiary: bool | None = None
    # Art. 41 prepayment & Art. 42 D101 deadline
    quarter: int | None = Field(default=None, ge=1, le=4)
    cit_system: Literal["quarterly_actual", "annual_with_anticipated", "annual_accounting_profit_q1_q3"] | None = None
    prior_year_annual_cit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    cpi_factor: Decimal | None = Field(default=None, ge=Decimal("0.5"), le=Decimal("5.0"))
    period_accounting_profit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    applies_oug153: bool | None = None

    @field_validator("redirected_sponsorship_lei", "special_activity_revenue_lei", mode="before")
    @classmethod
    def _v_dec(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "annual_tax_or_micro_lei",
        "rd_eligible_expenses_lei",
        "annual_cit_lei",
        "listed_exempt_income_lei",
        "other_economic_income_lei",
        "ordinary_taxable_profit_lei",
        "special_activity_profit_lei",
        "gross_dividend_lei",
        "holding_pct",
        "prior_year_annual_cit_lei",
        "period_accounting_profit_lei",
        mode="before",
    )
    @classmethod
    def _v_opt_dec(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator("bnr_eur_ron", "cpi_factor", mode="before")
    @classmethod
    def _v_opt_fx(cls, v: Any) -> Decimal | None:
        return _opt_fx(v)

    @field_validator("approved_date", "paid_date", "holding_acquired_date", "dividend_registered_date", mode="before")
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator("fiscal_year_start_year", "quarter", mode="before")
    @classmethod
    def _v_int(cls, v: Any) -> Any:
        return _opt_int(v)

    @field_validator("bonus_payer_kind", "rd_choice", "rd_category", "cit_system", mode="before")
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator(
        "all_vector_returns_filed",
        "omitted_returns_covered_by_assessment",
        "paid_in_full_on_time",
        "no_other_arrears_at_deadline",
        "rd_in_ro_eu_eea",
        "rd_state_aid_compliant",
        "rd_exploitable_results",
        "rd_relevant_to_activity",
        "objectives_achieved",
        "recipient_is_ro_cit_payer",
        "payer_is_ro_cit_payer",
        "recipient_qualifies",
        "subsidiary_qualifies",
        "liquidation_distribution",
        "deductible_at_subsidiary",
        "applies_oug153",
        mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "CitResidualBonus3PctInput":
        _validate_required_mode_fields("cit_residual_and_bonus_3pct", self)
        if self.mode == "cit_prepayment_and_d101" and self.applies_oug153:
            raise ValueError("Combined prepayment and D101 covers a continuing calendar taxpayer outside OUG 153. "
                             "Use the fiscal deadlines engine for a separate historical deadline.")
        if self.bonus_payer_kind == "micro":
            self.reject_fields("redirected_sponsorship_lei")
        if self.special_activity_profit_lei and not self.special_activity_revenue_lei:
            raise ValueError("Special activity profit requires positive special activity revenue.")
        if self.dividend_paid is False:
            self.reject_fields("paid_date")
        if self.is_interim_dividend is False:
            self.reject_fields("interim_reporting_year")
        if self.mode == "art43_corporate_dividend":
            if self.interim_reporting_year is not None and self.interim_reporting_year > self.approved_date.year:
                raise ValueError("The interim reporting year cannot follow distribution.")
            if self.paid_date and self.paid_date.year > self.approved_date.year and self.unchanged_since_close is not True:
                raise ValueError("Confirm unchanged_since_close or assess the two ownership snapshots separately.")
            if self.holding_pct >= 10 and self.recipient_is_ro_cit_payer and self.payer_is_ro_cit_payer:
                if self.recipient_listed_form is None or self.payer_listed_form is None:
                    raise ValueError("Art. 43(4) needs recipient_listed_form and payer_listed_form.")
        if self.mode == "art24_parent_sub" and self.recipient_qualifies and self.subsidiary_qualifies and self.holding_pct >= 10:
            if self.continuous_one_year_holding is None or self.non_genuine_arrangement is None:
                raise ValueError("Art. 24 needs continuous_one_year_holding and non_genuine_arrangement.")
            ha, dr = self.holding_acquired_date, self.dividend_registered_date
            if ha > dr or (not self.continuous_one_year_holding and
                    (ha.year + 1, ha.month, ha.day) <= (dr.year, dr.month, dr.day)):
                raise ValueError("Supply the start of the uninterrupted holding at registration.")
        return self


# ---------------------------------------------------------------------------
# Engine 28: pit_ssc_residual_and_cei (RoFiscal.Articles.PitSscResidual)
# ---------------------------------------------------------------------------
PAYROLL_EMPLOYERS = ("public_institution", "nonprofit", "microenterprise", "profit_tax_company", "personal_employer")
PAYROLL_FILING_FIELDS = (
    "payroll_filing_case", "salary_month", "insurance_event_month", "treaty_threshold_month",
    "filing_average_employees", "filing_revenue_eur", "resident_employer_elects", "mission_election_communicated",
)
NORM_FIELDS = (
    "norm_liberal_profession", "mixed_non_norm_activity", "norm_prior_gross_lei", "norm_prior_bnr_avg",
    "real_system_election", "election_year", "reversion_year", "timely_reversion_filed", "norm_activities",
)
NORM_SCHEDULE_INPUTS = (
    "norm_schedule_page", "published_norm_lei", "norm_active_days", "norm_multiplier", "norm_schedule_checked",
)


class IncomeNormActivity(FactInput):
    norm_county: Literal[*county_directory()] = Field(description="ANAF county code, e.g. CJ, TM or B.")
    norm_locality: str = Field(min_length=1, description="Exact locality or schedule area column.")
    caen_code: str = Field(pattern=r"^[0-9]{4}$")
    caen_revision: Literal["rev2", "rev3"]
    in_norm_nomenclature: bool = Field(description="Activity qualifies under the nomenclature. Code alone is insufficient.")
    norm_schedule_page: int | None = Field(default=None, ge=1)
    published_norm_lei: Decimal | None = Field(default=None, gt=0, le=MAX_MONEY_LEI, decimal_places=2)
    norm_active_days: int | None = Field(default=None, ge=0, le=366)
    norm_multiplier: Decimal | None = Field(default=None, ge=0, max_digits=18, description=(
        "Final multiplier after all applicable local corrections, e.g. 0.8 for a 20% decrease, 1 only if confirmed."
    ))
    norm_schedule_checked: bool | None = Field(default=None, description=(
        "True only if the user confirms the ANAF schedule row, activity, locality and correction factors for the income year."
    ))

    @model_validator(mode="after")
    def _schedule(self) -> "IncomeNormActivity":
        if not self.norm_locality.strip():
            raise fact_missing("norm_locality")
        return self


PIT_SSC_REQUIRED: dict[str, tuple[str, ...]] = {
    "income_norm_art69": (
        "income_year", "norm_activities", "norm_liberal_profession", "mixed_non_norm_activity",
        "norm_prior_gross_lei", "real_system_election",
    ),
    "payroll_cadence": ("payroll_filing_case",),
    "salary_filing": ("payroll_filing_case",),
    "form230_redirection_art123_1": (
        "already_redirected_same_period_source",
        "is_salary_or_assimilated_art78_82",
        "annual_salary_pit_lei",
        "beneficiary_type",
        "beneficiary_in_anaf_registry",
        "filing_date",
        "income_year",
    ),
    "anrp_settlement_art68_2": (
        "gross_payment_lei",
        "total_claim_right_value_lei",
        "documented_total_cost_lei",
        "has_expense_substantiation",
        "is_original_owner_or_heir",
        "art7_criteria_met_count",
    ),
    "nonresident_gambling_art110": ("gambling_kind", "pay_date", "gross_payout_lei", "withheld_at_source"),
    "loss_carryforward_art118": (
        "same_source_eligible",
        "is_definitive_transitional_loss",
        "current_year",
        "current_net_income_lei",
        "prior_loss_origin_year",
        "prior_loss_remaining_lei",
    ),
    "cei_account_l202_2026": (
        "cei_action",
        "eval_date",
        "cei_account_type",
        "cei_amount_lei",
        "holder_age_years",
        "has_opened_pension_rights",
    ),
    # Lean asks for the other room facts in the year that reads them.
    "short_term_rooms_art85": ("income_year",),
}


class PitSscResidualCeiInput(FactInput):
    mode: Literal[
        "income_norm_art69",
        "payroll_cadence",
        "salary_filing",
        "form230_redirection_art123_1",
        "anrp_settlement_art68_2",
        "nonresident_gambling_art110",
        "loss_carryforward_art118",
        "cei_account_l202_2026",
        "short_term_rooms_art85",
    ]
    norm_activities: list[IncomeNormActivity] | None = Field(default=None, min_length=1)
    norm_liberal_profession: bool | None = None
    mixed_non_norm_activity: bool | None = None
    norm_prior_gross_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2)
    norm_prior_bnr_avg: Decimal | None = Field(default=None, gt=0, le=50, decimal_places=4, description=(
        "BNR annual average EUR/RON rate for the prior year."
    ))
    real_system_election: Literal["no_election", "elected", "reversion_requested"] | None = None
    election_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    reversion_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    timely_reversion_filed: bool | None = None
    # D112 filing and salary PIT (Arts. 80-82, 147).
    payroll_filing_case: Literal[
        "public_institution", "nonprofit", "microenterprise", "profit_tax_company", "personal_employer",
        "domestic_monthly", "domestic_quarterly", "quarterly_insurance_event",
        "foreign_salary", "foreign_third_party", "mission", "treaty_threshold",
    ] | None = Field(default=None, description=(
        "Use an employer type for ordinary D112 cadence. For deadlines use domestic_monthly or domestic_quarterly "
        "only if known, quarterly_insurance_event for a quarterly filer's sick leave or insurance termination."
    ))
    salary_month: date | None = Field(default=None, description="First day of the month the salary relates to.")
    insurance_event_month: date | None = Field(default=None, description="Month of medical leave or loss of insured status.")
    treaty_threshold_month: date | None = Field(default=None, description="Month the treaty stay limit was reached.")
    filing_average_employees: Decimal | None = Field(default=None, ge=0, le=100000000, decimal_places=4,
        description="Previous year's employee average in D112 returns or estimate declared at registration for a new company.")
    filing_revenue_eur: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2,
        description="Previous year's total revenue in EUR or estimate declared at registration for a new company.")
    resident_employer_elects: bool | None = None
    mission_election_communicated: bool | None = None
    # Form 230 Art. 123^1 (3.5% NGO / scholarship + mixed remainder!)
    is_salary_or_assimilated_art78_82: bool | None = Field(default=None, description=(
        "Form 230 eligibility only. Salary filing already specifies that the income is salary or equivalent."
    ))
    annual_salary_pit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    beneficiary_type: Literal["nonprofit_or_cult", "private_scholarship"] | None = None
    scholarship_documented_paid_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    also_redirect_remainder_to_ngo: bool | None = None
    requested_rate_pct: Decimal | None = Field(default=None, ge=0, le=Decimal("3.50"))
    duration_years: int | None = Field(default=None, ge=1, le=2)
    beneficiary_in_anaf_registry: bool | None = None
    already_redirected_same_period_source: bool | None = None
    first_income_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    filing_date: date | None = None
    income_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    # ANRP settlement Art. 68^2 / 115(2^1)
    gross_payment_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    total_claim_right_value_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    documented_total_cost_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    has_expense_substantiation: bool | None = None
    is_original_owner_or_heir: bool | None = None
    art7_criteria_met_count: int | None = Field(default=None, ge=0, le=7)
    annual_real_system_pit_due_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Non-resident gambling Art. 110 / 129
    pay_date: date | None = None
    gambling_kind: Literal["ordinary", "casino_poker_slot_scratch"] | None = None
    gross_payout_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    withheld_at_source: bool | None = None
    # Loss carryforward Art. 118 (70% cap, 7yr pre-2024 vs 5yr post-2023)
    current_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    current_net_income_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    prior_loss_origin_year: CalendarYear | None = Field(default=None, ge=1000, le=9999)
    prior_loss_remaining_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    same_source_eligible: bool | None = None
    is_definitive_transitional_loss: bool | None = None
    # CEI investment account Legea 202/2026 (eff. 2027-01-01)
    cei_action: Literal["contribution", "withdrawal"] | None = None
    eval_date: date | None = None
    cei_account_type: Literal["cei_s", "cei_d"] | None = None
    cei_contributor_role: Literal[
        "holder_pfa_real_system",
        "holder_employee_primary_job",
        "employer_primary_job",
        "holder_individual_other",
    ] | None = None
    cei_amount_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    holder_age_years: int | None = Field(default=None, ge=18, le=120)
    has_opened_pension_rights: bool | None = None
    is_heir_withdrawal_after_death: bool | None = None
    admin_is_ro_or_permanent_establishment: bool | None = None
    has_justifying_document: bool | None = None
    has_employer_contract_rule: bool | None = None
    changed_employer_mid_month: bool | None = None
    prior_employer_deduction_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    monthly_base_salary_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    other_33pct_benefits_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Short-term rooms Art. 85 (1-7 rooms, 30% flat deduction, 10% PIT)
    rooms_count: int | None = Field(default=None, ge=1, le=50)
    max_continuous_days_guest: int | None = Field(default=None, ge=1, le=365)
    is_art68_3_tourism_operator: bool | None = None
    gross_receipts_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    platform_commission_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Art. 85(2) as worded in 2025: the annual income norm is set by order, so the user gives it.
    annual_norm_income_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    # Art. 83(3) as worded in 2025: the days one tourist stayed in the calendar year, all stays together.
    longest_yearly_stay_days: int | None = Field(default=None, ge=0, le=366)
    # Art. 83(5) as worded in 2025: rooms that passed five in an earlier fiscal year leave the norm of Art. 85.
    room_limit_passed_earlier: bool | None = None

    @field_validator("other_33pct_benefits_lei", "platform_commission_lei", mode="before")
    @classmethod
    def _v_dec(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "annual_real_system_pit_due_lei",
        "prior_employer_deduction_lei",
        "annual_salary_pit_lei",
        "scholarship_documented_paid_lei",
        "requested_rate_pct",
        "gross_payment_lei",
        "total_claim_right_value_lei",
        "documented_total_cost_lei",
        "gross_payout_lei",
        "current_net_income_lei",
        "prior_loss_remaining_lei",
        "cei_amount_lei",
        "monthly_base_salary_lei",
        "gross_receipts_lei",
        "annual_norm_income_lei",
        mode="before",
    )
    @classmethod
    def _v_opt_dec(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator("filing_date", "eval_date", mode="before")
    @classmethod
    def _v_date(cls, v: Any) -> Any:
        return _opt_date(v)

    @field_validator(
        "income_year",
        "art7_criteria_met_count",
        "current_year",
        "prior_loss_origin_year",
        "holder_age_years",
        "rooms_count",
        "max_continuous_days_guest",
        "longest_yearly_stay_days",
        mode="before",
    )
    @classmethod
    def _v_int(cls, v: Any) -> Any:
        return _opt_int(v)

    @field_validator("beneficiary_type", "gambling_kind", "cei_action", "cei_account_type", "cei_contributor_role", mode="before")
    @classmethod
    def _v_str(cls, v: Any) -> Any:
        return _opt_str(v)

    @field_validator(
        "resident_employer_elects",
        "mission_election_communicated",
        "already_redirected_same_period_source",
        "is_salary_or_assimilated_art78_82",
        "beneficiary_in_anaf_registry",
        "has_expense_substantiation",
        "is_original_owner_or_heir",
        "withheld_at_source",
        "has_opened_pension_rights",
        "is_heir_withdrawal_after_death",
        "admin_is_ro_or_permanent_establishment",
        "has_justifying_document",
        "has_employer_contract_rule",
        "changed_employer_mid_month",
        "is_definitive_transitional_loss",
        "same_source_eligible",
        "is_art68_3_tourism_operator",
        "room_limit_passed_earlier",
        mode="before",
    )
    @classmethod
    def _v_bool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_serializer(mode="wrap")
    def _filing_inputs(self, handler):
        inputs = handler(self)
        if self.mode == "income_norm_art69":
            return {k: v for k, v in inputs.items() if k in ("mode", "income_year", *NORM_FIELDS)}
        if self.mode in ("payroll_cadence", "salary_filing"):
            return {k: v for k, v in inputs.items() if v is not None and k != "is_salary_or_assimilated_art78_82"}
        return {k: v for k, v in inputs.items() if k not in (*PAYROLL_FILING_FIELDS, *NORM_FIELDS)}

    @model_validator(mode="after")
    def _check_required(self) -> "PitSscResidualCeiInput":
        if self.mode == "payroll_cadence" and self.payroll_filing_case not in (None, *PAYROLL_EMPLOYERS):
            raise fact_conflict("Choose the employer type to determine the D112 frequency.",
                                "Alege tipul angajatorului pentru a stabili frecvența depunerii D112.")
        _validate_required_mode_fields("pit_ssc_residual_and_cei", self)
        if self.mode == "income_norm_art69":
            if self.income_year == county_norms_year():
                directory = county_directory()
                for row in self.norm_activities or ():
                    if row.norm_schedule_page and row.norm_schedule_page > directory[row.norm_county]["pages"]:
                        raise fact_conflict("That page is outside the county schedule.", "Pagina nu există în tabelul județului.")
            allowed = get_tier2_3_required_fields("pit_ssc_residual_and_cei", self)
            self.reject_fields(*(self.model_fields_set - {"mode", "norm_prior_bnr_avg", *allowed}))
            return self
        self.reject_fields(*NORM_FIELDS)
        if self.mode in ("payroll_cadence", "salary_filing"):
            allowed = get_tier2_3_required_fields("pit_ssc_residual_and_cei", self)
            if self.mode == "salary_filing":
                # This fact is implicit in a salary filing. A redundant true value adds no input to the proof.
                if self.is_salary_or_assimilated_art78_82 is False:
                    raise fact_conflict("Salary filing requires salary income or equivalent earnings.",
                                        "Declararea salariilor necesită venituri din salarii sau asimilate acestora.")
                allowed.append("is_salary_or_assimilated_art78_82")
            self.reject_fields(*(self.model_fields_set - {"mode", *allowed}))
            return self
        self.reject_fields(*PAYROLL_FILING_FIELDS)
        if self.mode == "anrp_settlement_art68_2":
            if self.documented_total_cost_lei and not self.has_expense_substantiation:
                raise ValueError("Documented costs conflict with the absence of supporting documents.")
            if self.total_claim_right_value_lei <= 0 or self.gross_payment_lei > self.total_claim_right_value_lei:
                raise ValueError("Provide the full positive claim value, at least as large as this ANRP payment.")
        if self.mode == "form230_redirection_art123_1" and self.first_income_year is not None:
            first = self.first_income_year
            if self.filing_date.year <= first:
                raise ValueError("File Form 230 after the end of the first income year covered.")
            if not first <= self.income_year < first + self.duration_years:
                raise ValueError("The income year must be covered by this Form 230 election.")
        elif self.mode == "loss_carryforward_art118":
            if self.prior_loss_origin_year >= self.current_year:
                raise ValueError("A prior loss must precede the assessment year.")
        elif self.mode == "nonresident_gambling_art110":
            if self.income_year is not None and self.income_year != self.pay_date.year:
                raise ValueError("The gambling payout must fall in the reported income year.")
        elif self.mode == "short_term_rooms_art85":
            if None not in (self.platform_commission_lei, self.gross_receipts_lei) and self.platform_commission_lei > self.gross_receipts_lei:
                raise ValueError("The retained commission cannot exceed pre-commission receipts.")
        elif self.mode == "cei_account_l202_2026" and self.cei_action == "contribution":
            if self.prior_employer_deduction_lei and not self.changed_employer_mid_month:
                raise ValueError("Prior employer deduction requires a change of employer during the month.")
        return self


# ---------------------------------------------------------------------------
# Engine 29: company_payout_comparison (RoFiscal.Calculations.CompanyPayout)
# ---------------------------------------------------------------------------
BUDGET_DEFAULTS = {
    "working_days_per_month": 20, "monthly_fringe_benefits_lei": Decimal(0),
    "meal_vouchers_monthly_lei": Decimal(0), "reinvested_profit_lei": Decimal(0),
    "legal_reserve_attributable_lei": Decimal(0), "sponsorship_lei": Decimal(0),
}

COMPANY_PAYOUT_REQUIRED: dict[str, tuple[str, ...]] = {
    "from_company_budget": ("tax_year", "annual_revenue_lei", "annual_deductible_expenses_lei"),
    "target_net_payout": ("tax_year", "target_net_lei"),
}


class CompanyPayoutInput(FactInput):
    micro_tax_base_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI, decimal_places=2,
        description="Art. 53 taxable revenue after exclusions and additions.")
    cap_additions_lei: Decimal = Field(default=Decimal("0"), ge=0, le=MAX_MONEY_LEI, decimal_places=2,
        description="Asset and land disposal additions to the accounting turnover cap test, from FY 2026.")
    eligible_personal_bonus: bool = Field(default=False, description="FY 2025 individual qualifies under OUG 8/2026 Art. 8, including timely filing and settlement.")
    investment_cass_exempt: bool = Field(default=False, description="Art. 154 exemption for investment income in the dividend payment year.")
    primary_job: bool = Field(default=True, description="The simulated salary or CIM is the employee's primary job for Art. 77.")
    mode: Literal["from_company_budget", "target_net_payout"] = Field(
        description=(
            "Choose 'target_net_payout' whenever the user asks how much company revenue/budget/tax is needed to take home "
            "or receive a specific net amount in personal pocket (target_net_lei). Choose 'from_company_budget' when the "
            "user gives company annual revenue and deductible expenses."
        )
    )
    # A four-digit calendar year. Lean decides which years the stored law covers.
    tax_year: CalendarYear = Field(ge=1000, le=9999, description="Fiscal year for the comparison.")
    dividend_distribution_year: CalendarYear = Field(
        ge=1000,
        le=9999,
        description=(
            "Year in which dividends are distributed (10% WHT in 2025, 16% WHT from 2026 under Legea 141/2025)."
        ),
    )
    dividend_payment_year: CalendarYear | None = Field(
        default=None,
        ge=1000,
        le=9999,
        description=(
            "Year in which the dividends are paid, when later than dividend_distribution_year, for example a 2025 "
            "interim distribution that keeps the 10% rate and is paid in 2027. The CASS thresholds use the minimum "
            "wage of 1 January of this year (Art. 135^1(3), Art. 170(4) lit. d)). Leave null when the two are the same."
        ),
    )
    bnr_close_prev_fiscal_year: Decimal | None = Field(
        default=None,
        description=(
            "BNR EUR reference rate of 31 December of the year before tax_year, in lei with at most 4 decimals. "
            "It converts the Art. 47(1)(c) microenterprise ceiling. Give it only for a fiscal year whose rate the "
            "bank has not published yet: a published rate is never replaced."
        ),
    )
    annual_revenue_lei: Decimal | None = Field(
        default=None,
        ge=0,
        le=MAX_MONEY_LEI,
        description="Company annual gross revenue in lei (required ONLY in from_company_budget mode; leave null in target_net_payout mode).",
    )
    annual_deductible_expenses_lei: Decimal | None = Field(
        default=None,
        ge=0,
        le=MAX_MONEY_LEI,
        description=(
            "Company annual deductible business expenses in lei, excluding founder salary/dividends "
            "(required for a company budget, also included in target billing when stated)."
        ),
    )
    target_net_lei: Decimal | None = Field(
        default=None,
        gt=0,
        le=MAX_MONEY_LEI,
        description="Desired annual net amount in personal pocket in lei (required ONLY in target_net_payout mode; leave null in from_company_budget mode).",
    )
    other_bucket_b_income_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    payment_year_other_bucket_b_income_lei: Decimal | None = Field(
        default=None,
        ge=0,
        le=MAX_MONEY_LEI,
        description=(
            "Other Art. 155(1)(c)-(h) income of the year the dividends are paid, when that year differs from tax_year. "
            "It sets the dividend CASS (Art. 170(2)), while other_bucket_b_income_lei, the income of tax_year, decides "
            "the PFA 6-wage floor (Art. 174(7)(b)). Leave null when the dividends are paid in tax_year or the amount "
            "is not stated: a dividend paid in another year then asks for it."
        ),
    )
    has_qualifying_salary_at_least_6_minimum_wages: bool = Field(
        ...,
        description=(
            "Whether the individual founder PERSONALLY earns qualifying salary income (CIM/mandate) of at least "
            "6 minimum wages (24,300 lei/year) from another employment, which waives the Art. 174(7)(a) 6-MW PFA CASS floor. "
            "NOT about whether the SRL has an employee."
        ),
    )
    is_pensioner: bool = Field(
        ...,
        description="Whether the individual founder is a pensioner (Art. 150(1) CAS exemption and Art. 174(7) PFA 6-MW CASS floor waiver).",
    )
    has_art174_7_other_exemption: bool = Field(
        ...,
        description="Whether the individual founder qualifies for another Art. 174(7) PFA 6-MW CASS floor exemption (e.g. student under 26, disability).",
    )
    linked_enterprise_revenue_lei: Decimal = Field(..., ge=0, le=MAX_MONEY_LEI)
    prior_micro_revenue_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    eligible_bonus_3pct: bool = Field(
        ...,
        description="FY 2025 ONLY: whether eligible for the OUG 8/2026 3% compliance bonus receivable (not applicable to FY 2026).",
    )
    micro_2025_has_listed_caen: bool | None = Field(
        default=None,
        description="For FY 2025 microenterprise only: whether the company operates under a listed 3% CAEN code (IT, HoReCa, legal, medical, etc.).",
    )
    micro_2025_q1_revenue_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    micro_2025_q2_revenue_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    micro_2025_q3_revenue_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    micro_2025_q4_revenue_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    micro_2025_q1_listed_caen: bool | None = None
    micro_2025_q2_listed_caen: bool | None = None
    micro_2025_q3_listed_caen: bool | None = None
    micro_2025_q4_listed_caen: bool | None = None
    micro_use_employment_contract_instead_of_mandate: bool = Field(
        ...,
        description="Whether the mandatory Art. 51(4) full-time contract in Micro-SRL uses a CIM employment contract instead of an administrator mandate.",
    )
    salary_slice_eligible: bool
    working_days_per_month: int | None = Field(default=None, ge=1, le=23)
    monthly_fringe_benefits_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    meal_vouchers_monthly_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    reinvested_profit_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    legal_reserve_attributable_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    sponsorship_lei: Decimal | None = Field(default=None, ge=0, le=MAX_MONEY_LEI)
    accounting_turnover_lei: Decimal | None = Field(
        default=None,
        ge=0,
        le=MAX_MONEY_LEI,
        description="Annual accounting turnover (cifra de afaceri) in lei; required when sponsorship_lei > 0 to compute the Art. 25(4)(i) 0.75% turnover cap.",
    )
    sponsorship_ngo_registered: bool | None = Field(
        default=None,
        description="Whether the sponsorship beneficiary NGO is registered in ANAF's Registrul entităților/unităților de cult (required when sponsorship_lei > 0).",
    )
    minimum_wage_jan1_lei: Decimal = Field(..., ge=1, le=Decimal("100000"))

    @field_validator("tax_year", "dividend_distribution_year", "dividend_payment_year", "working_days_per_month", mode="before")
    @classmethod
    def _v_tax_year(cls, v: Any) -> Any:
        v = _opt_int(v)
        if isinstance(v, str) and v.strip().isdigit():
            return int(v.strip())
        return v

    @field_validator("bnr_close_prev_fiscal_year", mode="before")
    @classmethod
    def _v_fx(cls, v: Any) -> Decimal | None:
        return None if v is None else _check_fx_4dp(v)

    @field_validator(
        "annual_revenue_lei",
        "annual_deductible_expenses_lei",
        "target_net_lei",
        "micro_2025_q1_revenue_lei",
        "micro_2025_q2_revenue_lei",
        "micro_2025_q3_revenue_lei",
        "micro_2025_q4_revenue_lei",
        "accounting_turnover_lei",
        "payment_year_other_bucket_b_income_lei",
        mode="before",
    )
    @classmethod
    def _v_opt_money(cls, v: Any) -> Decimal | None:
        return _opt_money(v)

    @field_validator(
        "other_bucket_b_income_lei",
        "linked_enterprise_revenue_lei",
        "prior_micro_revenue_lei",
        "monthly_fringe_benefits_lei",
        "meal_vouchers_monthly_lei",
        "reinvested_profit_lei",
        "legal_reserve_attributable_lei",
        "sponsorship_lei",
        "minimum_wage_jan1_lei",
        mode="before",
    )
    @classmethod
    def _v_dec(cls, v: Any) -> Decimal:
        return _check_decimal_2dp(v)

    @field_validator(
        "has_qualifying_salary_at_least_6_minimum_wages",
        "micro_2025_has_listed_caen",
        "micro_2025_q1_listed_caen",
        "micro_2025_q2_listed_caen",
        "micro_2025_q3_listed_caen",
        "micro_2025_q4_listed_caen",
        "sponsorship_ngo_registered",
        mode="before",
    )
    @classmethod
    def _v_tribool(cls, v: Any) -> bool | None:
        return _coerce_tribool(v)

    @model_validator(mode="after")
    def _check_required(self) -> "CompanyPayoutInput":
        _validate_required_mode_fields("company_payout_comparison", self)
        if self.dividend_distribution_year is not None and self.dividend_distribution_year < self.tax_year:
            raise ValueError("Distribution cannot predate the modeled profits. Use the actual interim year for interim dividends.")
        if self.dividend_payment_year is not None and self.dividend_payment_year < self.dividend_distribution_year:
            raise ValueError("Payment cannot predate the distribution.")
        quarters = [f"micro_2025_q{q}_{suffix}" for q in range(1, 5) for suffix in ("revenue_lei", "listed_caen")]
        # The two microenterprise rates and the OUG 8/2026 bonuses belong to FY 2025. Lean blocks an earlier year.
        if self.tax_year > 2025:
            self.reject_fields(*quarters, "micro_2025_has_listed_caen")
            if self.eligible_bonus_3pct or self.eligible_personal_bonus:
                raise ValueError("Only FY 2025 is eligible for the compliance bonuses.")
        if self.mode == "target_net_payout":
            self.reject_fields(*quarters, *BUDGET_DEFAULTS, "annual_revenue_lei",
                               "accounting_turnover_lei", "micro_tax_base_lei", "sponsorship_ngo_registered")
            if self.prior_micro_revenue_lei is None:
                self.prior_micro_revenue_lei = Decimal(0)
        else:
            self.reject_fields("target_net_lei", "prior_micro_revenue_lei")
            for key, default in BUDGET_DEFAULTS.items():
                if getattr(self, key) is None:
                    setattr(self, key, default)
        # OUG 8/2026 Art. 6 pct. 15-16 and Art. 10 alin. (3), (5): the turnover test starts with FY 2026.
        if self.cap_additions_lei and (self.mode == "target_net_payout" or self.tax_year < 2026):
            raise ValueError("Cap additions apply only to a budget from FY 2026.")
        if self.micro_2025_has_listed_caen is not None and self.micro_2025_q1_listed_caen is not None:
            raise ValueError("Use quarterly CAEN evidence or one full-year status, never both.")
        if self.primary_job is False and self.salary_slice_eligible:
            raise ValueError("A secondary job cannot receive the primary-job salary slice.")
        q_vals = (
            self.micro_2025_q1_revenue_lei,
            self.micro_2025_q2_revenue_lei,
            self.micro_2025_q3_revenue_lei,
            self.micro_2025_q4_revenue_lei,
        )
        n_q = sum(1 for q in q_vals if q is not None)
        if n_q not in (0, 4):
            raise ValueError("Provide all four micro_2025_q1..q4_revenue_lei values together or leave all four null.")
        ql_vals = (
            self.micro_2025_q1_listed_caen,
            self.micro_2025_q2_listed_caen,
            self.micro_2025_q3_listed_caen,
            self.micro_2025_q4_listed_caen,
        )
        n_ql = sum(1 for q in ql_vals if q is not None)
        if n_ql not in (0, 4):
            raise ValueError("Provide all four micro_2025_q1..q4_listed_caen flags together or leave all four null.")
        return self


TIER2_3_ENGINE_INPUT_MODELS: dict[str, type[StrictModel]] = {
    "vat_special_regimes": VatSpecialRegimesInput,
    "cit_intl_and_pillar2": CitIntlPillar2Input,
    "dtt_and_eu_a1": TreatyAndEuA1Input,
    "title9_full_exemptions": Title9FullExemptionsInput,
    "cpf_full_procedure": CpfFullProcedureInput,
    "compliance_efactura_saft_etransport": Compliance2026Input,
    "vat_residual_and_eu_sme": VatResidualEuSmallEnterpriseInput,
    "proc_sanctions": ProcSanctionsInput,
    "cit_residual_and_bonus_3pct": CitResidualBonus3PctInput,
    "pit_ssc_residual_and_cei": PitSscResidualCeiInput,
    "company_payout_comparison": CompanyPayoutInput,
}

TIER2_3_REQUIRED_BY_ENGINE: dict[str, dict[str, tuple[str, ...]]] = {
    "vat_special_regimes": VAT_SPECIAL_REQUIRED,
    "cit_intl_and_pillar2": CIT_INTL_REQUIRED,
    "dtt_and_eu_a1": DTT_A1_REQUIRED,
    "title9_full_exemptions": TITLE9_EXEMPT_REQUIRED,
    "cpf_full_procedure": CPF_FULL_REQUIRED,
    "compliance_efactura_saft_etransport": COMPLIANCE_REQUIRED,
    "vat_residual_and_eu_sme": VAT_RESIDUAL_REQUIRED,
    "proc_sanctions": PROC_SANCTIONS_REQUIRED,
    "cit_residual_and_bonus_3pct": CIT_RESIDUAL_REQUIRED,
    "pit_ssc_residual_and_cei": PIT_SSC_REQUIRED,
    "company_payout_comparison": COMPANY_PAYOUT_REQUIRED,
}


def _vat_supply_before_coverage(obj: Any) -> bool:
    """A dated VAT residual query whose supply day is before coverage. Lean answers it from that day alone."""
    from app.backend.engine_inputs import vat_dated_before_coverage

    if _get_field(obj, "mode") not in ("eu_sme_cross_border_art310_2", "vat_rate_291_live"):
        return False
    day = _get_field(obj, "supply_date")
    if isinstance(day, str):
        try:
            day = date.fromisoformat(day)
        except ValueError:
            return False
    return vat_dated_before_coverage(day)


def get_tier2_3_required_fields(engine: str, obj: Any) -> list[str]:
    """Single source of truth for per-mode + conditional required fields across all 10 Tier 2/3 engines.

    Used by both Pydantic @model_validator (HTTP 422 on /api/prove) and llm_translator (needs_clarification on /api/ask).
    """
    mode = _get_field(obj, "mode")
    if mode is None:
        return ["mode"]
    req = list(TIER2_3_REQUIRED_BY_ENGINE.get(engine, {}).get(str(mode), ()))

    if engine == "vat_residual_and_eu_sme" and _vat_supply_before_coverage(obj):
        return ["supply_date"]

    if engine == "vat_special_regimes":
        if mode == "vat_fiscal_group_art269_9":
            conditions = ("all_members_in_ro", "all_taxable_persons", "all_legally_independent")
            if _get_field(obj, "member_count") != 1 and not any(
                _get_field(obj, field) is False for field in (*conditions, "close_links_org_fin_econ")
            ):
                req.extend((*conditions, "minimum_common_capital_pct", "exclusive_group_membership",
                            "group_commitment_years", "same_vat_period"))
        if mode == "toms_art311" and _get_field(obj, "trip_scope") == "mixed_eu_non_eu":
            req.extend(["outside_eu_share_num", "outside_eu_share_den"])
        if mode == "second_hand_margin_art312":
            if _get_field(obj, "goods_category") == "antique":
                req.append("antique_age_years")
            if _get_field(obj, "goods_category") == "second_hand_good":
                req.append("second_hand_eligible_hg86")
            if _get_field(obj, "rate_track") == "reduced_11":
                req.append("reduced_basis_art291")
        elif mode == "investment_gold_art313":
            gk = _get_field(obj, "gold_item_kind")
            if gk == "investment_bar":
                req.extend(["gold_purity_per_thousand", "gold_weight_mg", "bullion_market_accepted"])
            elif gk == "investment_coin":
                req.extend(["gold_purity_per_thousand", "gold_coin_mint_year", "coin_legal_tender", "normal_sale_price_lei", "contained_gold_value_lei"])
            elif gk == "raw_gold_325":
                req.append("gold_purity_per_thousand")
            if _get_field(obj, "option_to_tax_notified") is True:
                req.append("option_notice_date")
        elif mode == "oss_ioss_art314_315":
            sc = _get_field(obj, "oss_scheme")
            if sc == "union_oss":
                req.extend(["supply_date", "reporting_quarter", "oss_supply_kind"])
                if _get_field(obj, "oss_supply_kind") == "intra_eu_distance_sale":
                    req.append("is_margin_scheme_good")
                if _get_field(obj, "oss_supply_kind") == "cross_border_b2c_service":
                    req.append("supplier_established_in_consumption_ms")
            elif sc == "ioss":
                if any(_get_field(obj, key) is not None for key in ("import_declaration_date", "customs_id_date", "customs_id_timely_same_day")):
                    req.append("customs_valid_id_provided")
                req.extend(["reporting_month", "consignment_value_eur", "is_excisable_good", "ioss_supplier_route", "payment_accepted_date"])
                if _get_field(obj, "ioss_supplier_route") == "non_eu_without_intermediary":
                    req.append("agreement_country")
                if _get_field(obj, "customs_valid_id_provided") is True:
                    req.extend(["import_declaration_date", "customs_id_date"])
        elif mode == "capital_goods_art305" and _get_field(obj, "art305_event_kind") == "annual_pro_rata":
            req.append("current_definitive_pro_rata_pct")

    elif engine == "cit_intl_and_pillar2":
        if mode == "pillar2_qdmtt_iir_utpr_l431":
            req.extend(["additional_current_topup_eur", "qdmtt_amount_eur"])
        if mode == "reinvested_profit_art22":
            req.extend(["prior_book_profit_relieved_lei", "prior_exemption_used_lei"])
        if mode == "pillar2_qdmtt_iir_utpr_l431" and _get_field(obj, "qdmtt_safe_harbour") is True:
            try:
                if Decimal(str(_get_field(obj, "additional_current_topup_eur"))) > 0:
                    req.append("uncollected_additional_art33_eur")
            except InvalidOperation:
                pass

    elif engine == "dtt_and_eu_a1":
        if mode == "eu_a1_posting_reg883":
            req.extend(["a1_status", "replacement_status"])
            if _get_field(obj, "replacement_status") == "replacing_incomplete":
                req.append("predecessor_months")
            if _get_field(obj, "a1_status") in ("valid", "withdrawn", "invalidated"):
                req.extend(["a1_issued_by", "a1_valid_from", "a1_valid_to"])
        if mode == "dtt_wht_country_lookup":
            req.append("has_romanian_permanent_establishment")
            if _get_field(obj, "dividend_rate_only") is not True:
                req.extend(["amount_basis", "gross_amount_lei"])
            category = _get_field(obj, "income_category")
            if category == "dividends":
                req.extend(["dividend_distribution_date", "payer_fiscal_year_start", "payer_fiscal_year_end_exclusive", "is_interim_dividend"])
            if _get_field(obj, "beneficiary_kind") == "legal_person":
                if category == "dividends":
                    req.append("eu_parent_sub_claimed")
                if category in ("royalties", "interest"):
                    req.append("eu_interest_royalties_claimed")
            if _get_field(obj, "partner_iso2") == "NL" and _get_field(obj, "has_tax_residency_cert"):
                if category in ("interest", "royalties"):
                    req.append("qualifies_reduced_interest" if category == "interest" else "qualifies_reduced_royalty")
            if any(_get_field(obj, k) is not None for k in ("qualifying_government_agency", "remaining_capital_held_by_resident_nationals")):
                req.append("government_ownership_pct")

    elif engine == "title9_full_exemptions":
        if mode == "building_exemption_art456":
            bg = _get_field(obj, "building_ground")
            if bg in ("disability_severe_50pct", "disability_accentuated_25pct", "war_veteran_domicile"):
                req.extend(["beneficiary_share_pct", "spouse_share_pct"])
                if bg != "war_veteran_domicile":
                    req.extend(["qualifies_condition", "disability_proof"])
                    if _get_field(obj, "disability_proof") == "first_filing":
                        req.extend(["filing_month", "valid_through_month"])
                else:
                    req.append("is_war_veteran_or_eligible_widow")
            elif bg in ("state_or_uat_domain", "religious_worship", "education_or_nursery", "public_health_or_family_med"):
                req.extend(["total_area_sqm", "excluded_economic_area_sqm"])
        elif mode == "land_exemption_art464":
            if _get_field(obj, "land_ground") in (
                "state_or_uat_domain",
                "religious_cult",
                "education_or_nursery",
                "public_healthcare",
            ):
                req.extend(["total_area_sqm", "excluded_economic_area_sqm"])
        elif mode == "special_tax_exemption_art485":
            ground = _get_field(obj, "special_tax_ground")
            if ground in ("domicile_apuseni", "domicile_danube_delta"):
                return ["base_tax_lei", "natural_person", "qualifies_condition"]
            if ground == "public_institution":
                req.extend(["total_area_sqm", "excluded_economic_area_sqm", "education_or_youth_institution"])
        elif mode == "vehicle_exemption_art469":
            if _get_field(obj, "vehicle_ground") == "public_passenger_transport":
                req.extend(["legal_person", "public_transport_tariff"])
            elif _get_field(obj, "vehicle_ground") == "second_hand_dealer_inventory":
                req.extend(["recorded_as_inventory", "no_own_use"])

    elif engine == "cpf_full_procedure":
        if mode == "tax_inspection_art113_133":
            req.extend(["has_secondary_establishments", "is_non_resident", "suspension_days"])
        if mode == "forced_execution_art220_265":
            req.extend(["pending_refund_ge_debt", "suspended_art233_or_235"])
            if _get_field(obj, "mediation_notice_date") and not _get_field(obj, "mediation_ended_date"):
                req.append("mediation_still_open")
                if _get_field(obj, "mediation_still_open") is False:
                    req.append("mediation_ended_date")
        if mode == "fiscal_inactivity_art92" and _get_field(obj, "inactivity_ground") in (
            "no_filing_in_semester", "expired_registered_office_title"
        ) and not _get_field(obj, "notice_comm_date"):
            req.append("notice_communicated")
            if _get_field(obj, "notice_communicated"):
                req.append("notice_comm_date")
        if mode == "payment_rescheduling_esalonare":
            if _get_field(obj, "debt_lines") is None:
                req.append("debt_lei")
            tr = _get_field(obj, "rescheduling_track")
            if tr == "classic_art186":
                req.extend(["guarantee_position", "has_financial_difficulty", "has_suretyship_or_exempt_art193_1"])
                if _get_field(obj, "guarantee_position") != "low_fiscal_risk":
                    req.append("has_repayment_capacity")
            elif tr == "simplified_art209_1":
                req.extend(
                    [
                        "filed_on",
                        "resolution_day",
                        "oldest_overdue_due_day",
                        "certified_undisputed_public_receivables_lei",
                        "excluded_obligations_paid",
                    ]
                )
                if _get_field(obj, "debtor_kind") in ("legal_person", "association"):
                    req.append("incorporated_on")
                if _get_field(obj, "in_insolvency_or_dissolution") is True:
                    req.append("bankruptcy_or_dissolution")

    elif engine == "compliance_efactura_saft_etransport":
        if mode == "ro_efactura_oug120":
            req.extend(["seller_optional_registry", "classified_security_contract", "seller_farmer_art315_1"])
            fine = ("off_system_invoice_total_lei", "constitutes_crime")
            if any(_get_field(obj, name) is not None for name in fine):
                req.extend(fine)
        if mode == "ro_efactura_oug120" and _get_field(obj, "supply_kind") == "intra_eu_goods":
            req.append("buyer_other_eu_vat_id")
        if mode == "saft_d406_opanaf1783" and _get_field(obj, "saft_violation") == "incorrect_or_incomplete":
            req.extend(["corrected_before_next_deadline", "corrected_non_imputable_event"])
        if mode == "saft_d406_opanaf1783" and _get_field(obj, "saft_resumed_on"):
            req.append("saft_suspended_on")
        if mode == "ro_etransport_oug41":
            ok = _get_field(obj, "offense_kind")
            if ok is not None and ok != "none":
                req.extend(["offender_kind", "offense_date", "undeclared_value_lei", "constitutes_crime"])
                if ok == "non_declaration_art9":
                    req.append("finding_after_completion")
                    if _get_field(obj, "finding_after_completion") is True:
                        req.extend(["supporting_documents_in_period", "recorded_in_accounts_after_completion"])
                psd_raw = _get_field(obj, "prior_sanction_dates")
                psd_unstated = psd_raw is None or (
                    isinstance(psd_raw, str) and psd_raw.strip().lower() in ("", "unknown", "null", "none")
                )
                if psd_unstated:
                    req.append("prior_offense_count")
            poc = _get_field(obj, "prior_offense_count")
            poc_int: int | None = None
            if isinstance(poc, int) and not isinstance(poc, bool):
                poc_int = poc
            elif isinstance(poc, str) and poc.strip().isdigit():
                poc_int = int(poc.strip())
            if poc_int is not None and poc_int > 0:
                req.append("prior_sanction_dates")
            if (poc_int is not None and poc_int > 0) or _get_field(obj, "prior_sanction_dates"):
                req.append("prior_offense_dates")

    elif engine == "proc_sanctions":
        if mode == "ro_etva_oug70_2024":
            req.append("uses_cash_vat")
        if mode == "disability_quota_l448_art78":
            req.extend(["personal_assistants", "is_defense_or_security", "is_public_entity"])
        if mode in ("cash_limits_l70_2015", "amef_sanctions_oug28_1999"):
            req.append("constitutes_crime")
        if mode == "cash_limits_l70_2015":
            req.append("split_above_ceiling")
            channel = _get_field(obj, "cash_channel")
            if channel in ("receipt_b2b", "payment_b2b"):
                req.append("is_cash_and_carry")
            if channel == "b2c_trade":
                req.append("instalment_sale")
        if mode == "cpf_compensation_art167":
            req.extend(["entitled_recipient", "prior_retained_lei", "is_protected_transfer_art168_12", "is_income_or_social_diff"])
            if _get_field(obj, "is_protected_transfer_art168_12") is not True:
                try:
                    if Decimal(str(_get_field(obj, "arrears_lei"))) > 0:
                        req.extend(["same_public_authority", "claims_certain_liquid_due"])
                except InvalidOperation:
                    pass
        if mode == "cash_limits_l70_2015" and _get_field(obj, "cash_channel") == "payment_b2b":
            req.extend(["other_payment_totals_lei", "advances_against_payment_cap_lei"])
        if mode == "disability_quota_l448_art78" and _get_field(obj, "disability_option") == "option_b_mixed_protected_units":
            req.extend(["budget_payment_lei", "protected_source_eligible", "protected_purchases_lei"])
        if mode == "og2_early_payment_appeal" and _get_field(obj, "sector") == "general_other":
            req.append("general_og2_applicable")
        if mode == "ro_etva_oug70_2024":
            raw_day = _get_field(obj, "eval_date")
            try:
                day = date.fromisoformat(str(raw_day))
            except ValueError:
                day = None
            if day and date(2024, 8, 1) <= day < date(2026, 1, 1):
                req.extend(["etva_row_excluded", "threshold_modified_by_order"])

    elif engine == "vat_residual_and_eu_sme":
        if mode == "eu_sme_cross_border_art310_2":
            dr = _get_field(obj, "direction")
            if dr == "inbound_to_ro_art310_2":
                req.extend(["prior_ro_lei", "current_ro_lei"])
            elif dr == "outbound_from_ro_art310_1":
                req.extend([
                    "host_currency", "prior_host_turnover", "current_host_turnover", "prior_host_ceiling",
                    "current_host_ceiling", "host_other_conditions_met",
                ])
            req.extend(["other_member_iso2", "supply_date"])
            if _get_field(obj, "has_ex_number") is True:
                req.append("ex_valid_for_host")
                if _get_field(obj, "ex_valid_for_host") is True:
                    req.extend(["host_notification_effective_date", "exemption_ceased"])
        elif mode == "vat_rate_291_live":
            item = _get_field(obj, "rate_item_kind")
            if item in ("food_basic", "food_high_sugar_10g"):
                req.extend(["food_listed_cn", "alcoholic_beverage", "cn2202", "added_sugar", "infant_milk_powder", "food_supplement", "total_sugar_mg_per_100g"])
            elif item == "publication_books":
                req.append("publication_excluded")
            elif item == "catering_restaurant":
                req.extend(["alcoholic_beverage", "cn2202"])
            elif item == "cultural_admission":
                req.append("admission_kind")
            elif item == "district_heat_listed":
                req.append("heat_listed_consumer")

    elif engine == "cit_residual_and_bonus_3pct":
        if mode == "bonification_3pct_oug8_2026" and _get_field(obj, "bonus_payer_kind") == "profit_tax_or_imca":
            req.append("redirected_sponsorship_lei")
        if mode == "art15_nonprofit_cit":
            req.append("special_activity_revenue_lei")
            if _get_field(obj, "special_activity_revenue_lei") not in (0, "0", "0.00", None):
                req.append("special_activity_profit_lei")
        if mode == "art43_corporate_dividend":
            req.append("recipient_is_pension_fund")
            if not _get_field(obj, "paid_date"):
                req.append("dividend_paid")
                if _get_field(obj, "dividend_paid"):
                    req.append("paid_date")
            if not _get_field(obj, "interim_reporting_year"):
                req.append("is_interim_dividend")
                if _get_field(obj, "is_interim_dividend"):
                    req.append("interim_reporting_year")
        if mode in ("art43_corporate_dividend", "art24_parent_sub"):
            try:
                qualifying_share = Decimal(str(_get_field(obj, "holding_pct"))) >= 10
            except InvalidOperation:
                qualifying_share = False
            if mode == "art43_corporate_dividend":
                req.extend(["recipient_listed_form", "payer_listed_form"])
                try:
                    paid = date.fromisoformat(str(_get_field(obj, "paid_date")))
                    approved = date.fromisoformat(str(_get_field(obj, "approved_date")))
                    if paid.year > approved.year:
                        req.append("unchanged_since_close")
                except ValueError:
                    pass
            else:
                req.append("non_genuine_arrangement")
                if qualifying_share and _get_field(obj, "recipient_qualifies") is True and _get_field(obj, "subsidiary_qualifies") is True:
                    req.append("continuous_one_year_holding")

    elif engine == "pit_ssc_residual_and_cei":
        if mode == "income_norm_art69":
            election = _get_field(obj, "real_system_election")
            if election in ("elected", "reversion_requested"):
                req.append("election_year")
            if election == "reversion_requested":
                req.extend(("reversion_year", "timely_reversion_filed"))
        if mode in ("payroll_cadence", "salary_filing"):
            case = _get_field(obj, "payroll_filing_case")
            if mode == "salary_filing" and case:
                if case == "treaty_threshold":
                    req.append("treaty_threshold_month")
                elif case == "quarterly_insurance_event":
                    req.append("insurance_event_month")
                else:
                    req.append("salary_month")
            if case == "microenterprise":
                req.append("filing_average_employees")
            if case == "profit_tax_company":
                # Either limit can rule out quarterly filing. Keep all evidence actually supplied.
                employees = _get_field(obj, "filing_average_employees")
                revenue = _get_field(obj, "filing_revenue_eur")
                try:
                    if employees is None and revenue is not None and Decimal(str(revenue)) > 100000:
                        return [*req, "filing_revenue_eur"]
                    if revenue is None and employees is not None and Decimal(str(employees)) >= 3:
                        return [*req, "filing_average_employees"]
                except InvalidOperation:
                    pass  # The typed field reports invalid numeric input.
                req.extend(["filing_average_employees", "filing_revenue_eur"])
            if case == "foreign_third_party":
                req.append("resident_employer_elects")
            if case == "mission":
                req.append("mission_election_communicated")
        if mode == "form230_redirection_art123_1":
            req.append("duration_years")
            if _get_field(obj, "beneficiary_type") == "private_scholarship":
                req.extend(["also_redirect_remainder_to_ngo", "scholarship_documented_paid_lei"])
        if mode == "cei_account_l202_2026":
            act = _get_field(obj, "cei_action")
            if act == "contribution":
                req.extend(["cei_contributor_role", "has_justifying_document", "monthly_base_salary_lei",
                            "changed_employer_mid_month", "other_33pct_benefits_lei"])
            elif act == "withdrawal":
                req.extend(["is_heir_withdrawal_after_death", "admin_is_ro_or_permanent_establishment"])

    elif engine == "company_payout_comparison":
        if mode == "from_company_budget":
            if _safe_pos_decimal(_get_field(obj, "meal_vouchers_monthly_lei")):
                req.append("working_days_per_month")
            if _safe_pos_decimal(_get_field(obj, "reinvested_profit_lei")):
                req.append("legal_reserve_attributable_lei")
            for suffix in ("revenue_lei", "listed_caen"):
                quarters = [f"micro_2025_q{q}_{suffix}" for q in range(1, 5)]
                if any(_get_field(obj, k) is not None for k in quarters):
                    req.extend(quarters)
    return req
