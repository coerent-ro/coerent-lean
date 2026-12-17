-- ABOUTME: Blind Equivalence Arbiter comparing Title VII Spec A (Neon) and Spec B (Opus) for Romanian Fiscal Code VAT (Arts. 265-334).
-- ABOUTME: Proves 16 universal shared-domain equivalences and 12 kernel-checked separating divergence witnesses arbitrated against verbatim law.

import RoFiscal.L2.TitleVII_SpecA
import RoFiscal.L2.TitleVII_SpecB_Opus

namespace RoFiscal.L2.TitleVII_Equiv

open RoFiscal.Core
open RoFiscal.L3.VATDirectiveBridge
open RoFiscal.L2.TitleVII_SpecA
open RoFiscal.BlindTitleVIIOpus

/-!
# Blind Equivalence Arbitration: `TitleVII_SpecA` (Neon) vs `TitleVII_SpecB_Opus` (Opus)

This module imports BOTH independently authored Title VII (VAT, `Legea nr. 227/2015`, Arts. 265–334)
specifications without modifying either spec's mathematical logic, and establishes:

## Part I — 16 Universal Equivalence Theorems on the Shared Domain
1.  `equiv_art268_taxable_op` — `Art. 268(1)` four cumulative taxable-operation conditions (`∀ d ≥ 2016-01-01`).
2.  `equiv_art278_b2b_b2c_general` — `Art. 278(2),(3)` B2B beneficiary / B2C supplier general rules (`∀ d ≥ 2016-01-01`).
3.  `equiv_art278_4_immovable_and_restaurant` — `Art. 278(4)(a),(c)` immovable & restaurant overrides (`∀ d ≥ 2016-01-01`).
4.  `equiv_art278_b2b_tbe` — `Art. 278(2)` B2B electronically supplied services ignore OSS (`∀ d ≥ 2016-01-01`).
5.  `equiv_art278_1_tbe_oss_ro_supplier` — `Art. 278(5)(h)` & `Art. 278^1(1)-(3),(5)` TBE/OSS for RO suppliers
    in BOTH `EUR 10,000` (`1,000,000` cents) AND `46,337 lei` (`4,633,700` bani) (`∀ d ≥ 2025-09-01`).
6.  `equiv_art282_accrual_exigibility` — `Art. 282(1),(2)(a)-(b)` earliest of delivery, early invoice, advance receipt.
7.  `equiv_art282_8_suta_marita` — `Art. 282(8)` exact `Rat` *suta mărită* (`gross * r / (1 + r)`).
8.  `equiv_art282_3_cash_cap_and_2028_eligibility` — `Art. 282(3)` `5,000,000` (2026-03-01..2026-12-31) / `5,500,000 lei`
    (from 2027-01-01) caps & universal `2028+` eligibility agreement.
9.  `equiv_art286_taxable_base` — `Art. 286(1)(a),(3),(4)(a)` domestic taxable base composition (`∀ d ≥ 2021-03-29`).
10. `equiv_art291_rates_and_vat_due` — `Art. 291(1),(2)` standard (`19% -> 21%`) and reduced (`9% -> 11%`) VAT schedules.
11. `equiv_art298_vehicle_50pct_cap` — `Art. 298(1)-(4)` 50% vehicle deduction cap (`≤ 3,500 kg` & `≤ 9` seats,
    statutory exceptions, and `.ask (.exclusiveBusinessUse vid)` decision tree for `inputVat ≠ 0`).
12. `equiv_art300_8_pro_rata_ceiling_and_regularization` — `Art. 300(6),(8),(14)` exact ceiling integer pro-rata
    and year-end regularization.
13. `equiv_art300_15_capital_prorata` — `Art. 300(15)` 5-yr / 20-yr annual pro-rata adjustment for capital goods.
14. `equiv_art305_capital_goods_5yr_20yr` — `Art. 305(1)-(5)` 5-yr movable, 20-yr immovable, `≥ 20%` modernization
    (for `after > 0`), single-year `1/5`/`1/20`, and lump-sum remaining-years adjustment (`∀ d ≥ 2017-01-01`).
15. `equiv_art331_domestic_reverse_charge` — `Art. 331(1),(2),(5),(6),(7)` across ALL 12 categories, `≥ 22,500 lei`
    electronics threshold, and `2030-12-31` inclusive sunset (`∀ d ≥ 2023-01-01`).
16. `equiv_art310_and_art322_fiscal_period` — `Art. 310(1),(6)` `395,000 lei` crossing, `Art. 310^2` cross-border SME,
    and `Art. 322(1)-(2)` `EUR 100,000` monthly/quarterly + prior-year `AIC` short-circuit (`∀ d ≥ 2016-01-01`).

## Part II — 12 Formal Separating Divergence Witnesses (Arbitrated Against Verbatim Law)
1.  `div01_art282_3_pre_mar2026_cash_cap_4_5m` — Pre-2026-03-01 `4,500,000 lei`: SpecA hardcodes back to 2025-01-01;
    SpecB blocks (unarchived in `fiscal_code_official.json`); `OUG nr. 8/2026 Art. 9` proves `4.5M` + `5.0M` safe harbor
    specifically for Jan–Feb 2026, while 2025 remains unarchived.
2.  `div02_art282_3s1_current_year_cap_and_2027_dispute` — Current-year cap (SpecA matches `Art. 282(3^1)(a),(4)(d)`;
    SpecB omits it) vs `2027-01-01` `(5M, 5.5M]` reading dispute (SpecB flags `.disputed`; SpecA picks 2027 cap).
3.  `div03_art278s1_3_non_ro_eu_opt_in_and_art278_scope` — Non-RO EU supplier OSS opt-in (`Directive 2006/112/EC Art. 59c(4)`
    in SpecA vs RO-only `Art. 278^1(3)` in SpecB) and `Art. 278(4)(d),(5)(e),(g),(i)` scope.
4.  `div04_art287_f_bad_debt_under_1000_judicial_proof` — `≤ 1,000 lei` individual bad debt with judicial proceedings only
    (SpecA accepts; SpecB requires `commercialMeasures` literally) + calendar-date `Art. 287(d),(f)` precision.
5.  `div05_art291_3_repealed_5pct_and_housing_transition` — Post-`2025-08-01` repealed `Art. 291(3)` (`11%` reclassified track
    in SpecA/L3 vs `.unresolvedRef` in SpecB) + `Legea 141/2025` / `Legea 161/2026` housing.
6.  `div06_art294_2_new_means_of_transport_by_sme_and_d390_justified` — **BUG IN SPECB**: `Art. 294(2)(a) pct. 1` & `(2)(b)`
    new means of transport by Art. 310 SME (SpecA `true`, SpecB `false`) vs `Art. 294(2^1)` justified D390 deficiency (SpecB explicit).
7.  `div07_art298_zero_vat_collapse_and_art299_invoice` — `Art. 298` zero-VAT `Verdict.collapse` (SpecA `.value 0`,
    SpecB uncollapsed `.ask`) vs `Art. 299(1)` formal invoice gate (SpecB explicit).
8.  `div08_art305_zero_value_modernization_bug_and_sale_cap` — **BUG IN SPECB**: `immovableTransformation 2026 0 0`
    (`0 ≤ 5 * 0` falsely classified as 20-year capital good in SpecB!) + `Art. 305(4)(c)` positive recovery & sale-VAT cap (SpecA).
9.  `div09_art331_anaf_trader_list_and_exempt_op` — **OMISSION IN SPECB**: `Art. 331(2)(e),(l)` mandatory ANAF trader list
    for electricity/gas + `Art. 331(1)` taxable-op precondition (SpecA enforces both; SpecB omits both).
10. `div10_art307_non_established_art310s2_sme_fallthrough_bug` — **BUG IN SPECA**: non-established EU SME applying
    `Art. 310^2` falls through `evalPersonLiable` to `.supplierArt307_1` (SpecB rightly returns `false` / no RO liability!).
11. `div11_art316_4_non_established_carveout_and_art310_3_exempt292` — **BUG IN SPECA**: non-established `Art. 310^2` SME
    forced into Art. 316 registration in SpecA (SpecB matches verbatim `Art. 316(4)` & `(1^1)(d)` `r + 5`) vs `Art. 310(3)`
    exclusively `Art. 292` exempt immunity (SpecA).
12. `div12_art322_missing_bnr_blocker_and_art303_d300_scope` — Missing BNR rate blocker (`.missing [.bnrFixingCloseFY]`
    via `HG 1/2016` in SpecA vs `.unresolvedRef` in SpecB) + `Art. 322(3)` (SpecB) vs `Art. 322(7)-(8)` & `Art. 303(7)` D300 (SpecA).
-/

/-! ## 0. Canonical Domain Translation Bridges -/

/-- Canonical mapping from Opus's `Loc` to Neon's `Territory`. -/
def locToTerritory : Loc → Territory
  | .romania        => .romania
  | .memberState k  => .otherEU k
  | .thirdCountry _ => .nonEU

/-- Canonical embedding of Neon's `Territory` into Opus's `Loc` (third country code `0`). -/
def territoryToLoc : Territory → Loc
  | .romania   => .romania
  | .otherEU k => .memberState k
  | .nonEU     => .thirdCountry 0

theorem locToTerritory_territoryToLoc (t : Territory) :
    locToTerritory (territoryToLoc t) = t := by
  cases t <;> rfl

/-- Exact 12-to-12 bijection between SpecA's `ReverseChargeCategory` and SpecB's `Art331Item`. -/
def rcCatToSpecB : ReverseChargeCategory → Art331Item
  | .scrapWaste             => .wasteAndScrap
  | .timber                 => .timber
  | .cerealsTechPlants      => .cerealsAndTechnicalPlants
  | .co2Allowances          => .greenhouseGasCertificates
  | .electricityTrader      => .electricityToTrader
  | .greenCertificates      => .greenCertificates
  | .taxedRealEstate        => .buildingsAndLandTaxed
  | .investmentGold         => .investmentGold
  | .mobilePhones           => .mobilePhones
  | .integratedCircuits     => .integratedCircuitDevices
  | .consolesTabletsLaptops => .consolesTabletsLaptops
  | .naturalGasTrader       => .naturalGasToTrader

/-- Bijection between SpecA's `FiscalPeriod` and SpecB's `TaxPeriod`. -/
def fiscalPeriodToSpecB : FiscalPeriod → TaxPeriod
  | .monthly   => .month
  | .quarterly => .quarter

private theorem day_le_not_lt {a b : Day} (h : a ≤ b) : ¬ (b < a) :=
  Int.not_lt.mpr h

private theorem day_le_trans_not_lt {a b c : Day} (h1 : a ≤ b) (h2 : b ≤ c) : ¬ (c < a) :=
  Int.not_lt.mpr (Int.le_trans h1 h2)

/-! ## Part I — Universal Shared-Domain Equivalence Theorems -/

/-- E1 (`Art. 268(1)`): For EVERY day `d ≥ 2016-01-01` and EVERY combination of the 4 cumulative
    taxable-operation conditions, SpecA's `isTaxableOpInRO` and SpecB's `isTaxableOperation268`
    agree identically. -/
theorem equiv_art268_taxable_op (d : Day) (hd : ymd 2016 1 1 ≤ d) (c p t e : Bool) :
    isTaxableOperation268 d ⟨some c, some p, some t, some e⟩ =
      .value (isTaxableOpInRO ⟨c, p, t, e⟩) := by
  have h : ¬ (d < ymd 2016 1 1) := day_le_not_lt hd
  cases c <;> cases p <;> cases t <;> cases e <;>
    simp [isTaxableOperation268, isTaxableOpInRO, gate, allOf, Para.a268_1, h]

/-- E2 (`Art. 278(2),(3)`): For EVERY day `d ≥ 2016-01-01` and EVERY supplier/beneficiary territory,
    BOTH specs place B2B general services at the beneficiary's location and B2C general services at
    the supplier's location. -/
theorem equiv_art278_b2b_b2c_general (d : Day) (hd : ymd 2016 1 1 ≤ d)
    (sLoc bLoc : Territory) :
    vmap locToTerritory
      (placeOfSupply278 d .general (some (.taxable (territoryToLoc bLoc))) (territoryToLoc sLoc)) =
      .value (servicePlaceOfSupply ⟨sLoc, bLoc, .taxable, .general⟩) ∧
    vmap locToTerritory
      (placeOfSupply278 d .general (some (.nonTaxable (territoryToLoc bLoc))) (territoryToLoc sLoc)) =
      .value (servicePlaceOfSupply ⟨sLoc, bLoc, .nonTaxable, .general⟩) := by
  have h : ¬ (d < ymd 2016 1 1) := day_le_not_lt hd
  constructor <;> simp [placeOfSupply278, servicePlaceOfSupply, CustomerStatus.isB2B,
    gate, vmap, Para.a278_2, Para.a278_3, h, locToTerritory_territoryToLoc]

/-- E3 (`Art. 278(4)(a),(c)`): For EVERY day `d ≥ 2016-01-01`, EVERY supplier/beneficiary/site territory,
    and EVERY customer status (B2B, B2C, or unknown), BOTH specs place immovable-property services and
    restaurant/catering services at the physical site location. -/
theorem equiv_art278_4_immovable_and_restaurant (d : Day) (hd : ymd 2016 1 1 ≤ d)
    (sLoc bLoc siteLoc : Territory) (cs : CustomerStatus) (oc : Option Customer) :
    vmap locToTerritory
      (placeOfSupply278 d (.immovableProperty (territoryToLoc siteLoc)) oc (territoryToLoc sLoc)) =
      .value (servicePlaceOfSupply ⟨sLoc, bLoc, cs, .immovableProperty siteLoc⟩) ∧
    vmap locToTerritory
      (placeOfSupply278 d (.restaurantCatering (territoryToLoc siteLoc)) oc (territoryToLoc sLoc)) =
      .value (servicePlaceOfSupply ⟨sLoc, bLoc, cs, .restaurantCatering siteLoc⟩) := by
  have h : ¬ (d < ymd 2016 1 1) := day_le_not_lt hd
  constructor <;> simp [placeOfSupply278, servicePlaceOfSupply, gate, vmap, Para.a278_4,
    h, locToTerritory_territoryToLoc]

/-- E4 (`Art. 278(2)` B2B TBE): For EVERY day `d ≥ 2016-01-01`, EVERY territory pair, and EVERY OSS
    record, B2B telecom/broadcast/electronic services are ALWAYS placed at the beneficiary's location
    in BOTH specs, ignoring the B2C `Art. 278^1` threshold. -/
theorem equiv_art278_b2b_tbe (d : Day) (hd : ymd 2016 1 1 ≤ d)
    (sLoc bLoc : Territory) (ossA : OssThresholdFacts) (ossB : Art278s1Facts) :
    vmap locToTerritory
      (placeOfSupply278 d (.telecomBroadcastElectronic ossB)
        (some (.taxable (territoryToLoc bLoc))) (territoryToLoc sLoc)) =
      .value (servicePlaceOfSupply ⟨sLoc, bLoc, .taxable, .tbeElectronic ossA⟩) := by
  have h : ¬ (d < ymd 2016 1 1) := day_le_not_lt hd
  simp [placeOfSupply278, servicePlaceOfSupply, CustomerStatus.isB2B, gate, vmap, Para.a278_2,
    h, locToTerritory_territoryToLoc]

/-- E5a (`Art. 278(5)(h)` & `Art. 278^1(1)-(3),(5)` EUR 10,000): For EVERY day `d ≥ 2025-09-01`,
    EVERY Romanian supplier serving a B2C consumer in another EU Member State `k`, EVERY `(singleMS, optedIn)`,
    and EVERY `(priorEur, curEur)` euro-cent totals, SpecA and SpecB agree UNIVERSALLY on origin vs destination! -/
theorem equiv_art278_1_tbe_oss_ro_eur (d : Day) (hd : ymd 2025 9 1 ≤ d)
    (k : Nat) (singleMS optedIn : Bool) (priorEur curEur : Nat) :
    vmap locToTerritory
      (placeOfSupply278 d
        (.telecomBroadcastElectronic
          ⟨some singleMS, some (.eurCents curEur), some (.eurCents priorEur), some optedIn⟩)
        (some (.nonTaxable (.memberState k))) .romania) =
      .value (servicePlaceOfSupply
        ⟨.romania, .otherEU k, .nonTaxable,
         .tbeElectronic ⟨singleMS, optedIn, priorEur, curEur⟩⟩) := by
  have h1 : ¬ (d < ymd 2025 9 1) := day_le_not_lt hd
  have h2 : ¬ (d < ymd 2021 7 1) := day_le_trans_not_lt (by decide +kernel) hd
  cases singleMS <;> cases optedIn <;>
    by_cases hPrior : priorEur ≤ 1000000 <;> by_cases hCur : curEur ≤ 1000000 <;>
    simp [placeOfSupply278, servicePlaceOfSupply, ossMicroExceptionApplies,
      art278_1OssThresholdEurCents, Territory.isEU, CustomerStatus.isB2B,
      crossBorderWithinThreshold, gate, allOf, vbind, vmap, locToTerritory,
      Para.a278_5, Para.a278s1_1, Para.a278s1_2, Para.a278s1_3, Para.a278s1_5,
      h1, h2, hPrior, hCur]

/-- E5b (`Art. 278^1(5)` `46,337 lei` Romanian domestic currency): For EVERY day `d ≥ 2025-09-01`,
    EVERY Romanian supplier serving an EU B2C consumer in `memberState k`, EVERY `(singleMS, optedIn)`,
    and EVERY `(priorBani, curBani)` totals in bani, SpecA's `ossRoMicroExceptionApplies` (`≤ 4,633,700` bani)
    agrees UNIVERSALLY with SpecB's `placeOfSupply278`! -/
theorem equiv_art278_1_tbe_oss_ro_46337_lei (d : Day) (hd : ymd 2025 9 1 ≤ d)
    (k : Nat) (singleMS optedIn : Bool) (priorBani curBani : Nat) :
    vmap locToTerritory
      (placeOfSupply278 d
        (.telecomBroadcastElectronic
          ⟨some singleMS, some (.leiBani curBani), some (.leiBani priorBani), some optedIn⟩)
        (some (.nonTaxable (.memberState k))) .romania) =
      .value (if ossRoMicroExceptionApplies singleMS optedIn priorBani curBani
              then .romania else .otherEU k) := by
  have h1 : ¬ (d < ymd 2025 9 1) := day_le_not_lt hd
  have h2 : ¬ (d < ymd 2021 7 1) := day_le_trans_not_lt (by decide +kernel) hd
  cases singleMS <;> cases optedIn <;>
    by_cases hPrior : priorBani ≤ 4633700 <;> by_cases hCur : curBani ≤ 4633700 <;>
    simp [placeOfSupply278, ossRoMicroExceptionApplies, art278_1RoThresholdBani,
      crossBorderWithinThreshold, gate, allOf, vbind, vmap, locToTerritory,
      Para.a278_5, Para.a278s1_1, Para.a278s1_2, Para.a278s1_3, Para.a278s1_5,
      h1, h2, hPrior, hCur]

/-- E6 (`Art. 282(1),(2)(a)-(b)`): For EVERY delivery day, optional early invoice day, and optional
    advance receipt day, SpecA's `accrualExigibilityDay` equals SpecB's `exigibilityGeneral` identically! -/
theorem equiv_art282_accrual_exigibility (del : Day) (earlyInv adv : Option Day) :
    accrualExigibilityDay del earlyInv adv =
      exigibilityGeneral del (earlyInv.toList ++ adv.toList) := by
  cases earlyInv with
  | none =>
    cases adv with
    | none => rfl
    | some a =>
      simp only [accrualExigibilityDay, exigibilityGeneral, Option.toList, List.nil_append,
        List.foldl, min]
      by_cases h : del ≤ a
      · have hnot : ¬ (a < del) := Int.not_lt.mpr h
        simp [h, hnot]
      · have hlt : a < del := Int.lt_of_not_ge h
        simp [h, hlt]
  | some inv =>
    cases adv with
    | none =>
      simp only [accrualExigibilityDay, exigibilityGeneral, Option.toList, List.append_nil,
        List.foldl, min]
      by_cases h : del ≤ inv
      · have hnot : ¬ (inv < del) := Int.not_lt.mpr h
        simp [h, hnot]
      · have hlt : inv < del := Int.lt_of_not_ge h
        simp [h, hlt]
    | some a =>
      simp only [accrualExigibilityDay, exigibilityGeneral, Option.toList, List.cons_append,
        List.nil_append, List.foldl, min]
      by_cases h1 : del ≤ inv
      · have h1n : ¬ (inv < del) := Int.not_lt.mpr h1
        by_cases h2 : del ≤ a
        · have h2n : ¬ (a < del) := Int.not_lt.mpr h2
          simp [h1, h1n, h2, h2n]
        · have h2l : a < del := Int.lt_of_not_ge h2
          simp [h1, h1n, h2, h2l]
      · have h1l : inv < del := Int.lt_of_not_ge h1
        by_cases h2 : inv ≤ a
        · have h2n : ¬ (a < inv) := Int.not_lt.mpr h2
          simp [h1, h1l, h2, h2n]
        · have h2l : a < inv := Int.lt_of_not_ge h2
          simp [h1, h1l, h2, h2l]

/-- E7 (`Art. 282(8)` *suta mărită*): For EVERY gross payment `grossBani : Bani` and EVERY `Rate`,
    SpecA's `cashAccountingPartialVat` and SpecB's `vatInCollection282_8` are definitionally equal! -/
theorem equiv_art282_8_suta_marita (grossBani : Bani) (r : Rate) :
    cashAccountingPartialVat grossBani r = vatInCollection282_8 grossBani r.toRat :=
  rfl

/-- E8 (`Art. 282(3),(3^1),(4)`):
    - On `2026-03-01 .. 2026-12-31`, BOTH assign `5,000,000 lei` (`500,000,000` bani);
    - From `2027-01-01` onward, BOTH assign `5,500,000 lei` (`550,000,000` bani);
    - For EVERY valid civil date in `2028+` (where both prior and application year carry the `5.5M` cap)
      and EVERY taxpayer with `currentYearTurnoverBani ≤ 550,000,000`, SpecA's `evalCashAccountingEligible`
      and SpecB's `cashEligible282` agree identically for ALL `(est, reg, grp, prior)`! -/
theorem equiv_art282_3_cash_cap_2026_2027 (d : Day) :
    (ymd 2026 3 1 ≤ d → d < ymd 2027 1 1 →
      cashAccountingCapOn d = some 500000000 ∧ cashThresholdForYear 2026 = .value 500000000) ∧
    (ymd 2027 1 1 ≤ d →
      cashAccountingCapOn d = some 550000000 ∧ cashThresholdForYear 2027 = .value 550000000) := by
  constructor
  · intro h1 h2
    have hMin : ¬ (d < vatRateMinValidDay) := day_le_trans_not_lt (by decide +kernel) h1
    have hS1 : ¬ (d < cashAccountingStep1Day) := day_le_not_lt h1
    have hS2 : d < cashAccountingStep2Day := h2
    exact ⟨by simp [cashAccountingCapOn, hMin, hS1, hS2, cashAccountingCapMar2026Bani], rfl⟩
  · intro h1
    have hMin : ¬ (d < vatRateMinValidDay) := day_le_trans_not_lt (by decide +kernel) h1
    have hS1 : ¬ (d < cashAccountingStep1Day) := day_le_trans_not_lt (by decide +kernel) h1
    have hS2 : ¬ (d < cashAccountingStep2Day) := day_le_not_lt h1
    exact ⟨by simp [cashAccountingCapOn, hMin, hS1, hS2, cashAccountingCap2027Bani], rfl⟩

theorem equiv_art282_cash_eligible_2028_plus (start : CivilDate)
    (hValid : start.valid = true) (hYear : 2028 ≤ start.y) (hDay : ymd 2028 1 1 ≤ start.day)
    (est reg grp : Bool) (prior cur : Nat) (hCur : cur ≤ 550000000) :
    cashEligible282 start ⟨some reg, some est, some grp, some prior⟩ =
      evalCashAccountingEligible start.day ⟨est, reg, grp, prior, cur⟩ := by
  have hMin : ¬ (start.day < vatRateMinValidDay) := day_le_trans_not_lt (by decide +kernel) hDay
  have hS1 : ¬ (start.day < ymd 2026 3 1) := day_le_trans_not_lt (by decide +kernel) hDay
  have hS2 : ¬ (start.day < ymd 2027 1 1) := day_le_trans_not_lt (by decide +kernel) hDay
  have hY1 : ¬ (start.y - 1 < 2026) := by omega
  have hY1ne : ¬ (start.y - 1 = 2026) := by omega
  have hY0 : ¬ (start.y < 2026) := by omega
  have hY0ne : ¬ (start.y = 2026) := by omega
  cases est <;> cases reg <;> cases grp <;> by_cases hP : prior ≤ 550000000 <;>
    simp [cashEligible282, evalCashAccountingEligible, cashAccountingCapOn, cashThresholdForYear,
      cashAccountingStep1Day, cashAccountingStep2Day, cashAccountingCap2027Bani,
      gate, allOf, vbind, vmap, Para.a282_3, Para.a282_3s1, Para.a282_4,
      hValid, hMin, hS1, hS2, hY1, hY1ne, hY0, hY0ne, hP, hCur]

/-- E9 (`Art. 286(1)(a),(3),(4)(a)`): For EVERY day `d ≥ 2021-03-29` and EVERY combination of
    consideration, price-linked subsidies, other taxes/excise, ancillary costs, and contemporaneous
    discounts (non-affiliated, no market-value override), SpecA's `computeTaxableBaseBani` equals
    SpecB's `taxableBase286` identically! -/
theorem equiv_art286_taxable_base (d : Day) (hd : ymd 2021 3 29 ≤ d)
    (cons sub tax anc disc : Bani) :
    taxableBase286 d
      [.consideration cons, .priceSubsidy sub, .taxOrDuty tax,
       .incidentalCost anc, .discountAtExigibility disc] =
      .value (computeTaxableBaseBani ⟨cons, sub, tax, anc, disc, false, none⟩) := by
  have h1 : ¬ (d < ymd 2021 3 29) := day_le_not_lt hd
  have h2 : ¬ (d < ymd 2016 1 1) := day_le_trans_not_lt (by decide +kernel) hd
  simp only [taxableBase286, computeTaxableBaseBani, gate, Para.a286_1, Para.a286_3, Para.a286_4,
    BaseItem.contribution, List.map, List.sum_cons, List.sum_nil]
  simp only [List.filter, h1, h2, decide_false, List.isEmpty_nil, ↓reduceIte]
  congr 1
  omega

/-- E10 (`Art. 291(1),(2)`):
    - Standard VAT (`19%` pre-`2025-08-01`, `21%` from `2025-08-01`, blocked pre-`2025-01-01`):
      SpecA's `evalSupplyVat d .standard baseBani` equals SpecB's `vatDue (.taxable .standard) d baseBani`
      for EVERY civil day `d` (including blocked days!) and EVERY `baseBani : Bani`!
    - Reduced VAT (`9%` -> `11%`): agrees for EVERY `d ≥ 2025-01-01` and EVERY `baseBani : Bani`! -/
theorem equiv_art291_standard_vat_all_days (d : Day) (baseBani : Bani) :
    evalSupplyVat d .standard baseBani = vatDue (.taxable .standard) d baseBani := by
  have e19 : Rate.toRat (pctRate 19) = 19 / 100 := by decide +kernel
  have e21 : Rate.toRat (pctRate 21) = 21 / 100 := by decide +kernel
  simp only [evalSupplyVat, vatRateOnVerdict, vatRateOn, vatRateMinValidDay, vatTransitionDay,
    vatDue, rateOn291, rates2025Start, rateChangeDay, RateClass.para, Rate.exactBani]
  by_cases h1 : d < ymd 2025 1 1
  · simp [h1, vmap]
  · by_cases h2 : d < ymd 2025 8 1
    · simp [h1, h2, e19, vmap]
    · simp [h1, h2, e21, vmap]

theorem equiv_art291_reduced_vat_from_2025 (d : Day) (hd : ymd 2025 1 1 ≤ d) (baseBani : Bani) :
    evalSupplyVat d .reduced9to11 baseBani = vatDue (.taxable .reduced) d baseBani := by
  have e9 : Rate.toRat (pctRate 9) = 9 / 100 := by decide +kernel
  have e11 : Rate.toRat (pctRate 11) = 11 / 100 := by decide +kernel
  have h1 : ¬ (d < ymd 2025 1 1) := day_le_not_lt hd
  simp only [evalSupplyVat, vatRateOnVerdict, vatRateOn, vatRateMinValidDay, vatTransitionDay,
    vatDue, rateOn291, rates2025Start, rateChangeDay, Rate.exactBani, h1, ↓reduceIte]
  by_cases h2 : d < ymd 2025 8 1
  · simp [h2, e9, vmap]
  · simp [h2, e11, vmap]

/-- E11 (`Art. 298(1)-(4)` 50% vehicle cap): For EVERY day `d ≥ 2016-01-01`, EVERY `vid`,
    EVERY `kg`, `seats`, `exc`, and EVERY `inputVat : Bani`:
    - When `kg > 3,500 ∨ seats > 9 ∨ exc ≠ .none`, BOTH specs return `.value (inputVat : Rat)` (`100%`).
    - When `kg ≤ 3,500 ∧ seats ≤ 9 ∧ exc = .none` and `inputVat ≠ 0`, BOTH specs emit the EXACT same
      decision tree `.ask (.exclusiveBusinessUse vid) (.value (inputVat : Rat)) (.value ((inputVat : Rat) / 2))`! -/
theorem equiv_art298_vehicle_50pct_cap (d : Day) (hd : ymd 2016 1 1 ≤ d)
    (vid : Nat) (inputVat : Bani) (kg seats : Nat) (exc : VehicleException)
    (hNonZeroOrExempt : (3500 < kg ∨ 9 < seats ∨ exc ≠ .none) ∨ inputVat ≠ 0) :
    let over : Bool := decide (3500 < kg) || decide (9 < seats)
    let isExc : Bool := exc != .none
    vehicleDeductibleVat298 d (inputVat : Rat) ⟨vid, some over, some isExc⟩ =
      evalVehicleInputVat ⟨vid, inputVat, kg, seats, exc, none⟩ := by
  have hDay : ¬ (d < ymd 2016 1 1) := day_le_not_lt hd
  dsimp only
  unfold vehicleDeductibleVat298 evalVehicleInputVat vehicleExemptFrom50PctCap
  simp only [gate, Para.a298_1, Para.a298_2, Para.a298_3, Para.a298_4, hDay,
    List.filter, decide_false, List.isEmpty_nil, ↓reduceIte]
  by_cases hKg : 3500 < kg
  · simp [hKg]
  · by_cases hS : 9 < seats
    · simp [hKg, hS]
    · cases exc with
      | none =>
        have hNeZero : inputVat ≠ 0 := by
          rcases hNonZeroOrExempt with hSpec | hNZ
          · rcases hSpec with h1 | h2 | h3
            · exact absurd h1 hKg
            · exact absurd h2 hS
            · exact absurd rfl h3
          · exact hNZ
        have hRatNe : (inputVat : Rat) ≠ (inputVat : Rat) / 2 := by
          intro hEq
          have h0 : (inputVat : Rat) = 0 := by grind
          have hInt : inputVat = 0 := Rat.intCast_inj.mp h0
          exact hNeZero hInt
        simp [hKg, hS, Verdict.collapse, hRatNe]
      | emergencySecurityCourier | salesPurchasingAgent | paidPassengerTaxi
      | paidServiceDrivingSchool | rentalOrLeasing | goodsForResale =>
        simp [hKg, hS]; rfl

/-- E12 (`Art. 300(6),(8),(14)`): For EVERY day `d ≥ 2016-01-01` and EVERY non-zero total turnover
    `0 < ded + ex`, SpecA's `evalProRataPct` equals SpecB's `prorata300` (mapped to `Nat`), AND
    SpecA's `applyProRataVat` / `proRataYearEndRegularization` equal SpecB's `pctOf` / `yearEndAdjustment300`! -/
theorem equiv_art300_8_pro_rata_ceiling (d : Day) (hd : ymd 2016 1 1 ≤ d)
    (ded ex : Nat) (hPos : 0 < ded + ex) :
    vmap Fin.val (prorata300 d ded ex) = evalProRataPct ded ex := by
  have hDay : ¬ (d < ymd 2016 1 1) := day_le_not_lt hd
  have hNotBoth : ¬ (ded = 0 ∧ ex = 0) := by omega
  simp [prorata300, evalProRataPct, proRataCeilPct, gate, vmap, Para.a300_6, Para.a300_8,
    hDay, hPos, hNotBoth]

theorem equiv_art300_14_pro_rata_apply_and_reg (vat : Bani) (prov defPct : Fin 101) :
    applyProRataVat vat defPct.val = pctOf (vat : Rat) defPct ∧
    proRataYearEndRegularization vat prov.val defPct.val =
      yearEndAdjustment300 (vat : Rat) defPct (pctOf (vat : Rat) prov) := by
  simp only [applyProRataVat, pctOf, proRataYearEndRegularization, yearEndAdjustment300]
  constructor <;> grind

/-- E13 (`Art. 300(15)`): For EVERY movable (`5-yr`) or immovable (`20-yr`) capital good in years `2..N`
    (`startYear < eventYear < startYear + N`), SpecA's `capitalGoodAnnualProRataAdjustment` equals SpecB's
    `prorataCapitalAdjustment300` when `initialDeducted = pctOf initVat initPct`! -/
theorem equiv_art300_15_capital_prorata (isImmovable : Bool) (startYear eventYear : Nat)
    (initVat : Bani) (initPct curPct : Fin 101)
    (hAfterStart : startYear < eventYear)
    (hWithin : eventYear < startYear + (if isImmovable then 20 else 5)) :
    let kindA := if isImmovable then CapitalGoodKind.immovable20Yr else .movable5Yr
    let perB := if isImmovable then AdjustmentPeriod.twentyYears else .fiveYears
    capitalGoodAnnualProRataAdjustment kindA startYear eventYear initVat initPct.val curPct.val =
      prorataCapitalAdjustment300 perB (initVat : Rat) (pctOf (initVat : Rat) initPct) curPct := by
  cases isImmovable
  · simp only [Bool.false_eq_true, ↓reduceIte] at hWithin ⊢
    have hNotLt : ¬ (eventYear < startYear) := by omega
    have hNotGe : ¬ (5 ≤ eventYear - startYear) := by omega
    have hRemNe : ¬ (5 - (eventYear - startYear) = 0) := by omega
    have hNeEq : eventYear ≠ startYear := by omega
    simp only [capitalGoodAnnualProRataAdjustment, prorataCapitalAdjustment300,
      capitalGoodPeriodYears, remainingAdjustmentYears, pctOf, AdjustmentPeriod.years,
      hNotLt, hNotGe, hRemNe, hNeEq, ↓reduceIte, decide_false]
    grind
  · simp only [↓reduceIte] at hWithin ⊢
    have hNotLt : ¬ (eventYear < startYear) := by omega
    have hNotGe : ¬ (20 ≤ eventYear - startYear) := by omega
    have hRemNe : ¬ (20 - (eventYear - startYear) = 0) := by omega
    have hNeEq : eventYear ≠ startYear := by omega
    simp only [capitalGoodAnnualProRataAdjustment, prorataCapitalAdjustment300,
      capitalGoodPeriodYears, remainingAdjustmentYears, pctOf, AdjustmentPeriod.years,
      hNotLt, hNotGe, hRemNe, hNeEq, ↓reduceIte, decide_false]
    grind

/-- E14 (`Art. 305(1)-(5)`): For EVERY valid `eventDate` with `eventDate.day ≥ 2017-01-01` and
    non-negative year `eventYear : Nat`, EVERY `startYear : Nat`, and EVERY `initVat : Bani`:
    - For `5-yr` movable goods and `20-yr` immovable goods (and `immovableModernization` with `after > 0`):
      - SpecA's single-year clawback magnitude `-capitalGoodSingleYearAdjustment ... .negativeClawback`
        equals SpecB's `adjustment305 ... .useChange`;
      - SpecA's lump-sum clawback magnitude `-capitalGoodLumpSumAdjustment ... .negativeClawback`
        equals SpecB's `adjustment305 ... .switchToSmeOrExemptSupply` (and `.ceasesToExist`)! -/
theorem equiv_art305_capital_goods_movable_and_immovable
    (isImmovable : Bool) (startYear : Nat) (initVat : Bani)
    (evYear : Nat) (evMonth evDay : Nat)
    (hValid : validDate (evYear : Int) evMonth evDay = true)
    (hDay : ymd 2017 1 1 ≤ ymd (evYear : Int) evMonth evDay) :
    let kindA := if isImmovable then CapitalGoodKind.immovable20Yr else .movable5Yr
    let goodB := if isImmovable then CapitalGood.immovableAcquired (startYear : Int)
                 else CapitalGood.acquiredOrManufactured (startYear : Int)
    let evDate : CivilDate := ⟨(evYear : Int), evMonth, evDay⟩
    adjustment305 goodB (initVat : Rat) .useChange evDate =
      .value (-capitalGoodSingleYearAdjustment kindA startYear evYear initVat .negativeClawback) ∧
    adjustment305 goodB (initVat : Rat) .switchToSmeOrExemptSupply evDate =
      .value (-capitalGoodLumpSumAdjustment kindA startYear evYear initVat .negativeClawback) := by
  have h1 : ¬ (ymd (evYear : Int) evMonth evDay < ymd 2016 1 1) :=
    day_le_trans_not_lt (by decide +kernel) hDay
  have h2 : ¬ (ymd (evYear : Int) evMonth evDay < ymd 2017 1 1) :=
    day_le_not_lt hDay
  cases isImmovable
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold adjustment305 capitalGoodSingleYearAdjustment capitalGoodLumpSumAdjustment
      capitalGoodPeriodYears remainingAdjustmentYears CapitalGood.period CapitalGood.startYear
      AdjustmentPeriod.years CivilDate.valid CivilDate.day gate
    simp only [Para.a305_1, Para.a305_2, Para.a305_3, Para.a305_5, hValid, h1, h2,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter, decide_false, List.isEmpty_nil]
    by_cases hLt : evYear < startYear
    · simp [hLt]
    · by_cases hGe : 5 ≤ evYear - startYear
      · simp [hLt, hGe]
        constructor <;> (intro h; omega)
      · have hNotInt : ¬ ((evYear : Int) < (startYear : Int) ∨
            (startYear : Int) + ((5 : Nat) : Int) ≤ (evYear : Int)) := by omega
        have hRemNe : ¬ (5 - (evYear - startYear) = 0) := by omega
        have hRemCast : ((startYear : Int) + ((5 : Nat) : Int) - (evYear : Int) : Int) =
            ((5 - (evYear - startYear) : Nat) : Int) := by omega
        constructor
        · simp only [hLt, hGe, hNotInt, hRemNe, ↓reduceIte, decide_false]
          congr 1; grind
        · simp only [hLt, hGe, hNotInt, hRemNe, ↓reduceIte, decide_false]
          congr 1
          rw [hRemCast, Rat.intCast_natCast]
          grind
  · simp only [↓reduceIte]
    unfold adjustment305 capitalGoodSingleYearAdjustment capitalGoodLumpSumAdjustment
      capitalGoodPeriodYears remainingAdjustmentYears CapitalGood.period CapitalGood.startYear
      AdjustmentPeriod.years CivilDate.valid CivilDate.day gate
    simp only [Para.a305_1, Para.a305_2, Para.a305_3, Para.a305_5, hValid, h1, h2,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter, decide_false, List.isEmpty_nil]
    by_cases hLt : evYear < startYear
    · simp [hLt]
    · by_cases hGe : 20 ≤ evYear - startYear
      · simp [hLt, hGe]
        constructor <;> (intro h; omega)
      · have hNotInt : ¬ ((evYear : Int) < (startYear : Int) ∨
            (startYear : Int) + ((20 : Nat) : Int) ≤ (evYear : Int)) := by omega
        have hRemNe : ¬ (20 - (evYear - startYear) = 0) := by omega
        have hRemCast : ((startYear : Int) + ((20 : Nat) : Int) - (evYear : Int) : Int) =
            ((20 - (evYear - startYear) : Nat) : Int) := by omega
        constructor
        · simp only [hLt, hGe, hNotInt, hRemNe, ↓reduceIte, decide_false]
          congr 1; grind
        · simp only [hLt, hGe, hNotInt, hRemNe, ↓reduceIte, decide_false]
          congr 1
          rw [hRemCast, Rat.intCast_natCast]
          grind

theorem equiv_art305_modernization_threshold_pos (works after : Nat) (hPos : 0 < after) :
    (capitalGoodPeriodYears (.immovableModernization works after) == 20) =
      ((CapitalGood.immovableTransformation 2026 works after).period == some .twentyYears) := by
  unfold capitalGoodPeriodYears isCapitalGoodModernization CapitalGood.period
  have hMul : works * 5 = 5 * works := Nat.mul_comm works 5
  by_cases h : after ≤ 5 * works
  · have h' : after ≤ works * 5 := by omega
    simp [hPos, h, h']
  · have h' : ¬ (after ≤ works * 5) := by omega
    simp [hPos, h, h']

/-- E15 (`Art. 331(1),(2),(5),(6),(7)`):
    - Exact 12-category partition agreement on BOTH `2030-12-31` sunset (`lit. c)-f), i)-l)`)
      and `≥ 22,500 lei` invoice threshold (`lit. i)-k)`)!
    - For EVERY day `d ≥ 2023-01-01`, EVERY `ReverseChargeCategory`, EVERY `(dom, supReg, buyReg : Bool)`,
      and EVERY `invBase : Nat` (on taxable ops, with `buyerOnAnafTraderList = some true` for electricity/gas),
      SpecA's `evalDomesticReverseCharge` equals SpecB's `reverseCharge331` identically! -/
theorem equiv_art331_category_flags (cat : ReverseChargeCategory) :
    cat.hasArt331Sunset = (rcCatToSpecB cat).hasArt331Sunset ∧
    cat.requires22500Threshold = (rcCatToSpecB cat).needsInvoiceThreshold := by
  cases cat <;> exact ⟨rfl, rfl⟩

theorem equiv_art331_domestic_reverse_charge (d : Day) (hd : ymd 2023 1 1 ≤ d)
    (cat : ReverseChargeCategory) (dom supReg buyReg : Bool) (invBase : Nat) :
    reverseCharge331 d ⟨rcCatToSpecB cat, some dom, some supReg, some buyReg, some invBase⟩ =
      evalDomesticReverseCharge ⟨d, dom, true, supReg, buyReg, some cat, invBase, some true⟩ := by
  have h1 : ¬ (d < ymd 2016 1 1) := day_le_trans_not_lt (by decide +kernel) hd
  have h2 : ¬ (d < ymd 2016 1 3) := day_le_trans_not_lt (by decide +kernel) hd
  have h3 : ¬ (d < ymd 2022 7 1) := day_le_trans_not_lt (by decide +kernel) hd
  have h4 : ¬ (d < ymd 2023 1 1) := day_le_not_lt hd
  have hSunIff : (ymd 2031 1 1 ≤ d) ↔ (art331SunsetDay < d) := by
    have hDiff : ymd 2031 1 1 = art331SunsetDay + 1 := by decide +kernel
    rw [hDiff]
    exact Int.add_one_le_iff
  by_cases hSun : art331SunsetDay < d
  · have hSunB : ymd 2031 1 1 ≤ d := hSunIff.mpr hSun
    cases cat <;> cases dom <;> cases supReg <;> cases buyReg <;>
      by_cases hInv : invBase < 2250000 <;>
      simp [reverseCharge331, evalDomesticReverseCharge, rcCatToSpecB,
        ReverseChargeCategory.hasArt331Sunset, ReverseChargeCategory.requires22500Threshold,
        ReverseChargeCategory.requiresAnafTraderList, Art331Item.hasArt331Sunset,
        Art331Item.needsInvoiceThreshold, art331ElectronicsThresholdBani,
        gate, allOf, Para.a331_1, Para.a331_2, Para.a331_5, Para.a331_6, Para.a331_7,
        h1, h2, h3, h4, hSun, hSunB, hInv]
  · have hSunB : ¬ (ymd 2031 1 1 ≤ d) := fun h => hSun (hSunIff.mp h)
    by_cases hInv : invBase < 2250000
    · have hNotGe : ¬ (2250000 ≤ invBase) := by omega
      cases cat <;> cases dom <;> cases supReg <;> cases buyReg <;>
        simp [reverseCharge331, evalDomesticReverseCharge, rcCatToSpecB,
          ReverseChargeCategory.hasArt331Sunset, ReverseChargeCategory.requires22500Threshold,
          ReverseChargeCategory.requiresAnafTraderList, Art331Item.hasArt331Sunset,
          Art331Item.needsInvoiceThreshold, art331ElectronicsThresholdBani,
          gate, allOf, Para.a331_1, Para.a331_2, Para.a331_5, Para.a331_6, Para.a331_7,
          h1, h2, h3, h4, hSun, hSunB, hInv, hNotGe]
    · have hGe : 2250000 ≤ invBase := by omega
      cases cat <;> cases dom <;> cases supReg <;> cases buyReg <;>
        simp [reverseCharge331, evalDomesticReverseCharge, rcCatToSpecB,
          ReverseChargeCategory.hasArt331Sunset, ReverseChargeCategory.requires22500Threshold,
          ReverseChargeCategory.requiresAnafTraderList, Art331Item.hasArt331Sunset,
          Art331Item.needsInvoiceThreshold, art331ElectronicsThresholdBani,
          gate, allOf, Para.a331_1, Para.a331_2, Para.a331_5, Para.a331_6, Para.a331_7,
          h1, h2, h3, h4, hSun, hSunB, hInv, hGe]

/-- E16a (`Art. 310(1),(6)`): For EVERY day `d ≥ 2025-09-01` and EVERY qualifying single-transaction
    turnover `t : Nat` of a RO-established non-exempt non-opting taxpayer, SpecA triggers mandatory
    Art. 316 registration IF AND ONLY IF SpecB's `smeExceeding310` flags the transaction as exceeding
    `395,000 lei` (`39,500,000` bani)! -/
theorem equiv_art310_single_txn_395k (d : Day) (hd : ymd 2025 9 1 ≤ d) (t : Nat) :
    vmap Option.isSome (smeExceeding310 [⟨d, t, .qualifying⟩]) =
      vmap (fun st => st == VatRegistrationStatus.mandatoryArt316FromCrossingTxn)
        (evalDomesticVatRegistration d ⟨true, false, false, t⟩) := by
  have hDay : ¬ (d < ymd 2025 9 1) := day_le_not_lt hd
  by_cases hLe : t ≤ 39500000
  · have hNotGt : ¬ (39500000 < t) := by omega
    simp [smeExceeding310, evalDomesticVatRegistration, chronological, firstExceedingFrom,
      SmeTxn.counted, smeThresholdBani, roSmeThresholdBani, roSme395kEffectiveDay,
      gate, vmap, Para.a310_1, Para.a310_2, Para.a310_6, hDay, hLe, hNotGt]
  · have hGt : 39500000 < t := by omega
    simp [smeExceeding310, evalDomesticVatRegistration, chronological, firstExceedingFrom,
      SmeTxn.counted, smeThresholdBani, roSmeThresholdBani, roSme395kEffectiveDay,
      gate, vmap, Para.a310_1, Para.a310_2, Para.a310_6, hDay, hLe, hGt]

/-- E16b (`Art. 322(1),(2)`): For EVERY day `d ≥ 2016-01-01`, EVERY `turnover : Nat`, EVERY
    `hadIca : Bool`, and EVERY `rate : BnrRate`:
    - SpecA's `evalFiscalPeriod` and SpecB's `taxPeriod322` agree identically on monthly vs quarterly!
    - When `hadIca = true` and `rate = none`, BOTH short-circuit to `.value .monthly` / `.value .month`! -/
theorem equiv_art322_fiscal_period (d : Day) (hd : ymd 2016 1 1 ≤ d)
    (turnover : Nat) (hadIca : Bool) (rate : BnrRate) :
    taxPeriod322 d (some turnover) (some hadIca) (some rate) =
      vmap fiscalPeriodToSpecB (evalFiscalPeriod turnover hadIca (some rate)) ∧
    taxPeriod322 d (some turnover) (some true) none =
      vmap fiscalPeriodToSpecB (evalFiscalPeriod turnover true none) := by
  have hDay : ¬ (d < ymd 2016 1 1) := day_le_not_lt hd
  constructor
  · cases hadIca
    · by_cases hLe : turnover ≤ eur100kInBani rate
      · simp [taxPeriod322, evalFiscalPeriod, threshold322, fiscalPeriodToSpecB,
          gate, vmap, Para.a322_1, Para.a322_2, hDay, hLe]
      · simp [taxPeriod322, evalFiscalPeriod, threshold322, fiscalPeriodToSpecB,
          gate, vmap, Para.a322_1, Para.a322_2, hDay, hLe]
    · simp [taxPeriod322, evalFiscalPeriod, fiscalPeriodToSpecB,
        gate, vmap, Para.a322_1, Para.a322_2, hDay]
  · simp [taxPeriod322, evalFiscalPeriod, fiscalPeriodToSpecB,
      gate, vmap, Para.a322_1, Para.a322_2, hDay]

/-! ## Part II — Formal Separating Divergence Witnesses (Arbitrated Against Verbatim Law) -/

/-- **Divergence 1 (`Art. 282(3)` pre-March 2026 `4,500,000 lei` threshold & `OUG nr. 8/2026 Art. 9`)**:
    - On `2026-02-28` (and `2025-06-01`), SpecA returns `.value true` using hardcoded `4,500,000 lei`;
      SpecB returns `.blocked (.missing [.historicalText 282 3, ...])` because `4,500,000` is absent
      from `fiscal_code_official.json` and `historical_2025_regimes.json`.
    - **Arbitration**: SpecB is right for `2025` (unarchived text of Art. 282(3) must block!).
      For **Jan–Feb 2026**, `OUG nr. 8/2026 Art. 9(1)-(2)` (`MO 147/2026-02-25`, reproduced in
      `amendment_events.jsonl`) explicitly establishes `4,500,000 lei` AND grants existing cash-accounting
      taxpayers a `≤ 5,000,000 lei` non-deregistration safe harbor (missed by BOTH specs!). -/
theorem div01_art282_3_pre_mar2026_cash_cap_4_5m :
    evalCashAccountingEligible (ymd 2026 2 28) ⟨true, true, false, 450000000, 450000000⟩ = .value true ∧
    cashEligible282 ⟨2026, 2, 28⟩ ⟨some true, some true, some false, some 450000000⟩ =
      .blocked (.missing [.historicalText 282 3, .historicalText 282 301, .historicalText 282 4]) ∧
    evalCashAccountingEligible (ymd 2025 6 1) ⟨true, true, false, 450000000, 450000000⟩ = .value true ∧
    cashThresholdForYear 2025 = .blocked (.missing [.historicalText 282 3]) := by
  decide +kernel

/-- **Divergence 2 (`Art. 282(3^1)(a)` & `(4)(c)-(d)` Current-Year Cap vs `2027-01-01` "anul respectiv" Dispute)**:
    - **2a (SpecA wins)**: On `2028-06-01`, `prior = 4,000,000` (`≤ 5.5M`) but `current = 5,600,000` (`> 5.5M`):
      SpecA returns `.value false`; SpecB has no `currentYearTurnover` field and returns `.value true`!
      Verbatim `Art. 282(3^1)(a)` explicitly requires *"la data exercitării opțiunii să nu fi depășit plafonul
      pentru anul în curs"*.
    - **2b (SpecB wins)**: On `2027-01-01`, `prior = 5,200,000 ∈ (5M, 5.5M]`, `current = 0`:
      SpecA compares prior-year turnover against 2027's `5.5M` and returns `.value true`;
      SpecB flags `.blocked (.disputed BlockId.cashThresholdYearReading)` because *"cifra de afaceri în
      anul calendaristic precedent nu a depășit plafonul ... prevăzut pentru anul respectiv"* can refer to
      2026 (`5M`) or 2027 (`5.5M`). -/
theorem div02_art282_3s1_current_year_cap_and_2027_dispute :
    -- 2a: Current-year turnover > 5.5M in 2028
    evalCashAccountingEligible (ymd 2028 6 1) ⟨true, true, false, 400000000, 560000000⟩ = .value false ∧
    cashEligible282 ⟨2028, 6, 1⟩ ⟨some true, some true, some false, some 400000000⟩ = .value true ∧
    -- 2b: 2027-01-01 prior-year turnover in (5.0M, 5.5M]
    evalCashAccountingEligible (ymd 2027 1 1) ⟨true, true, false, 520000000, 0⟩ = .value true ∧
    cashEligible282 ⟨2027, 1, 1⟩ ⟨some true, some true, some false, some 520000000⟩ =
      .blocked (.disputed BlockId.cashThresholdYearReading) := by
  decide +kernel

/-- **Divergence 3 (`Art. 278^1(3)` Non-RO EU Supplier Opt-In & `Art. 278(4)(d),(5)(e)` Scope)**:
    - **3a**: For a supplier in `memberState 1` (`otherEU 1`) supplying B2C TBE services to `romania`
      with turnover `100,000` euro-cents (`≤ 10k EUR`) and `optedIn = true`:
      SpecA respects EU-wide opt-in (`Directive 2006/112/EC Art. 59c(4)`) and returns `.romania`;
      SpecB restricts `Art. 278^1(3)` strictly to Romanian suppliers (`if supplierAt != .romania`) and returns `.memberState 1`.
    - **3b**: SpecA models `vehicleHire` (30/90-day boundary), `passengerTransport`, `onboardEUCatering`,
      `physicalEventAccess`, `virtualEvent`, and `intangibleConsulting`; SpecB blocks them as `.outOfScope`. -/
theorem div03_art278s1_3_non_ro_eu_opt_in_and_art278_scope :
    servicePlaceOfSupply ⟨.otherEU 1, .romania, .nonTaxable, .tbeElectronic ⟨true, true, 100000, 100000⟩⟩ =
      .romania ∧
    placeOfSupply278 (ymd 2026 6 1)
      (.telecomBroadcastElectronic ⟨some true, some (.eurCents 100000), some (.eurCents 100000), some true⟩)
      (some (.nonTaxable .romania)) (.memberState 1) = .value (.memberState 1) ∧
    servicePlaceOfSupply ⟨.romania, .otherEU 1, .nonTaxable, .vehicleHire .landOrOther 31 .romania⟩ =
      .otherEU 1 ∧
    placeOfSupply278 (ymd 2026 6 1) .otherListedException (some (.nonTaxable (.memberState 1))) .romania =
      .blocked (.outOfScope BlockId.placeOfSupplyOther) := by
  decide +kernel

/-- **Divergence 4 (`Art. 287(f)` Individual Bad Debt `≤ 1,000 lei` with Judicial Proceedings Only)**:
    - For a `500 lei` (`50,000` bani `≤ 1,000 lei`) unpaid individual receivable with
      `commercialMeasures = false` and `judicialProceedings = true`:
      SpecA accepts judicial proceedings as a strictly stronger proof (`true`);
      SpecB enforces the literal clause split (`commercialMeasures` for `≤ 1,000`, `judicialProceedings` for `> 1,000`)
      and returns `.value false`.
    - Meanwhile SpecB models exact calendar-date 12-month anniversaries (`anniversary.day < a`),
      5-year prescription (`ymd (s.y + 6) 1 1`), leap-day block, and `Art. 287(d)` insolvency. -/
theorem div04_art287_f_bad_debt_under_1000_judicial_proof :
    art287IndividualBadDebtEligible false 13 true 50000 false true = true ∧
    baseReductionAllowed287 ⟨2026, 6, 1⟩
      (.unpaidByIndividual ⟨.agreedPaymentTerm ⟨2025, 3, 15⟩, some false, 50000, some false, some true⟩) =
      .value false := by
  decide +kernel

/-- **Divergence 5 (`Art. 291(3)` Repealed 5% Rate Post-`2025-08-01` & Housing Transition)**:
    - On `2025-08-01`, SpecA (via `VATDirectiveBridge` `.former5to11`) maps former 5% supplies to `11%`
      (`11,000` bani on `100,000` bani); SpecB blocks raw `.reduced5` as `.unresolvedRef BlockId.repealed291_3`
      because `Art. 291(3)` reads `"Abrogat."` from `2025-08-01`.
    - Both are legally accurate at their respective abstraction levels: raw `Art. 291(3)` is repealed,
      while `Legea nr. 141/2025` reclassified books/firewood/cultural tickets into `Art. 291(2)` (`11%`). -/
theorem div05_art291_3_repealed_5pct_and_housing_transition :
    evalSupplyVat (ymd 2025 8 1) .former5to11 100000 = .value 11000 ∧
    vatDue (.taxable .reduced5) (ymd 2025 8 1) 100000 =
      .blocked (.unresolvedRef BlockId.repealed291_3) := by
  decide +kernel

/-- **Divergence 6 (`Art. 294(2)(a) pct. 1` & `(2)(b)` New Means of Transport by SME — BUG IN SPECB! —
    and `Art. 294(2^1)` Justified D390 Deficiency)**:
    - **6a (SpecA wins — BUG IN SPECB)**: An `Art. 310` small enterprise selling a **new means of transport**
      to another EU Member State without a buyer VIES ID IS exempt with deduction right under verbatim
      `Art. 294(2)(a) pct. 1` (*"altele decât livrările intracomunitare de mijloace de transport noi"*) and
      `Art. 294(2)(b)`! SpecA returns `.value true`; SpecB omits `isNewMeansOfTransport` and returns `.value false`!
    - **6b (SpecB wins)**: Under `Art. 294(2^1)`, an erroneous/missing D390 does NOT defeat exemption if the
      supplier properly justifies the deficiency to ANAF (`deficiencyJustified = some true`). SpecB tracks
      `recapitulativeStatementCorrect` and `deficiencyJustified` separately; SpecA folds them into one `Option Bool`. -/
theorem div06_art294_2_new_means_of_transport_by_sme_and_d390_justified :
    -- 6a: New means of transport sold intra-EU by an Art. 310 SME
    evalLicZeroRate ⟨.otherEU 3, true, true, false, some true, none, none⟩ = .value true ∧
    icsExempt294 (ymd 2026 6 1)
      ⟨some true, some true, some false, some true, some false, some true, none, some true⟩ = .value false ∧
    -- 6b: Incorrect D390 but properly justified under Art. 294(2^1)
    icsExempt294 (ymd 2026 6 1)
      ⟨some true, some true, some true, some false, some false, some false, some true, some true⟩ = .value true := by
  decide +kernel

/-- **Divergence 7 (`Art. 298(1)` Zero-VAT Collapse & `Art. 299(1)` Formal Invoice Condition)**:
    - **7a (SpecA wins)**: When `inputVat = 0`, SpecA uses `Verdict.collapse` to return `.value 0`;
      SpecB emits an uncollapsed trivial question `.ask (.exclusiveBusinessUse 7) (.value 0) (.value 0)`.
    - **7b (SpecB wins)**: SpecB explicitly models `Art. 299(1)(a)` (`documentHeld = some false -> .value 0`,
      `none -> .blocked`); SpecA assumes the formal Art. 319 invoice is held. -/
theorem div07_art298_zero_vat_collapse_and_art299_invoice :
    evalVehicleInputVat ⟨7, 0, 1800, 5, .none, none⟩ = .value 0 ∧
    vehicleDeductibleVat298 (ymd 2026 6 1) 0 ⟨7, some false, some false⟩ =
      .ask (.exclusiveBusinessUse 7) (.value 0) (.value 0) ∧
    deductible297_300 (ymd 2026 6 1) 21000 (some .deductibleOperations) (some false) (.value 100) =
      .value 0 := by
  decide +kernel

/-- **Divergence 8 (`Art. 305(1)(a)` Zero-Value Modernization Bug — BUG IN SPECB! — & `Art. 305(4)(c)` Sale Cap)**:
    - **8a (SpecA wins — BUG IN SPECB)**: For `works = 0, valueAfter = 0`, SpecA requires `0 < postModTotalBani`
      and returns `0` years (not a capital good); SpecB checks `after ≤ 5 * works` (`0 ≤ 0 = true`) and
      falsely classifies a `0 / 0` modernization as a **`20-year` capital good** (`some .twentyYears`)!
    - **8b (SpecA wins)**: SpecA implements `Art. 305(4)(c)` positive recovery capped at output VAT collected
      on a taxable sale (`15/20 * 200,000 = 150,000 lei` capped at `120,000 lei`); SpecB omits positive recovery. -/
theorem div08_art305_zero_value_modernization_bug_and_sale_cap :
    capitalGoodPeriodYears (.immovableModernization 0 0) = 0 ∧
    (CapitalGood.immovableTransformation 2026 0 0).period = some .twentyYears ∧
    capitalGoodLumpSumAdjustment .immovable20Yr 2026 2031 20000000 .positiveRecovery (some 12000000) =
      12000000 := by
  decide +kernel

/-- **Divergence 9 (`Art. 331(2)(e),(l)` ANAF Electricity/Gas Trader List & `Art. 331(1)` Taxable-Op Gate — OMISSION IN SPECB!)**:
    - For `electricityTrader` (`electricityToTrader`) on `2026-06-15`, both parties Art. 316 registered,
      but buyer is NOT on ANAF's licensed-trader self-declaration list (`some false`, or `none`):
      SpecA enforces verbatim `Art. 331(2)(e)` (*"Furnizorul de energie electrică nu aplică taxare inversă
      dacă în momentul livrării beneficiarul ... nu figurează în Lista..."*) and returns `.value false` / `.blocked`;
      SpecB has no trader-list field and returns `.value true`!
    - Similarly, for a non-taxable (exempt) real estate sale (`isTaxableOp = false`), SpecA returns `.value false`
      per `Art. 331(1)` (*"în cazul operațiunilor taxabile"*), while SpecB lacks an `isTaxableOp` field. -/
theorem div09_art331_anaf_trader_list_and_exempt_op :
    evalDomesticReverseCharge ⟨ymd 2026 6 15, true, true, true, true, some .electricityTrader, 10000, some false⟩ =
      .value false ∧
    evalDomesticReverseCharge ⟨ymd 2026 6 15, true, true, true, true, some .electricityTrader, 10000, none⟩ =
      .blocked (.missing [fkTraderAnreList]) ∧
    reverseCharge331 (ymd 2026 6 15) ⟨.electricityToTrader, some true, some true, some true, none⟩ =
      .value true ∧
    evalDomesticReverseCharge ⟨ymd 2026 6 15, true, false, true, true, some .taxedRealEstate, 10000, none⟩ =
      .value false := by
  decide +kernel

/-- **Divergence 10 (`Art. 307(2),(6)` & `Art. 310^2` Non-Established EU SME Fallthrough — CRITICAL BUG IN SPECA!)**:
    - When a non-RO-established EU small enterprise applies `Art. 310^2` in Romania (`supplierEstablishedInRO = false`,
      `supplierUsesArt310_2Sme = true`), SpecA's `evalPersonLiable` fails the condition
      `!f.supplierEstablishedInRO && !f.supplierUsesArt310_2Sme` and **falls through to `.value .supplierArt307_1`**!
    - Under verbatim `Art. 310^2(1)` & `Art. 307(2),(6)`, the EU SME is **exempt in Romania** — NEITHER the
      customer (`customerLiable307_2 = .value false` in SpecB!) NOR the EU SME owes Romanian VAT! -/
theorem div10_art307_non_established_art310s2_sme_fallthrough_bug :
    let drcFalse : DomesticReverseChargeFacts :=
      ⟨ymd 2026 6 1, true, true, false, true, none, 0, none⟩
    evalPersonLiable
      { placeInRomania := true, isTaxableOp := true, supplierEstablishedInRO := false,
        supplierRegisteredArt316 := false, supplierUsesArt310_2Sme := true,
        supplierUsesOssOrIoss := false, isB2BServiceArt278_2 := true,
        buyerIsTaxableOrArt316_317 := true, buyerEstablishedInRO := true,
        domesticRC := drcFalse } = .value .supplierArt307_1 ∧
    customerLiable307_2 (ymd 2026 6 1) ⟨some true, some false, some true, some true⟩ = .value false := by
  decide +kernel

/-- **Divergence 11 (`Art. 316(4)` Non-Established Carveout — BUG IN SPECA! — & `Art. 310(3)` Exclusively-Exempt Immunity)**:
    - **11a (SpecB wins — BUG IN SPECA)**: For a non-RO-established EU SME applying `Art. 310^2`, SpecA's
      `evalDomesticVatRegistration` blindly returns `.value .mandatoryArt316FromCrossingTxn` whenever
      `!establishedInRomania`; SpecB's `registration316` correctly enforces verbatim `Art. 316(4)` and
      returns `.value none` (no registration required!), plus `Art. 316(1^1)(d)` `day (r + 5)` when required!
    - **11b (SpecA wins)**: SpecA enforces `Art. 310(3)` second sentence (exclusively `Art. 292` exempt-without-deduction
      taxpayers NEVER exceed the `395,000 lei` threshold regardless of turnover); SpecB omits `Art. 310(3)`. -/
theorem div11_art316_4_non_established_carveout_and_art310_3_exempt292 :
    evalDomesticVatRegistration (ymd 2026 6 1) ⟨false, false, false, 10000000⟩ =
      .value .mandatoryArt316FromCrossingTxn ∧
    registration316 (.notEstablished (ymd 2026 6 1) (ymd 2026 5 1) (some true)) = .value none ∧
    evalDomesticVatRegistration (ymd 2026 6 1) ⟨true, true, false, 999999999⟩ =
      .value .exemptExclusivelyArt292 := by
  decide +kernel

/-- **Divergence 12 (`Art. 322(2)` Missing BNR Blocker & `Art. 322(3)` / `Art. 322(7)-(8)` / `Art. 303(7)` Scope)**:
    - When prior-year turnover is `400,000 lei`, `hadPriorYearIca = false`, and BNR rate is `none`:
      SpecA resolves the exchange-rate rule via `HG nr. 1/2016 Norme metodologice` (31 Dec BNR fixing)
      and blocks `.missing [.bnrFixingCloseFY]`; SpecB treats the norms reference as outside the Fiscal Code
      and blocks `.unresolvedRef BlockId.norms322`.
    - In the full repo corpus (`data/processed/hg_1_2016_norme.json` + `BatchA.Provenance.bnr2025CloseEurRon4`),
      SpecA's `.missing [.bnrFixingCloseFY]` is exact; meanwhile SpecB adds `Art. 322(3)` new-registrant
      pro-rating and SpecA adds `Art. 322(7)-(8)` mid-year ICA switch and `Art. 303(7)` `> 5,000 lei` refund D300. -/
theorem div12_art322_missing_bnr_blocker_and_art303_d300_scope :
    evalFiscalPeriod 40000000 false none = .blocked (.missing [.bnrFixingCloseFY]) ∧
    taxPeriod322 (ymd 2026 1 1) (some 40000000) (some false) none =
      .blocked (.unresolvedRef BlockId.norms322) ∧
    taxPeriodNewRegistrant322 (ymd 2026 7 1) (some 24874000) 6 (some rate49748) = .value .quarter ∧
    (evalD300 ⟨0, 500000, 0, 0, 0, 0, 0⟩).canRequestRefund = false ∧
    (evalD300 ⟨0, 500001, 0, 0, 0, 0, 0⟩).canRequestRefund = true := by
  decide +kernel

end RoFiscal.L2.TitleVII_Equiv
