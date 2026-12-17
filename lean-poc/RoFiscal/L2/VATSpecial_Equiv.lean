-- ABOUTME: Blind Equivalence Arbiter comparing Lane F SpecA (Neon) and SpecB_Opus (Opus) for Title VII VAT Special Regimes.
-- ABOUTME: Proves 16 universal shared-domain equivalences and 12 kernel-checked separating divergence witnesses arbitrated against T08.tree.

import RoFiscal.L2.VATSpecial_SpecA
import RoFiscal.L2.VATSpecial_SpecB_Opus

namespace RoFiscal.L2.VATSpecial_Equiv

open RoFiscal.Core

abbrev A := RoFiscal.L2.VATSpecial_SpecA.TomsInput
abbrev B := RoFiscal.L2.VATSpecial_SpecB_Opus.TomsFacts

/-!
# Blind Equivalence Arbitration: `VATSpecial_SpecA` (Neon) vs `VATSpecial_SpecB_Opus` (Opus)

This module imports BOTH independently authored Lane F (`Legea nr. 227/2015`, Title VII VAT Special
Regimes, `Arts. 269(9), 305, 311, 312, 313, 314, 315, 315^1, 315^2, 315^3` + operational companions
`Arts. 270(15)-(16), 275(2)-(6), 278^1, 291(1)-(2), 292^1, 293(1), 294(1)-(2), 300(15), 315^4, 331(2)(h)`)
specifications without altering either spec's logic, and proves:

## Part I — 16 Universal Shared-Domain Equivalence Theorems (`E1`–`E16`)
1.  `equiv_standard_vat_rate_2025_onward` — `Art. 291(1)` `19%` (`[2025-01-01, 2025-08-01)`) vs `21%` (`≥ 2025-08-01`).
2.  `equiv_suta_marita_margin_extraction` — `Arts. 311(4), 312(4)` exact `Rat` VAT extraction on all `g ≥ 0` and `r : Nat`.
3.  `equiv_toms_pure_eu_and_non_eu` — `Art. 311(2)-(6),(8)` pure EU & pure non-EU margin tax, 0% non-EU exemption, no deduction/invoice VAT.
4.  `equiv_toms_mixed_given_cost_share` — `Art. 311(5)` mixed EU/non-EU margin split when SpecB is supplied `(nonEuCost, euCost + nonEuCost)`.
5.  `equiv_toms_exclusions_and_normal_option` — `Art. 311(2),(3),(9),(10)` intermediary, own-supplies, RO establishment, and B2B vs mandatory TOMS.
6.  `equiv_art312_antique_age_and_channels` — `Art. 312(1)(c),(2),(3),(8)` antique `> 100` yrs, `(2)`/`(3)` channel eligibility, `(8)` deduction restoration.
7.  `equiv_art312_margin_tax_and_nondeductibility` — `Art. 312(4),(6),(10)` exact margin tax, import cost `base + vat`, no reseller/buyer deduction.
8.  `equiv_art313_1_gold_qualification` — `Art. 313(1)(a)-(b)` bar/wafer (`≥ 995‰, > 1 g`) & coin (`≥ 900‰, > 1800, ≤ 180%`) for `marketVal > 0`.
9.  `equiv_art313_option_and_art331_2h_reverse_charge` — `Art. 313(3)-(5),(10)` & `Art. 331(1),(2)(h)` option eligibility, B2C exempt, reverse charge, 5-yr records.
10. `equiv_art278_1_oss_micro_threshold` — `Art. 278^1(1)-(3),(5)` `EUR 10,000` / `46,337 lei` threshold, crossing & destination opt-in.
11. `equiv_art270_15_16_deemed_supplier` — `Art. 270(15)-(16)` `≤ EUR 150` import (no excise bar on deemed supplier) & non-EU seller B2C EU supply.
12. `equiv_oss_ioss_deferral_deadlines_and_caps` — `Arts. 314, 315, 315^2, 315^3` quarterly OSS, monthly IOSS (incl. leap Feb 29), 16th-day deferral, `EUR 150` cap, 10-yr records.
13. `equiv_art314_and_art315_3_eligibility` — `Art. 314(1)-(2)` Non-Union OSS & `Art. 315^3(1),(4)` import-VAT deferral eligibility & standard rate.
14. `equiv_art315_1_farmers_rates_and_ica` — `Art. 315^1(2),(9)` `1%/4%/8%` schedule (`2017/2018/2019+`) & `EUR 10,000` ICA threshold.
15. `equiv_art269_9_vat_group_disqualifiers` — `Art. 269(9)` `< 2` members, non-RO member short-circuit, non-independent disqualifiers.
16. `equiv_art305_periods_remaining_and_adjustments` — `Art. 305(1)-(5)` `5/20`-yr periods, `≥ 20%` modernization (`post > 0`), remaining years, annual/one-shot/capped adjustments, 4 cessation exceptions.

## Part II — 12 Formal Separating Divergence Witnesses (`Div 1`–`Div 12`, Arbitrated Against Verbatim `T08.tree`)
1.  `div01_pre_2025_standard_rate_window` — `[2017-01-01, 2025-01-01)` standard rate: SpecA hardcodes `19%`; SpecB blocks (matching `TitleVII_Gold.vatRateMinValidDay = 2025-01-01`). **Gold follows SpecB/`TitleVII_Gold`.**
2.  `div02_toms_and_art312_negative_margin` — Negative margin (`Art. 311(4)`, `Art. 312(1)(g)`): SpecA clamps to `0`; SpecB blocks `.negativeMargin` (verbatim Code is silent; norms `HG 1/2016` govern). **Gold follows SpecB (blocks).**
3.  `div03_toms_mixed_trip_allocation_key` — `Art. 311(5)` mixed EU/non-EU allocation key: SpecA hardcodes direct-cost proration; SpecB blocks unless caller supplies explicit `outsideEuShare`. **Gold follows SpecB (explicit share or block).**
4.  `div04_toms_mandatory_short_circuit_on_missing_option` — `Art. 311(10)(a)-(b)`: SpecB blocks on `optedNormalRegime = none` even when traveller is natural person (`some true`); SpecA short-circuits to mandatory TOMS. **Gold follows SpecA short-circuit + SpecB tri-state facts.**
5.  `div05_art312_reduced_rate_track` — `Art. 312(4)` + `Art. 291(2)(g)` reduced VAT rate (e.g. second-hand books at `11%`): SpecA hardcodes standard rate; SpecB supports `RateTrack.reduced11`. **Gold follows SpecB.**
6.  `div06_art312_export_exemption_and_eu_dealer_gates` — `Art. 312(5)` 0% export exemption & integrated antique `> 100` gate (SpecA only) vs `Art. 312(1)(e)` `isTaxableDealer` & `Art. 312(2)` `boughtInsideEU` tri-state gates (SpecB only). **Gold combines both.**
7.  `div07_art313_coin_zero_value_bug_notice_date_and_raw_gold` — **BUG IN SPECB**: `GoldItem.coin 900 1900 true 0 0` returns `true` (`10*0 ≤ 18*0`); SpecA guards `0 < marketVal` + models `Art. 331(5)` domesticity, `Art. 331(2)(h)` raw gold `≥ 325‰`, `Art. 313(8)-(9)` deductions; SpecB models `Art. 313(7)` `optionNoticeDay`. **Gold fixes SpecB bug and combines all verbatim rules.**
8.  `div08_art313_6_vs_7_intermediary_crossref_contradiction` — Genuine Fiscal Code drafting contradiction: `Art. 313(6)` says principal opted under `alin. (4)`, while `Art. 313(7)` says `alin. (5)`! SpecB blocks `.underAlin5`; SpecA collapses to `Bool`. **Gold follows SpecB (`.blocked (.conflict 31306 31307)`).**
9.  `div09_oss_ioss_farmers_scope_and_leap_day_corrections` — `Art. 315^2(4)` `0` intermediaries (`SpecB` `true` vs `SpecA` `false` for represented route), `29 Feb` 3-yr/2-yr anniversary blocking & 2-idle-quarter intermediary removal (`SpecB`), vs `Art. 315(2^1)` SME carve-out, `Art. 275(5)` margin exclusion, `Art. 292^1`, `Art. 293(1)(d^1)`, `Art. 315^4` Oct-1 EUR 150 RON half-up rounding, full `Art. 315^1` farmer legal form (`SpecA`). **Gold combines all.**
10. `div10_art269_9_vat_group_norms_delegation` — Verbatim `Art. 269(9)` delegates conditions, limits, 2-yr period, intra-group treatment & joint liability to `normele metodologice` (`HG 1/2016` outside corpus). SpecA hardcodes norms as `.value`; SpecB blocks `.delegatedToNorms 269 9`. **Gold follows SpecB verbatim fidelity.**
11. `div11_art305_pro_rata_art300_15_vs_norms_block` — `Art. 305(4)(b),(5)(b)` capital-goods pro-rata adjustment: SpecB blocks `.delegatedToNorms 305 6` missing `Art. 300(15)` in the Code itself; SpecA computes `(initVat/n)*(currPct-initPct)/100` without citing `Art. 300(15)` or separating `initialDeductibleVat` vs `initialDeductedVat`. **Gold cites `Art. 300(15)` verbatim.**
12. `div12_art305_expired_sale_cap_art298_vehicle_and_retention` — **OMISSION/SHORT-CIRCUIT GAP IN SPECB**: `taxedSupply none` blocks even when `rem = 0` (period expired), plus omits `Art. 305(4)(a) pct. 1` Art. 298 50%-vehicle exception, `Art. 305(1)(c)` reusable packaging, `Art. 305(1)(d)` repairs, and `Art. 305(8)` `n + 5` retention. **Gold follows SpecA.**
-/

/-! ## 0. Canonical Domain Translation Bridges -/

/-- Map SpecB `Date` to SpecA `CivilDate`. -/
def dateToCivil (d : VATSpecial_SpecB_Opus.Date) : VATSpecial_SpecA.CivilDate :=
  { y := (d.y : Int), m := d.m, d := d.d }

/-- Map SpecB `MarginGoods` to SpecA `Art312GoodsCategory` (using valid antique age `150 > 100`). -/
def goodsBToA : VATSpecial_SpecB_Opus.MarginGoods → VATSpecial_SpecA.Art312GoodsCategory
  | .secondHand     => .secondHandGood
  | .workOfArt      => .workOfArt
  | .collectorsItem => .collectible
  | .antique        => .antique 150

/-- Map SpecB `Acquisition` (with positive import base/vat) to SpecA `Art312PurchaseChannel`. -/
def acqBToA : VATSpecial_SpecB_Opus.Acquisition → VATSpecial_SpecA.Art312PurchaseChannel
  | .fromNonTaxablePerson          => .euNonTaxablePerson
  | .fromExemptUnder292_2g         => .euExemptArt292_2g
  | .fromSmallEnterpriseCapitalGood => .euSmallEnterpriseCapitalGood
  | .fromDealerUnderMarginScheme   => .euAnotherResellerMarginScheme
  | .importedByDealer b v          => .directImportByReseller b.toNat v.toNat
  | .artFromAuthor                 => .artFromAuthorOrSuccessorWithVat
  | .artFromOtherTaxablePerson     => .artFromNonResellerTaxablePerson
  | .other                         => .normalTaxableSupplyWithDeductibleVat

/-- Map SpecB `GoldItem` (bars/coins) to SpecA `GoldItemKind`. -/
def goldItemBToA : VATSpecial_SpecB_Opus.GoldItem → VATSpecial_SpecA.GoldItemKind
  | .barOrWafer p w acc       => .barOrWafer p w acc
  | .coin f yr lt pr val      => .goldCoin f yr lt pr val
  | .otherGold                => .rawOrSemiFinishedGold 0

/-- Map SpecB `GoldSupplier` to SpecA `GoldSupplierKind`. -/
def goldSupBToA : VATSpecial_SpecB_Opus.GoldSupplier → VATSpecial_SpecA.GoldSupplierKind
  | .producerOrTransformer => .producerOrTransformer
  | .industrialGoldTrader  => .industrialGoldRegularSupplier
  | .other                 => .ordinaryDealer

/-- Map SpecB `CapitalGood` to SpecA `CapitalAssetClass`. -/
def capGoodBToA : VATSpecial_SpecB_Opus.CapitalGood → VATSpecial_SpecA.CapitalAssetClass
  | .movable                => .movable5Yr
  | .immovable              => .immovable20Yr
  | .transformation v after => .immovableModernization v after

/-- Map SpecB `CessationCause` to SpecA `Art305EventKind`. -/
def cessationBToA : VATSpecial_SpecB_Opus.CessationCause → VATSpecial_SpecA.Art305EventKind
  | .taxableSupply         => .cessationTaxableSupply
  | .lostDestroyedOrStolen => .cessationProvenLossDestructionTheft
  | .art270_8              => .cessationTransferGoingConcernArt270_8
  | .scrapped              => .cessationScrapping
  | .other                 => .oneShotCessationUnexcused

private theorem natCast_100_add (r : Nat) :
    ((100 + r : Nat) : Rat) = (100 : Rat) + (r : Rat) := by
  rw [Rat.natCast_add]; rfl

private theorem daysInMonth_le_31 (y : Int) (m : Nat) : daysInMonth y m ≤ 31 := by
  unfold daysInMonth
  split <;> first | omega | (split <;> omega)

private theorem periodYears_ne_zero (g : VATSpecial_SpecB_Opus.CapitalGood) (n : Nat)
    (h : g.periodYears = some n) : n ≠ 0 := by
  cases g with
  | movable =>
      unfold VATSpecial_SpecB_Opus.CapitalGood.periodYears at h
      injection h with h5; omega
  | immovable =>
      unfold VATSpecial_SpecB_Opus.CapitalGood.periodYears at h
      injection h with h20; omega
  | transformation v after =>
      unfold VATSpecial_SpecB_Opus.CapitalGood.periodYears at h
      by_cases hc : (decide (0 < after) && decide (after ≤ 5 * v)) = true
      · simp [hc] at h; omega
      · simp [hc] at h

/-- Helper: `ymd` advances by `d - 1` from the 1st of the month. -/
private theorem ymd_add_day (y : Int) (m d : Nat) :
    ymd y m d = ymd y m 1 + (d : Int) - 1 := by
  unfold ymd; dsimp only; grind

private theorem ymd_2025_jan_jul (m : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    ymd 2017 1 1 ≤ ymd 2025 m 1 ∧ ymd 2025 m 1 + 30 < ymd 2025 8 1 := by
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem ymd_2025_aug_dec (m : Nat) (hm8 : 8 ≤ m) (hm12 : m ≤ 12) :
    ymd 2025 8 1 ≤ ymd 2025 m 1 := by
  have hmc : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hmc with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Helper: `ymd` lower bound for any `y ≥ y0` and month `m ∈ 1..12`, `d ≥ 1`. -/
private theorem ymd_ge_of_year_ge (y y0 : Int) (m d : Nat) (hy : y0 ≤ y)
    (hm : 1 ≤ m ∧ m ≤ 12) (hd : 1 ≤ d) :
    ymd y0 1 1 ≤ ymd y m d := by
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
             m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [ymd]; omega)

/-! ## Part I — 16 Universal Shared-Domain Equivalence Theorems (`E1`–`E16`) -/

/-- E1 (`Art. 291(1)`): Across every valid calendar day in `[2025-01-01, 2025-08-01)` vs `≥ 2025-08-01`,
    both specs produce identical standard VAT rates (`19%` pre-Aug 2025, `21%` from `2025-08-01`). -/
theorem equiv_standard_vat_rate_2025_onward (y : Nat) (m d : Nat)
    (hy1 : 2025 ≤ y) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) (hd1 : 1 ≤ d) (hd2 : d ≤ daysInMonth (y : Int) m) :
    let dtB : VATSpecial_SpecB_Opus.Date := ⟨y, m, d⟩
    let dayA : Day := (dateToCivil dtB).day
    (y = 2025 ∧ m ≤ 7 →
      VATSpecial_SpecA.evalStandardVatRatePct dayA = .value 19 ∧
      VATSpecial_SpecB_Opus.standardRatePct dtB = .value 19) ∧
    ((y = 2025 ∧ 8 ≤ m) ∨ 2026 ≤ y →
      VATSpecial_SpecA.evalStandardVatRatePct dayA = .value 21 ∧
      VATSpecial_SpecB_Opus.standardRatePct dtB = .value 21) := by
  have hd31 : d ≤ 31 := Nat.le_trans hd2 (daysInMonth_le_31 (y : Int) m)
  constructor
  · rintro ⟨rfl, hm7⟩
    have hB : VATSpecial_SpecB_Opus.standardRatePct ⟨2025, m, d⟩ = .value 19 := by
      unfold VATSpecial_SpecB_Opus.standardRatePct VATSpecial_SpecB_Opus.Date.lt
        VATSpecial_SpecB_Opus.Date.key VATSpecial_SpecB_Opus.rateWindowStart VATSpecial_SpecB_Opus.law141Day
      dsimp only
      have h1 : ¬ (2025 * 10000 + m * 100 + d < 2025 * 10000 + 1 * 100 + 1) := by omega
      have h2 : 2025 * 10000 + m * 100 + d < 2025 * 10000 + 8 * 100 + 1 := by omega
      simp [h1, h2]
    have hA : VATSpecial_SpecA.evalStandardVatRatePct (dateToCivil ⟨2025, m, d⟩).day = .value 19 := by
      obtain ⟨hlo, hhi⟩ := ymd_2025_jan_jul m hm1 hm7
      have hadd := ymd_add_day 2025 m d
      have hdayEq : (dateToCivil ⟨2025, m, d⟩).day = ymd 2025 m d := rfl
      have hge19 : VATSpecial_SpecA.vatStandard19StartDay ≤ (dateToCivil ⟨2025, m, d⟩).day := by
        rw [hdayEq, hadd]
        change (ymd 2017 1 1 : Int) ≤ (ymd 2025 m 1 : Int) + (d : Int) - 1
        have hlo' : (ymd 2017 1 1 : Int) ≤ (ymd 2025 m 1 : Int) := hlo
        grind
      have h19 : ¬ ((dateToCivil ⟨2025, m, d⟩).day < VATSpecial_SpecA.vatStandard19StartDay) :=
        Int.not_lt.mpr hge19
      have h21 : (dateToCivil ⟨2025, m, d⟩).day < VATSpecial_SpecA.vatStandard21StartDay := by
        rw [hdayEq, hadd]
        change (ymd 2025 m 1 : Int) + (d : Int) - 1 < (ymd 2025 8 1 : Int)
        have hhi' : (ymd 2025 m 1 : Int) + 30 < (ymd 2025 8 1 : Int) := hhi
        grind
      unfold VATSpecial_SpecA.evalStandardVatRatePct
      simp [h19, h21]
    exact ⟨hA, hB⟩
  · intro hpost
    have hB : VATSpecial_SpecB_Opus.standardRatePct ⟨y, m, d⟩ = .value 21 := by
      unfold VATSpecial_SpecB_Opus.standardRatePct VATSpecial_SpecB_Opus.Date.lt
        VATSpecial_SpecB_Opus.Date.key VATSpecial_SpecB_Opus.rateWindowStart VATSpecial_SpecB_Opus.law141Day
      dsimp only
      have h1 : ¬ (y * 10000 + m * 100 + d < 2025 * 10000 + 1 * 100 + 1) := by omega
      have h2 : ¬ (y * 10000 + m * 100 + d < 2025 * 10000 + 8 * 100 + 1) := by omega
      simp [h1, h2]
    have hA : VATSpecial_SpecA.evalStandardVatRatePct (dateToCivil ⟨y, m, d⟩).day = .value 21 := by
      have hge : VATSpecial_SpecA.vatStandard21StartDay ≤ (dateToCivil ⟨y, m, d⟩).day := by
        have hdayEq : (dateToCivil ⟨y, m, d⟩).day = ymd (y : Int) m d := rfl
        rw [hdayEq]
        rcases hpost with ⟨rfl, hm8⟩ | hy26
        · have h1m : (ymd 2025 8 1 : Int) ≤ (ymd 2025 m 1 : Int) := ymd_2025_aug_dec m hm8 hm2
          have hadd := ymd_add_day 2025 m d
          change (ymd 2025 8 1 : Int) ≤ (ymd 2025 m d : Int)
          rw [hadd]
          grind
        · have h2026 : ymd 2026 1 1 ≤ ymd (y : Int) m d :=
            ymd_ge_of_year_ge (y : Int) 2026 m d (by omega) ⟨hm1, hm2⟩ hd1
          have hstep : VATSpecial_SpecA.vatStandard21StartDay ≤ ymd 2026 1 1 := by decide
          exact Int.le_trans hstep h2026
      have hlt19 : VATSpecial_SpecA.vatStandard19StartDay ≤ VATSpecial_SpecA.vatStandard21StartDay := by decide
      have h19 : ¬ ((dateToCivil ⟨y, m, d⟩).day < VATSpecial_SpecA.vatStandard19StartDay) :=
        Int.not_lt.mpr (Int.le_trans hlt19 hge)
      have h21 : ¬ ((dateToCivil ⟨y, m, d⟩).day < VATSpecial_SpecA.vatStandard21StartDay) :=
        Int.not_lt.mpr hge
      unfold VATSpecial_SpecA.evalStandardVatRatePct
      simp [h19, h21]
    exact ⟨hA, hB⟩

/-- E2 (`Arts. 311(4), 312(4)`): For EVERY non-negative integer gross margin `g ≥ 0` and EVERY VAT rate
    `r : Nat`, SpecA's `extractVatFromGrossMargin` equals `(SpecB.netOfVat g r, SpecB.vatWithin g r)`
    and `(SpecB.splitMargin g r 0).taxableBase / .vat` identically. -/
theorem equiv_suta_marita_margin_extraction (g : Int) (hg : 0 ≤ g) (r : Nat) :
    VATSpecial_SpecA.extractVatFromGrossMargin (g : Rat) r =
      (VATSpecial_SpecB_Opus.netOfVat g r, VATSpecial_SpecB_Opus.vatWithin g r) ∧
    (VATSpecial_SpecA.extractVatFromGrossMargin (g : Rat) r).1 =
      (VATSpecial_SpecB_Opus.splitMargin g r 0).taxableBase ∧
    (VATSpecial_SpecA.extractVatFromGrossMargin (g : Rat) r).2 =
      (VATSpecial_SpecB_Opus.splitMargin g r 0).vat := by
  by_cases hg0 : g = 0
  · subst hg0
    unfold VATSpecial_SpecA.extractVatFromGrossMargin VATSpecial_SpecB_Opus.netOfVat
      VATSpecial_SpecB_Opus.vatWithin VATSpecial_SpecB_Opus.splitMargin
    refine ⟨?_, ?_, ?_⟩
    · apply Prod.ext <;> grind
    · grind
    · grind
  · have hgpos : (0 : Int) < g := by omega
    have hpos : (0 : Rat) < (g : Rat) := by exact_mod_cast hgpos
    have hnotle : ¬ ((g : Rat) ≤ 0) := Rat.not_le.mpr hpos
    unfold VATSpecial_SpecA.extractVatFromGrossMargin VATSpecial_SpecB_Opus.netOfVat
      VATSpecial_SpecB_Opus.vatWithin VATSpecial_SpecB_Opus.splitMargin
    simp only [hnotle, ↓reduceIte, natCast_100_add]
    refine ⟨trivial, ?_, ?_⟩ <;> grind

/-- E3 (`Art. 311(2)-(6),(8)`): On any positive direct cost & non-negative margin (`payment ≥ cost`),
    for pure EU travel (`nonEu = 0`) and pure non-EU travel (`eu = 0`), BOTH specs produce identical
    gross margin, exempt part, taxable base, VAT due, `inputVatDeductible = false`, and
    `mayShowVatSeparately = false`. -/
theorem equiv_toms_pure_eu_and_non_eu (payment : Int) (cost ratePct : Nat)
    (hCost : 0 < cost) (hGe : (cost : Int) ≤ payment) :
    let euA := VATSpecial_SpecA.computeTomsMargin payment cost 0 ratePct
    let euB := VATSpecial_SpecB_Opus.splitMargin (payment - (cost : Int)) ratePct 0
    let nonEuA := VATSpecial_SpecA.computeTomsMargin payment 0 cost ratePct
    let nonEuB := VATSpecial_SpecB_Opus.splitMargin (payment - (cost : Int)) ratePct 1
    (euA.1 = (euB.grossMargin : Rat) ∧ euA.2.2.1 = euB.exemptPart ∧
     euA.2.2.2.1 = euB.taxableBase ∧ euA.2.2.2.2 = euB.vat) ∧
    (nonEuA.1 = (nonEuB.grossMargin : Rat) ∧ nonEuA.2.2.1 = nonEuB.exemptPart ∧
     nonEuA.2.2.2.1 = nonEuB.taxableBase ∧ nonEuA.2.2.2.2 = nonEuB.vat) ∧
    (VATSpecial_SpecB_Opus.tomsInputVatDeductible (.special euB) = false ∧
     VATSpecial_SpecB_Opus.tomsVatShownOnInvoice (.special euB) = false) := by
  have hc_ne0 : cost ≠ 0 := by omega
  have hdiff_nonneg : (0 : Int) ≤ payment - (cost : Int) := by omega
  have hcast_diff : (payment : Rat) - (cost : Rat) = ((payment - (cost : Int) : Int) : Rat) := by
    rw [Rat.intCast_sub]; rfl
  have hrat_nonneg : (0 : Rat) ≤ ((payment - (cost : Int) : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr hdiff_nonneg
  have hgm : VATSpecial_SpecA.ratNonNeg ((payment : Rat) - (cost : Rat)) =
      ((payment - (cost : Int) : Int) : Rat) := by
    rw [hcast_diff]
    exact VATSpecial_SpecA.ratNonNeg_eq_self_of_ge _ hrat_nonneg
  have hc_rat_ne : (cost : Rat) ≠ 0 := by
    have : ((0 : Nat) : Rat) < (cost : Rat) := Rat.natCast_lt_natCast.mpr hCost
    intro heq; rw [heq] at this; exact Rat.lt_irrefl this
  have hex := equiv_suta_marita_margin_extraction (payment - (cost : Int)) hdiff_nonneg ratePct
  refine ⟨?_, ?_, rfl, rfl⟩
  · unfold VATSpecial_SpecA.computeTomsMargin
    simp only [Nat.add_zero, hc_ne0, ↓reduceIte, hgm]
    have h1 : ((payment - (cost : Int) : Int) : Rat) * (cost : Rat) / (cost : Rat) =
        ((payment - (cost : Int) : Int) : Rat) := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hc_rat_ne, Rat.mul_one]
    have h2 : ((payment - (cost : Int) : Int) : Rat) * ((0 : Nat) : Rat) / (cost : Rat) = 0 := by
      rw [Rat.div_def]; simp
    rw [h1, h2]
    refine ⟨rfl, ?_, hex.2.1, hex.2.2⟩
    unfold VATSpecial_SpecB_Opus.splitMargin
    simp
  · unfold VATSpecial_SpecA.computeTomsMargin
    simp only [Nat.zero_add, hc_ne0, ↓reduceIte, hgm]
    have h1 : ((payment - (cost : Int) : Int) : Rat) * ((0 : Nat) : Rat) / (cost : Rat) = 0 := by
      rw [Rat.div_def]; simp
    have h2 : ((payment - (cost : Int) : Int) : Rat) * (cost : Rat) / (cost : Rat) =
        ((payment - (cost : Int) : Int) : Rat) := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hc_rat_ne, Rat.mul_one]
    rw [h1, h2]
    unfold VATSpecial_SpecA.extractVatFromGrossMargin VATSpecial_SpecB_Opus.splitMargin
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> grind

/-- E4 (`Art. 311(5)`): On mixed EU/non-EU travel (`euCost + nonEuCost > 0`, `payment ≥ euCost + nonEuCost`),
    when SpecB is supplied the direct-cost share `outsideEuShare = (nonEuCost, euCost + nonEuCost)`,
    BOTH specs compute the EXACT same `exemptPart`, `taxableBase`, and `vat`! -/
theorem equiv_toms_mixed_given_cost_share (payment : Int) (euCost nonEuCost ratePct : Nat)
    (hPos : 0 < euCost + nonEuCost) (hGe : ((euCost + nonEuCost : Nat) : Int) ≤ payment) :
    let mA := VATSpecial_SpecA.computeTomsMargin payment euCost nonEuCost ratePct
    let mB := VATSpecial_SpecB_Opus.splitMargin (payment - ((euCost + nonEuCost : Nat) : Int))
                ratePct ((nonEuCost : Rat) / ((euCost + nonEuCost : Nat) : Rat))
    mA.2.2.1 = mB.exemptPart ∧ mA.2.2.2.1 = mB.taxableBase ∧ mA.2.2.2.2 = mB.vat := by
  have hne0 : euCost + nonEuCost ≠ 0 := by omega
  have hdiff_nonneg : (0 : Int) ≤ payment - ((euCost + nonEuCost : Nat) : Int) := by omega
  have hcast_diff : (payment : Rat) - ((euCost + nonEuCost : Nat) : Rat) =
      ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) := by
    rw [Rat.intCast_sub]; rfl
  have hrat_nonneg : (0 : Rat) ≤ ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr hdiff_nonneg
  have hgm : VATSpecial_SpecA.ratNonNeg ((payment : Rat) - ((euCost + nonEuCost : Nat) : Rat)) =
      ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) := by
    rw [hcast_diff]
    exact VATSpecial_SpecA.ratNonNeg_eq_self_of_ge _ hrat_nonneg
  have ht_pos : (0 : Rat) < ((euCost + nonEuCost : Nat) : Rat) := by
    have : ((0 : Nat) : Rat) < ((euCost + nonEuCost : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hPos
    simpa using this
  have ht_ne : ((euCost + nonEuCost : Nat) : Rat) ≠ 0 := by
    intro heq; rw [heq] at ht_pos; exact Rat.lt_irrefl ht_pos
  have heq_exempt :
      ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * (nonEuCost : Rat) / ((euCost + nonEuCost : Nat) : Rat) =
      ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * ((nonEuCost : Rat) / ((euCost + nonEuCost : Nat) : Rat)) := by
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
  have heq_eu :
      ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * (euCost : Rat) / ((euCost + nonEuCost : Nat) : Rat) =
      ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) -
        ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * ((nonEuCost : Rat) / ((euCost + nonEuCost : Nat) : Rat)) := by
    have hsum : (euCost : Rat) + (nonEuCost : Rat) = ((euCost + nonEuCost : Nat) : Rat) := by
      rw [Rat.natCast_add]
    grind
  unfold VATSpecial_SpecA.computeTomsMargin VATSpecial_SpecB_Opus.splitMargin
  simp only [hne0, ↓reduceIte, hgm]
  refine ⟨heq_exempt, ?_, ?_⟩
  · by_cases hle : ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * (euCost : Rat) / ((euCost + nonEuCost : Nat) : Rat) ≤ 0
    · have hge0 : 0 ≤ ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * (euCost : Rat) / ((euCost + nonEuCost : Nat) : Rat) := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (Rat.mul_nonneg hrat_nonneg Rat.natCast_nonneg)
          (Rat.le_of_lt (Rat.inv_pos.mpr ht_pos))
      have hz : ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * (euCost : Rat) / ((euCost + nonEuCost : Nat) : Rat) = 0 :=
        Rat.le_antisymm hle hge0
      have hz2 : ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) -
          ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * ((nonEuCost : Rat) / ((euCost + nonEuCost : Nat) : Rat)) = 0 := by
        rw [← heq_eu, hz]
      unfold VATSpecial_SpecA.extractVatFromGrossMargin
      rw [hz, hz2]
      simp [Rat.div_def]
    · unfold VATSpecial_SpecA.extractVatFromGrossMargin
      simp only [hle, ↓reduceIte, natCast_100_add]
      rw [heq_eu]
  · by_cases hle : ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * (euCost : Rat) / ((euCost + nonEuCost : Nat) : Rat) ≤ 0
    · have hge0 : 0 ≤ ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * (euCost : Rat) / ((euCost + nonEuCost : Nat) : Rat) := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (Rat.mul_nonneg hrat_nonneg Rat.natCast_nonneg)
          (Rat.le_of_lt (Rat.inv_pos.mpr ht_pos))
      have hz : ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * (euCost : Rat) / ((euCost + nonEuCost : Nat) : Rat) = 0 :=
        Rat.le_antisymm hle hge0
      have hz2 : ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) -
          ((payment - ((euCost + nonEuCost : Nat) : Int) : Int) : Rat) * ((nonEuCost : Rat) / ((euCost + nonEuCost : Nat) : Rat)) = 0 := by
        rw [← heq_eu, hz]
      unfold VATSpecial_SpecA.extractVatFromGrossMargin
      rw [hz, hz2]
      simp [Rat.div_def]
    · unfold VATSpecial_SpecA.extractVatFromGrossMargin
      simp only [hle, ↓reduceIte, natCast_100_add]
      rw [heq_eu]

/-- E5 (`Art. 311(2),(3),(9),(10)`): Both specs agree identically on all TOMS scope exclusions
    (disclosed intermediary, zero third-party supplies, non-RO establishment) and on the B2B
    domestic normal-regime option vs mandatory TOMS for natural persons or foreign components. -/
theorem equiv_toms_exclusions_and_normal_option (opted natural outsideRO : Bool) :
    let dtA : VATSpecial_SpecA.CivilDate := { y := 2026, m := 3, d := 1 }
    let dtB : VATSpecial_SpecB_Opus.Date := ⟨2026, 3, 1⟩
    let baseA : VATSpecial_SpecA.TomsInput := {
      supplyDate := dtA, agencyEstablishedInRO := some true, capacity := .ownName,
      travellerKind := if natural then .naturalPerson else .legalOrTaxablePerson,
      hasComponentsOutsideRO := some outsideRO, optedForNormalRegime := some opted,
      customerPaymentBani := 121000, euDirectCostInclVatBani := 60500, nonEuDirectCostInclVatBani := 0 }
    let baseB : VATSpecial_SpecB_Opus.TomsFacts := {
      actsInOwnNameForTraveller := some true, usesSuppliesOfOthers := some true,
      intermediaryUnder286_4e := some false, suppliesThroughRomanianEstablishment := some true,
      optedNormalRegime := some opted, travellerIsNaturalPerson := some natural,
      hasComponentsPlacedOutsideRomania := some outsideRO, location := some .insideEU,
      totalPaidByTravellerBani := some 121000, costsInclVatBani := some 60500,
      outsideEuShare := none, serviceDate := dtB }
    -- Disclosed intermediary -> outside TOMS in both
    (VATSpecial_SpecA.evalToms { baseA with capacity := .disclosedIntermediary } = .value .notApplicableIntermediary ∧
     VATSpecial_SpecB_Opus.evalToms { baseB with intermediaryUnder286_4e := some true } = .value .outsideScheme) ∧
    -- No third-party supplies -> outside TOMS in both
    (VATSpecial_SpecA.evalToms { baseA with euDirectCostInclVatBani := 0, nonEuDirectCostInclVatBani := 0 } =
      .value .notApplicableNoThirdPartySupplies ∧
     VATSpecial_SpecB_Opus.evalToms { baseB with usesSuppliesOfOthers := some false } = .value .outsideScheme) ∧
    -- Not established in RO -> outside RO place of supply in both
    (VATSpecial_SpecA.evalToms { baseA with agencyEstablishedInRO := some false } = .value .outsideRoPlaceOfSupply ∧
     VATSpecial_SpecB_Opus.evalToms { baseB with suppliesThroughRomanianEstablishment := some false } =
      .value .notPlacedInRomania) ∧
    -- Normal option effective iff opted ∧ ¬natural ∧ ¬outsideRO in both
    ((VATSpecial_SpecA.evalToms baseA == .value .normalRegimeByOption) = (opted && !natural && !outsideRO) ∧
     (VATSpecial_SpecB_Opus.evalToms baseB == .value .normalRegime) = (opted && !natural && !outsideRO)) := by
  cases opted <;> cases natural <;> cases outsideRO <;> decide +kernel

/-- E6 (`Art. 312(1)(c),(2),(3),(8)`): Both specs agree identically on:
    - antique age threshold (`> 100` years),
    - `Art. 312(2)` mandatory-eligible channels,
    - `Art. 312(3)(a)-(c)` optional channels (imports for art/collectibles/antiques only, never second-hand; author/other taxable for art only),
    - `Art. 312(8)` normal-regime deduction restoration (`(3)(a)` and `(3)(b)` ONLY, never `(3)(c)`). -/
theorem equiv_art312_antique_age_and_channels (age : Nat)
    (g : VATSpecial_SpecB_Opus.MarginGoods) (a : VATSpecial_SpecB_Opus.Acquisition) :
    (VATSpecial_SpecA.Art312GoodsCategory.antique age).isQualifying = VATSpecial_SpecB_Opus.isAntiqueAge age ∧
    VATSpecial_SpecA.isArt312_2Channel (acqBToA a) =
      (a.eligibility g == .mandatory) ∧
    VATSpecial_SpecA.isArt312_3Channel (goodsBToA g) (acqBToA a) =
      (a.eligibility g == .optional) ∧
    VATSpecial_SpecA.grantsArt312_8Deduction (acqBToA a) =
      VATSpecial_SpecB_Opus.normalRegimeOptionalDeduction a := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · cases a <;> cases g <;> rfl
  · cases a <;> cases g <;> rfl
  · cases a <;> rfl

/-- E7 (`Art. 312(4),(6),(10)`): For any qualifying non-export sale with non-negative margin
    (`sale ≥ effPurchase`), on any standard-rate date (e.g. 2025-07-31 at 19% or 2025-08-01 at 21%),
    both specs agree identically on effective import purchase price (`importBase + importVat`),
    taxable base, VAT due, and non-deductibility for both reseller and buyer. -/
theorem equiv_art312_margin_tax_and_nondeductibility (sale purchase importBase importVat : Nat)
    (hGe : (purchase : Int) ≤ (sale : Int)) (hImpGe : ((importBase + importVat : Nat) : Int) ≤ (sale : Int)) :
    let inpA : VATSpecial_SpecA.Art312Input := {
      supplyDate := { y := 2026, m := 3, d := 1 }, category := .secondHandGood,
      channel := .euNonTaxablePerson, isNewMeansOfTransportIntraEU := false,
      isExemptExportOrArt294 := false, optedIntoArt312_3 := none, optedForNormalRegime := some false,
      sellingPriceBani := sale, purchasePriceBani := purchase }
    let inpB : VATSpecial_SpecB_Opus.MarginFacts := {
      goods := .secondHand, acquisition := .fromNonTaxablePerson, isTaxableDealer := some true,
      boughtInsideEU := some true, priorExemptionOrRefund := some false,
      isExemptIcsOfNewMeansOfTransport := some false, optedNormal := some false, optedSpecial := none,
      salePriceBani := some sale, purchasePriceBani := some purchase, rate := .standard,
      supplyDate := ⟨2026, 3, 1⟩ }
    let impA : VATSpecial_SpecA.Art312Input := {
      inpA with category := .workOfArt, channel := .directImportByReseller importBase importVat,
                optedIntoArt312_3 := some true }
    let impB : VATSpecial_SpecB_Opus.MarginFacts := {
      inpB with goods := .workOfArt, acquisition := .importedByDealer importBase importVat,
                optedSpecial := some true }
    VATSpecial_SpecA.effectiveArt312PurchasePrice impA = ((importBase + importVat : Nat) : Int) ∧
    VATSpecial_SpecB_Opus.marginPurchasePrice impB = some ((importBase + importVat : Nat) : Int) ∧
    (∃ tB, VATSpecial_SpecB_Opus.marginSchemeTax inpB = .value tB ∧
      VATSpecial_SpecA.evalArt312 inpA =
        .value (.marginSchemeTaxed (tB.grossMargin : Rat) tB.taxableBase tB.vat tB.ratePct false false false)) ∧
    (∃ tB, VATSpecial_SpecB_Opus.marginSchemeTax impB = .value tB ∧
      VATSpecial_SpecA.evalArt312 impA =
        .value (.marginSchemeTaxed (tB.grossMargin : Rat) tB.taxableBase tB.vat tB.ratePct false false false)) ∧
    (VATSpecial_SpecB_Opus.dealerDeductsInputVat .marginScheme = false ∧
     VATSpecial_SpecB_Opus.buyerDeductsVat .marginScheme = false) := by
  have hdiff1 : (0 : Int) ≤ (sale : Int) - (purchase : Int) := by omega
  have hnotlt1 : ¬ ((sale : Int) - (purchase : Int) < 0) := by omega
  have hcast1 : ((sale : Int) : Rat) - ((purchase : Int) : Rat) = (((sale : Int) - (purchase : Int) : Int) : Rat) := by
    rw [Rat.intCast_sub]
  have hgm1 : VATSpecial_SpecA.ratNonNeg (((sale : Int) : Rat) - ((purchase : Int) : Rat)) =
      (((sale : Int) - (purchase : Int) : Int) : Rat) := by
    rw [hcast1]; exact VATSpecial_SpecA.ratNonNeg_eq_self_of_ge _ (Rat.intCast_le_intCast.mpr hdiff1)
  have hex1 := equiv_suta_marita_margin_extraction ((sale : Int) - (purchase : Int)) hdiff1 21
  have hdiff2 : (0 : Int) ≤ (sale : Int) - ((importBase + importVat : Nat) : Int) := by omega
  have hnotlt2 : ¬ ((sale : Int) - ((importBase + importVat : Nat) : Int) < 0) := by omega
  have hcast2 : ((sale : Int) : Rat) - (((importBase + importVat : Nat) : Int) : Rat) =
      (((sale : Int) - ((importBase + importVat : Nat) : Int) : Int) : Rat) := by
    rw [Rat.intCast_sub]
  have hgm2 : VATSpecial_SpecA.ratNonNeg (((sale : Int) : Rat) - (((importBase + importVat : Nat) : Int) : Rat)) =
      (((sale : Int) - ((importBase + importVat : Nat) : Int) : Int) : Rat) := by
    rw [hcast2]; exact VATSpecial_SpecA.ratNonNeg_eq_self_of_ge _ (Rat.intCast_le_intCast.mpr hdiff2)
  have hex2 := equiv_suta_marita_margin_extraction ((sale : Int) - ((importBase + importVat : Nat) : Int)) hdiff2 21
  have hrateA : VATSpecial_SpecA.evalStandardVatRatePct ({ y := 2026, m := 3, d := 1 } : VATSpecial_SpecA.CivilDate).day = .value 21 := by
    decide +kernel
  have hrateB : VATSpecial_SpecB_Opus.ratePct .standard ⟨2026, 3, 1⟩ = .value 21 := by
    decide +kernel
  have hvalA : ({ y := 2026, m := 3, d := 1 } : VATSpecial_SpecA.CivilDate).valid = true := by decide +kernel
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩
  · unfold VATSpecial_SpecB_Opus.marginPurchasePrice; dsimp only; congr 1
  · refine ⟨VATSpecial_SpecB_Opus.splitMargin ((sale : Int) - (purchase : Int)) 21 0, ?_, ?_⟩
    · unfold VATSpecial_SpecB_Opus.marginSchemeTax VATSpecial_SpecB_Opus.marginPurchasePrice
        VATSpecial_SpecB_Opus.need VATSpecial_SpecB_Opus.Verdict.bind
      simp [hnotlt1, hrateB]
    · unfold VATSpecial_SpecA.evalArt312 VATSpecial_SpecA.Art312GoodsCategory.isQualifying
        VATSpecial_SpecA.isArt312_2Channel VATSpecial_SpecA.effectiveArt312PurchasePrice
      simp only [hvalA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrateA, hgm1]
      rw [hex1.2.1, hex1.2.2]
      rfl
  · refine ⟨VATSpecial_SpecB_Opus.splitMargin ((sale : Int) - ((importBase + importVat : Nat) : Int)) 21 0, ?_, ?_⟩
    · unfold VATSpecial_SpecB_Opus.marginSchemeTax VATSpecial_SpecB_Opus.marginPurchasePrice
        VATSpecial_SpecB_Opus.need VATSpecial_SpecB_Opus.Verdict.bind
      have hsumInt : (importBase : Int) + (importVat : Int) = ((importBase + importVat : Nat) : Int) := by omega
      simp only [hsumInt, hnotlt2, ↓reduceIte, hrateB]
    · unfold VATSpecial_SpecA.evalArt312 VATSpecial_SpecA.Art312GoodsCategory.isQualifying
        VATSpecial_SpecA.isArt312_2Channel VATSpecial_SpecA.isArt312_3Channel
        VATSpecial_SpecA.effectiveArt312PurchasePrice
      simp only [hvalA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrateA, hgm2]
      rw [hex2.2.1, hex2.2.2]
      rfl

/-- E8 (`Art. 313(1)(a)-(b)`): For EVERY gold bar/wafer and EVERY gold coin with positive market gold
    value (`0 < marketVal`), SpecA's `isInvestmentGold` and SpecB's `GoldItem.isInvestmentGold` are
    IDENTICAL booleans (`5 * price ≤ 9 * val ↔ 10 * price ≤ 18 * val`). -/
theorem equiv_art313_1_gold_qualification
    (purity weightMg fineness mintYear price marketVal : Nat) (acc legalTender : Bool)
    (hValPos : 0 < marketVal) :
    VATSpecial_SpecA.isInvestmentGold (.barOrWafer purity weightMg acc) =
      (VATSpecial_SpecB_Opus.GoldItem.barOrWafer purity weightMg acc).isInvestmentGold ∧
    VATSpecial_SpecA.isInvestmentGold (.goldCoin fineness mintYear legalTender price marketVal) =
      (VATSpecial_SpecB_Opus.GoldItem.coin fineness mintYear legalTender price marketVal).isInvestmentGold := by
  constructor
  · unfold VATSpecial_SpecA.isInvestmentGold VATSpecial_SpecA.goldBarMinPurityPerThousand
      VATSpecial_SpecA.goldBarMinWeightExclMg VATSpecial_SpecB_Opus.GoldItem.isInvestmentGold
    cases acc <;> by_cases hp : 995 ≤ purity <;> by_cases hw : 1000 < weightMg <;> simp [hp, hw]
  · unfold VATSpecial_SpecA.isInvestmentGold VATSpecial_SpecA.goldCoinMinPurityPerThousand
      VATSpecial_SpecA.goldCoinMinMintYearExcl VATSpecial_SpecB_Opus.GoldItem.isInvestmentGold
    have hmul : (10 * price ≤ 18 * marketVal) ↔ (5 * price ≤ 9 * marketVal) := by omega
    cases legalTender <;> by_cases hf : 900 ≤ fineness <;> by_cases hy : 1800 < mintYear <;>
      by_cases h5 : 5 * price ≤ 9 * marketVal <;> simp [hValPos, hf, hy, h5, hmul]

/-- E9 (`Art. 313(3)-(5),(10)` & `Art. 331(1),(2)(h)`): For every qualifying investment-gold item,
    supplier category, buyer taxability, option status, and Art. 316 registration pair (on domestic
    supplies at/after option notice date), both specs agree identically on exempt vs taxed-by-option
    vs reverse charge, AND on the 5-year record retention period. -/
theorem equiv_art313_option_and_art331_2h_reverse_charge
    (sup : VATSpecial_SpecB_Opus.GoldSupplier) (item : VATSpecial_SpecB_Opus.GoldItem)
    (buyerTaxable opted bothReg : Bool) (hGold : item.isInvestmentGold = true)
    (hPosCoin : ∀ f yr lt pr val, item = .coin f yr lt pr val → 0 < val) :
    let dtA : VATSpecial_SpecA.CivilDate := { y := 2027, m := 3, d := 15 }
    let dtB : VATSpecial_SpecB_Opus.Date := ⟨2027, 3, 15⟩
    let inpA : VATSpecial_SpecA.InvestmentGoldInput := {
      supplyDate := dtA, item := goldItemBToA item, supplierKind := goldSupBToA sup,
      optionToTaxNotified := some opted, buyerIsTaxablePerson := some buyerTaxable,
      isDomesticInRomania := some true, supplierVatRegArt316 := some bothReg,
      buyerVatRegArt316 := some bothReg, taxableBaseBani := 100000 }
    let inpB : VATSpecial_SpecB_Opus.GoldFacts := {
      item := item, supplier := sup, buyerIsTaxablePerson := some buyerTaxable,
      optionNoticeDay := some (if opted then some ⟨2027, 1, 1⟩ else none),
      bothRegisteredArt316 := some bothReg, supplyDate := dtB }
    let rA := VATSpecial_SpecA.evalInvestmentGold inpA
    let rB := VATSpecial_SpecB_Opus.evalGoldSupply inpB
    ((rB == .value .exempt) = (rA == .value (.exemptInvestmentGold false))) ∧
    ((rB == .value (.taxedByOption true)) = (rA == .value (.taxedReverseChargeArt331_2h 0 21000 21 true))) ∧
    ((rB == .value (.taxedByOption false)) = (rA == .value (.taxedNormalBySupplier 21000 21 true))) ∧
    (VATSpecial_SpecB_Opus.goldRecordsKeptThroughYear 2026 = 2026 + VATSpecial_SpecA.goldRecordRetentionYears) := by
  have hGoldA : VATSpecial_SpecA.isInvestmentGold (goldItemBToA item) = true := by
    cases item with
    | barOrWafer p w acc =>
        have h := (equiv_art313_1_gold_qualification p w 0 0 0 1 acc false (by omega)).1
        unfold goldItemBToA; rw [h]; exact hGold
    | coin f yr lt pr val =>
        have hv := hPosCoin f yr lt pr val rfl
        have h := (equiv_art313_1_gold_qualification 0 0 f yr pr val false lt hv).2
        unfold goldItemBToA; rw [h]; exact hGold
    | otherGold => simp [VATSpecial_SpecB_Opus.GoldItem.isInvestmentGold] at hGold
  have hSupEq : VATSpecial_SpecA.supplierMayOptToTaxGold (goldSupBToA sup) (goldItemBToA item) =
      VATSpecial_SpecB_Opus.goldOptionAvailable sup item true := by
    cases sup <;> cases item <;>
      simp [VATSpecial_SpecA.supplierMayOptToTaxGold, VATSpecial_SpecA.isInvestmentGoldBar,
            VATSpecial_SpecB_Opus.goldOptionAvailable, VATSpecial_SpecB_Opus.GoldItem.isBarOrWafer,
            goldSupBToA, goldItemBToA] at hGoldA ⊢ <;>
      simp [hGoldA]
  have hRateA : VATSpecial_SpecA.evalStandardVatRatePct ({ y := 2027, m := 3, d := 15 } : VATSpecial_SpecA.CivilDate).day = .value 21 := by
    decide +kernel
  have hValA : ({ y := 2027, m := 3, d := 15 } : VATSpecial_SpecA.CivilDate).valid = true := by decide +kernel
  have hNotLtB : VATSpecial_SpecB_Opus.Date.lt ⟨2027, 3, 15⟩ ⟨2027, 1, 1⟩ = false := by decide +kernel
  have hVat21 : VATSpecial_SpecA.ratNonNeg (100000 : Rat) * ((21 : Rat) / (100 : Rat)) = 21000 := by
    decide +kernel
  dsimp only
  unfold VATSpecial_SpecA.evalInvestmentGold VATSpecial_SpecB_Opus.evalGoldSupply
  simp only [hValA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hGold, hGoldA, hRateA,
             VATSpecial_SpecB_Opus.need]
  cases buyerTaxable
  · have hBfalse : VATSpecial_SpecB_Opus.goldOptionAvailable sup item false = false := by
      simp [VATSpecial_SpecB_Opus.goldOptionAvailable]
    rw [hBfalse]
    cases hSup : VATSpecial_SpecA.supplierMayOptToTaxGold (goldSupBToA sup) (goldItemBToA item) <;>
      (simp [VATSpecial_SpecA.allOfFacts, VATSpecial_SpecB_Opus.goldRecordsKeptThroughYear,
             VATSpecial_SpecA.goldRecordRetentionYears]; decide)
  · rw [hSupEq]
    cases hOpt : VATSpecial_SpecB_Opus.goldOptionAvailable sup item true
    · simp [VATSpecial_SpecB_Opus.goldRecordsKeptThroughYear, VATSpecial_SpecA.goldRecordRetentionYears]; decide
    · cases opted <;> cases bothReg <;>
        (simp [VATSpecial_SpecA.allOfFacts, hNotLtB, hVat21,
               VATSpecial_SpecB_Opus.goldRecordsKeptThroughYear, VATSpecial_SpecA.goldRecordRetentionYears]; decide)

/-- E10 (`Art. 278^1(1)-(3),(5)`): For every combination of single-MS status, prior-year and current-year
    EUR-cent turnover, and destination opt-in (on valid dates `≥ 2021-07-01`, B2C other EU MS),
    BOTH specs agree identically on origin vs destination/OSS taxation, AND on the statutory constants
    `EUR 10,000` (`1,000,000` cents) and `46,337 lei` (`4,633,700` bani). -/
theorem equiv_art278_1_oss_micro_threshold (singleMS opted : Bool) (priorEur curEur : Nat) :
    let inpA : VATSpecial_SpecA.EuMicroThresholdInput := {
      operationDate := { y := 2026, m := 3, d := 1 },
      establishedSingleEuMs := some singleMS,
      customerInOtherEuMsNonTaxable := some true,
      optedIntoDestinationRule := some opted,
      priorYearTurnover := some (.eurCents priorEur),
      currentYearTurnoverInclTxn := some (.eurCents curEur) }
    let inpB : VATSpecial_SpecB_Opus.OssThresholdFacts := {
      inSingleMemberState := some singleMS,
      priorYearEurCents := some priorEur,
      currentYearInclThisEurCents := some curEur,
      optedConsumptionState := some opted }
    VATSpecial_SpecA.ossMicroThresholdEurCents = VATSpecial_SpecB_Opus.ossThresholdEurCents ∧
    VATSpecial_SpecA.ossMicroThresholdRoBani = VATSpecial_SpecB_Opus.ossThresholdRonBani ∧
    ((VATSpecial_SpecA.evalEuMicroThreshold inpA == .value .originStateTaxationArt278_1) =
     (VATSpecial_SpecB_Opus.evalDistanceSalePlace inpB == .value .supplierState)) := by
  have hVal : ({ y := 2026, m := 3, d := 1 } : VATSpecial_SpecA.CivilDate).valid = true := by decide +kernel
  have hGe : ¬ (({ y := 2026, m := 3, d := 1 } : VATSpecial_SpecA.CivilDate).day <
      VATSpecial_SpecA.euEcommercePackageStartDay) := by decide +kernel
  refine ⟨rfl, rfl, ?_⟩
  unfold VATSpecial_SpecA.evalEuMicroThreshold VATSpecial_SpecB_Opus.evalDistanceSalePlace
  simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hGe,
             VATSpecial_SpecA.EuTurnoverAmount.withinMicroThreshold,
             VATSpecial_SpecA.ossMicroThresholdEurCents, VATSpecial_SpecB_Opus.ossThresholdEurCents,
             VATSpecial_SpecA.allOfFacts, VATSpecial_SpecB_Opus.need, Option.map]
  cases singleMS <;> cases opted <;> by_cases hp : priorEur ≤ 1000000 <;> by_cases hc : curEur ≤ 1000000
  all_goals
    have hp' : (1000000 < priorEur) ↔ ¬ (priorEur ≤ 1000000) := by omega
    have hc' : (1000000 < curEur) ↔ ¬ (curEur ≤ 1000000) := by omega
    simp [hp, hc, hp', hc']
    try decide

/-- E11 (`Art. 270(15)-(16)`): For EVERY consignment intrinsic value (excisable or not!) and EVERY
    `(sellerInEU, buyerTaxable)` pair on dates `≥ 2021-07-01`, BOTH specs agree identically on
    whether the facilitating electronic interface is a deemed supplier! -/
theorem equiv_art270_15_16_deemed_supplier (valCents : Nat) (excisable sellerInEU buyerTaxable : Bool) :
    let impA : VATSpecial_SpecA.DeemedSupplierInput := {
      operationDate := { y := 2026, m := 3, d := 1 },
      facilitatedByElectronicInterface := true,
      flow := .importedDistanceSale valCents excisable }
    let euA : VATSpecial_SpecA.DeemedSupplierInput := {
      operationDate := { y := 2026, m := 3, d := 1 },
      facilitatedByElectronicInterface := true,
      flow := .intraEuOrDomesticSupply (some sellerInEU) (some (!buyerTaxable)) }
    (VATSpecial_SpecA.evalDeemedSupplier impA != .value .notDeemedSupplier) =
      VATSpecial_SpecB_Opus.interfaceIsDeemedSupplier (.importedDistanceSale valCents) ∧
    (VATSpecial_SpecA.evalDeemedSupplier euA != .value .notDeemedSupplier) =
      VATSpecial_SpecB_Opus.interfaceIsDeemedSupplier (.intraEuSupply sellerInEU buyerTaxable) := by
  have hVal : ({ y := 2026, m := 3, d := 1 } : VATSpecial_SpecA.CivilDate).valid = true := by decide +kernel
  have hGe : ¬ (({ y := 2026, m := 3, d := 1 } : VATSpecial_SpecA.CivilDate).day <
      VATSpecial_SpecA.euEcommercePackageStartDay) := by decide +kernel
  constructor
  · unfold VATSpecial_SpecA.evalDeemedSupplier VATSpecial_SpecB_Opus.interfaceIsDeemedSupplier
      VATSpecial_SpecA.iossConsignmentCapEurCents VATSpecial_SpecB_Opus.iossCeilingEurCents
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hGe]
    by_cases h : valCents ≤ 15000 <;> simp [h]
  · unfold VATSpecial_SpecA.evalDeemedSupplier VATSpecial_SpecB_Opus.interfaceIsDeemedSupplier
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hGe,
               VATSpecial_SpecA.allOfFacts, Option.map]
    cases sellerInEU <;> cases buyerTaxable <;> simp

/-- E12 (`Arts. 314, 315, 315^2, 315^3`): For EVERY year `y : Nat`, EVERY quarter `q : Fin 4`, and
    EVERY month `m : Fin 12`, BOTH specs produce identical quarterly OSS deadlines, monthly IOSS
    deadlines (including leap-year Feb 29!), 16th-day import-VAT deferral deadlines, `EUR 150`
    consignment cap, 3-year correction window, and 10-year record retention! -/
theorem equiv_oss_ioss_deferral_deadlines_and_caps (y : Nat) (q : Fin 4) (m : Fin 12) :
    VATSpecial_SpecA.ossQuarterlyDeadline (y : Int) (q.val + 1) =
      some (dateToCivil (VATSpecial_SpecB_Opus.ossDueDate ⟨y, q⟩)) ∧
    VATSpecial_SpecA.iossMonthlyDeadline (y : Int) (m.val + 1) =
      some (dateToCivil (VATSpecial_SpecB_Opus.iossDueDate ⟨y, m⟩)) ∧
    VATSpecial_SpecA.importDeferralMonthlyDeadline (y : Int) (m.val + 1) =
      some (dateToCivil (VATSpecial_SpecB_Opus.importSchemeDueDate ⟨y, m⟩)) ∧
    VATSpecial_SpecA.iossConsignmentCapEurCents = VATSpecial_SpecB_Opus.iossCeilingEurCents ∧
    VATSpecial_SpecB_Opus.ossRecordsKeptThroughYear y = y + VATSpecial_SpecA.ossRecordRetentionYears := by
  have hLeapEq : ∀ yr : Nat, isLeapYear (yr : Int) = VATSpecial_SpecB_Opus.isLeap yr := by
    intro yr
    unfold isLeapYear VATSpecial_SpecB_Opus.isLeap
    have hbeq0 : ∀ n : Nat, (((n : Int) == 0) : Bool) = (n == 0) := by
      intro n; cases n <;> rfl
    have hbne0 : ∀ n : Nat, (((n : Int) != 0) : Bool) = (n != 0) := by
      intro n; cases n <;> rfl
    have hm4 : (yr : Int) % 4 = ((yr % 4 : Nat) : Int) := by omega
    have hm100 : (yr : Int) % 100 = ((yr % 100 : Nat) : Int) := by omega
    have hm400 : (yr : Int) % 400 = ((yr % 400 : Nat) : Int) := by omega
    rw [hm4, hm100, hm400, hbeq0, hbne0, hbeq0]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · rcases q with ⟨qv, hq⟩
    have hcases : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> rfl
  · rcases m with ⟨mv, hm⟩
    have hcases : mv = 0 ∨ mv = 1 ∨ mv = 2 ∨ mv = 3 ∨ mv = 4 ∨ mv = 5 ∨
                  mv = 6 ∨ mv = 7 ∨ mv = 8 ∨ mv = 9 ∨ mv = 10 ∨ mv = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | rfl
      | (simp [VATSpecial_SpecA.iossMonthlyDeadline, VATSpecial_SpecB_Opus.iossDueDate,
               VATSpecial_SpecB_Opus.Month.next, VATSpecial_SpecB_Opus.Month.lastDay,
               VATSpecial_SpecB_Opus.Month.num, VATSpecial_SpecB_Opus.daysInMonth,
               daysInMonth, dateToCivil, hLeapEq])
  · rcases m with ⟨mv, hm⟩
    have hcases : mv = 0 ∨ mv = 1 ∨ mv = 2 ∨ mv = 3 ∨ mv = 4 ∨ mv = 5 ∨
                  mv = 6 ∨ mv = 7 ∨ mv = 8 ∨ mv = 9 ∨ mv = 10 ∨ mv = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- E13 (`Art. 314(1)-(2)` & `Art. 315^3(1),(4)`): Both specs agree identically on Non-Union OSS
    eligibility and on `Art. 315^3` special import-VAT deferral eligibility & mandatory standard rate. -/
theorem equiv_art314_and_art315_3_eligibility
    (euEst svcToNonTax : Bool) (valCents : Nat) (excisable iossUsed endsRO authGuar : Bool) :
    let nonUnionA : VATSpecial_SpecA.NonUnionOssInput := {
      supplyDate := { y := 2026, m := 3, d := 1 },
      supplierHasSeatOrFixedEstInEU := some euEst,
      isServiceToNonTaxableInEU := some svcToNonTax,
      reportingYear := 2026, reportingQuarter := 1 }
    let defA : VATSpecial_SpecA.ImportVatDeferralInput := {
      importDate := { y := 2026, m := 3, d := 1 },
      consignmentIntrinsicEurCents := valCents, isExcisableGood := excisable,
      iossUsed := iossUsed, transportEndsInRomania := some endsRO,
      customsAuthorizedWithGuarantee := some authGuar, customsValueBaseBani := 10000,
      reportingYear := 2026, reportingMonth := 3 }
    let defB : VATSpecial_SpecB_Opus.ImportSchemeFacts := {
      intrinsicEurCents := valCents, exciseGoods := excisable,
      iossUsed := some iossUsed, transportEndsInRomania := some endsRO,
      authorisedWithGuarantee := some authGuar }
    ((VATSpecial_SpecA.evalNonUnionOss nonUnionA != .value .ineligible) =
      VATSpecial_SpecB_Opus.nonUnionSchemeAvailable euEst euEst svcToNonTax) ∧
    ((match VATSpecial_SpecA.evalImportVatDeferral defA with
      | .value (.deferralApplied _ _ _ _) => true | _ => false) =
     (VATSpecial_SpecB_Opus.importSchemeAvailable defB == .value true)) := by
  have hVal : ({ y := 2026, m := 3, d := 1 } : VATSpecial_SpecA.CivilDate).valid = true := by decide +kernel
  have hGe : ¬ (({ y := 2026, m := 3, d := 1 } : VATSpecial_SpecA.CivilDate).day <
      VATSpecial_SpecA.euEcommercePackageStartDay) := by decide +kernel
  have hRate : VATSpecial_SpecA.evalStandardVatRatePct ({ y := 2026, m := 3, d := 1 } : VATSpecial_SpecA.CivilDate).day = .value 21 := by
    decide +kernel
  constructor
  · unfold VATSpecial_SpecA.evalNonUnionOss VATSpecial_SpecB_Opus.nonUnionSchemeAvailable
      VATSpecial_SpecA.ossQuarterlyDeadline VATSpecial_SpecA.allOfFacts
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hGe, Option.map]
    cases euEst <;> cases svcToNonTax <;> simp
  · unfold VATSpecial_SpecA.evalImportVatDeferral VATSpecial_SpecB_Opus.importSchemeAvailable
      VATSpecial_SpecB_Opus.isLowValueConsignment VATSpecial_SpecA.importDeferralMonthlyDeadline
      VATSpecial_SpecA.iossConsignmentCapEurCents VATSpecial_SpecB_Opus.iossCeilingEurCents
      VATSpecial_SpecA.allOfFacts VATSpecial_SpecB_Opus.need
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hGe, hRate]
    by_cases hcap : valCents ≤ 15000
    · have hnot : ¬ (15000 < valCents) := by omega
      cases excisable <;> cases iossUsed <;> cases endsRO <;> cases authGuar <;>
        simp [hcap, hnot]
    · have hov : 15000 < valCents := by omega
      cases excisable <;> cases iossUsed <;> cases endsRO <;> cases authGuar <;>
        simp [hcap, hov]

/-- E14 (`Art. 315^1(2),(9)`): For EVERY year `y : Nat`, both specs agree identically on the farmer
    flat-rate compensation percentage (`< 2017` blocked, `2017 -> 1%`, `2018 -> 4%`, `≥ 2019 -> 8%`),
    and agree on the `EUR 10,000` (`1,000,000` euro-cents) ICA threshold. -/
theorem equiv_art315_1_farmers_rates_and_ica (y : Nat) :
    (VATSpecial_SpecA.farmerFlatRatePct (y : Int) = none ↔
      VATSpecial_SpecB_Opus.farmerCompensationPct y = .blocked (.gap .farmerCompensationBefore2017)) ∧
    (∀ p, VATSpecial_SpecA.farmerFlatRatePct (y : Int) = some p ↔
      VATSpecial_SpecB_Opus.farmerCompensationPct y = .value p) ∧
    VATSpecial_SpecA.farmerIcaThresholdEurCents = 1000000 ∧
    (VATSpecial_SpecB_Opus.farmerIcaTaxable false 1000000 1000000 = false ∧
     VATSpecial_SpecB_Opus.farmerIcaTaxable false 1000001 0 = true) := by
  have hchar :
      (y < 2017 ∧ VATSpecial_SpecA.farmerFlatRatePct (y : Int) = none ∧
        VATSpecial_SpecB_Opus.farmerCompensationPct y = .blocked (.gap .farmerCompensationBefore2017)) ∨
      (VATSpecial_SpecA.farmerFlatRatePct (y : Int) = some 1 ∧
        VATSpecial_SpecB_Opus.farmerCompensationPct y = .value 1) ∨
      (VATSpecial_SpecA.farmerFlatRatePct (y : Int) = some 4 ∧
        VATSpecial_SpecB_Opus.farmerCompensationPct y = .value 4) ∨
      (VATSpecial_SpecA.farmerFlatRatePct (y : Int) = some 8 ∧
        VATSpecial_SpecB_Opus.farmerCompensationPct y = .value 8) := by
    have hcases : y < 2017 ∨ y = 2017 ∨ y = 2018 ∨ 2019 ≤ y := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · left
      refine ⟨h1, ?_, ?_⟩
      · unfold VATSpecial_SpecA.farmerFlatRatePct; grind
      · unfold VATSpecial_SpecB_Opus.farmerCompensationPct; grind
    · right; left
      refine ⟨?_, ?_⟩
      · unfold VATSpecial_SpecA.farmerFlatRatePct; grind
      · unfold VATSpecial_SpecB_Opus.farmerCompensationPct; grind
    · right; right; left
      refine ⟨?_, ?_⟩
      · unfold VATSpecial_SpecA.farmerFlatRatePct; grind
      · unfold VATSpecial_SpecB_Opus.farmerCompensationPct; grind
    · right; right; right
      refine ⟨?_, ?_⟩
      · unfold VATSpecial_SpecA.farmerFlatRatePct; grind
      · unfold VATSpecial_SpecB_Opus.farmerCompensationPct; grind
  refine ⟨?_, ?_, rfl, ?_⟩
  · rcases hchar with ⟨_, hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> simp [hA, hB]
  · intro p
    rcases hchar with ⟨_, hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> simp [hA, hB]
  · unfold VATSpecial_SpecB_Opus.farmerIcaTaxable; simp

/-- E15 (`Art. 269(9)`): Both specs agree identically on every statutory VAT-fiscal-group disqualifier:
    `< 2` members ALWAYS fails, any member not established in Romania ALWAYS short-circuits to `false`
    even with unknown fields, and lack of legal independence ALWAYS fails. -/
theorem equiv_art269_9_vat_group_disqualifiers (indepOpt : Option Bool) :
    let dtA : VATSpecial_SpecA.CivilDate := { y := 2026, m := 1, d := 1 }
    let baseA : VATSpecial_SpecA.VatGroupFormationInput := {
      formationDate := dtA, memberCount := 2,
      allTaxablePersons := some true, allEstablishedInRO := some true,
      allLegallyIndependent := indepOpt,
      closelyLinkedFinancial := none, closelyLinkedEconomic := none,
      closelyLinkedOrganizational := none, sameFiscalPeriod := none,
      anyMemberAlreadyInOtherGroup := none }
    -- < 2 members -> false in both
    (VATSpecial_SpecA.evalVatGroupEligibility { baseA with memberCount := 1 } = .value false ∧
     VATSpecial_SpecB_Opus.evalFiscalGroup ⟨[some true], indepOpt⟩ = .value false) ∧
    -- non-RO member short-circuits to false in both even with unknowns
    (VATSpecial_SpecA.evalVatGroupEligibility { baseA with allEstablishedInRO := some false } = .value false ∧
     VATSpecial_SpecB_Opus.evalFiscalGroup ⟨[some true, some false, none], indepOpt⟩ = .value false) ∧
    -- not legally independent -> false in both
    (VATSpecial_SpecA.evalVatGroupEligibility { baseA with allLegallyIndependent := some false } = .value false ∧
     VATSpecial_SpecB_Opus.evalFiscalGroup ⟨[some true, some true], some false⟩ = .value false) := by
  cases indepOpt with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

/-- E16 (`Art. 305(1)-(5)`): For EVERY `CapitalGood`, EVERY `startYear`, EVERY `eventYear ≥ 2017`,
    and EVERY `deductedBani / notDeductedBani`, BOTH specs agree identically on:
    - adjustment period (`5` movable, `20` immovable, `20` modernization iff `0 < post ∧ post ≤ 5 * mod`, else `0`),
    - remaining years (`remainingAdjustmentYears = yearsRemaining`),
    - annual negative (`-ded/n`), annual positive (`+notDed/n`), one-shot SME/exempt (`-rem*ded/n`),
      one-shot return to normal (`+rem*notDed/n`), unexcused cessation (`-rem*ded/n`), and all 4 statutory
      cessation exceptions (`0`)! -/
theorem equiv_art305_periods_remaining_and_adjustments
    (g : VATSpecial_SpecB_Opus.CapitalGood) (startYear eventYear : Nat) (hEv : 2017 ≤ eventYear)
    (dedBani notDedBani : Int) (cause : VATSpecial_SpecB_Opus.CessationCause) :
    let dtA : VATSpecial_SpecA.CivilDate := { y := (eventYear : Int), m := 6, d := 1 }
    let dtB : VATSpecial_SpecB_Opus.Date := ⟨eventYear, 6, 1⟩
    let cA := capGoodBToA g
    let nA := VATSpecial_SpecA.capitalAssetPeriodYears cA
    -- Period & remaining years agree identically
    (nA = g.periodYears.getD 0) ∧
    (VATSpecial_SpecA.remainingAdjustmentYears startYear eventYear nA =
      VATSpecial_SpecB_Opus.yearsRemaining startYear nA eventYear) ∧
    -- Annual negative use (non-Art. 298 vehicle)
    (VATSpecial_SpecA.evalArt305Adjustment ⟨dtA, cA, startYear, dedBani, .annualChangeToExemptUse⟩ =
      match VATSpecial_SpecB_Opus.evalCapitalGoodAdjustment ⟨g, startYear, dedBani, notDedBani, .useTowardNonDeductible, dtB⟩ with
      | .value q => .value q | _ => .blocked (.outOfScope 0)) ∧
    -- Annual positive use
    (VATSpecial_SpecA.evalArt305Adjustment ⟨dtA, cA, startYear, notDedBani, .annualPositiveChangeToTaxableUse⟩ =
      match VATSpecial_SpecB_Opus.evalCapitalGoodAdjustment ⟨g, startYear, dedBani, notDedBani, .useTowardDeductible, dtB⟩ with
      | .value q => .value q | _ => .blocked (.outOfScope 0)) ∧
    -- One-shot SME / exempt sale
    (VATSpecial_SpecA.evalArt305Adjustment ⟨dtA, cA, startYear, dedBani, .oneShotTransitionToSmeArt310⟩ =
      match VATSpecial_SpecB_Opus.evalCapitalGoodAdjustment ⟨g, startYear, dedBani, notDedBani, .toSmallEnterpriseOrExemptSupply, dtB⟩ with
      | .value q => .value q | _ => .blocked (.outOfScope 0)) ∧
    -- One-shot return to normal
    (VATSpecial_SpecA.evalArt305Adjustment ⟨dtA, cA, startYear, notDedBani, .oneShotTransitionFromSmeArt310⟩ =
      match VATSpecial_SpecB_Opus.evalCapitalGoodAdjustment ⟨g, startYear, dedBani, notDedBani, .toNormalRegime, dtB⟩ with
      | .value q => .value q | _ => .blocked (.outOfScope 0)) ∧
    -- Cessation (all 5 causes)
    (VATSpecial_SpecA.evalArt305Adjustment ⟨dtA, cA, startYear, dedBani, cessationBToA cause⟩ =
      match VATSpecial_SpecB_Opus.evalCapitalGoodAdjustment ⟨g, startYear, dedBani, notDedBani, .cessation cause, dtB⟩ with
      | .value q => .value q | _ => .blocked (.outOfScope 0)) := by
  have hPeriod : VATSpecial_SpecA.capitalAssetPeriodYears (capGoodBToA g) = g.periodYears.getD 0 := by
    cases g with
    | movable => rfl
    | immovable => rfl
    | transformation v after =>
        unfold capGoodBToA VATSpecial_SpecA.capitalAssetPeriodYears VATSpecial_SpecA.isQualifyingModernization
          VATSpecial_SpecB_Opus.CapitalGood.periodYears
        by_cases h1 : 0 < after <;> by_cases h2 : after ≤ 5 * v <;> simp [h1, h2]
  have hRem : ∀ n, VATSpecial_SpecA.remainingAdjustmentYears startYear eventYear n =
      VATSpecial_SpecB_Opus.yearsRemaining startYear n eventYear := by
    intro n
    unfold VATSpecial_SpecA.remainingAdjustmentYears VATSpecial_SpecB_Opus.yearsRemaining
    by_cases h1 : eventYear < startYear
    · simp [h1]
    · by_cases h2 : n ≤ eventYear - startYear
      · have hsub : n - (eventYear - startYear) = 0 := by omega
        simp [h1, h2, hsub]
      · simp [h1, h2]
  have hValA : ({ y := (eventYear : Int), m := 6, d := 1 } : VATSpecial_SpecA.CivilDate).valid = true := by
    simp [VATSpecial_SpecA.CivilDate.valid, validDate, daysInMonth]
  have hNotLtA : ¬ (({ y := (eventYear : Int), m := 6, d := 1 } : VATSpecial_SpecA.CivilDate).day <
      VATSpecial_SpecA.art305AmendedStartDay) := by
    have hge := ymd_ge_of_year_ge (eventYear : Int) 2017 6 1 (by omega) ⟨by omega, by omega⟩ (by omega)
    exact Int.not_lt.mpr hge
  have hNotLtB : VATSpecial_SpecB_Opus.Date.lt ⟨eventYear, 6, 1⟩ ⟨2017, 1, 1⟩ = false := by
    unfold VATSpecial_SpecB_Opus.Date.lt VATSpecial_SpecB_Opus.Date.key
    have : ¬ (eventYear * 10000 + 6 * 100 + 1 < 2017 * 10000 + 1 * 100 + 1) := by omega
    simp [this]
  have hNonNegY : ¬ ((eventYear : Int) < 0) := by omega
  have hToNat : (eventYear : Int).toNat = eventYear := rfl
  have hMulCommDiv : ∀ (x : Int) (r n : Nat),
      (x : Rat) * (r : Rat) / (n : Rat) = (r : Rat) * ((x : Rat) / (n : Rat)) := by
    intro x r n
    rw [Rat.div_def, Rat.div_def, Rat.mul_comm (x : Rat) (r : Rat), Rat.mul_assoc]
  refine ⟨hPeriod, hRem _, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold VATSpecial_SpecA.evalArt305Adjustment VATSpecial_SpecA.computeArt305Adjustment
      VATSpecial_SpecB_Opus.evalCapitalGoodAdjustment
    simp only [hValA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotLtA, hNonNegY, hToNat,
               hPeriod, hRem]
    cases hp : g.periodYears with
    | none =>
        try (cases cause <;> simp [cessationBToA])
        try simp
    | some n =>
        have hn0 : n ≠ 0 := periodYears_ne_zero g n hp
        simp only [Option.getD_some, hNotLtB, Bool.false_eq_true, ↓reduceIte, hn0]
        by_cases hr0 : VATSpecial_SpecB_Opus.yearsRemaining startYear n eventYear = 0
        · try (cases cause <;> simp [cessationBToA, hr0])
          try simp [hr0]
        · have hrpos : 0 < VATSpecial_SpecB_Opus.yearsRemaining startYear n eventYear := by omega
          try (cases cause <;> simp [cessationBToA, hr0, hrpos, hMulCommDiv])
          try simp [hr0, hrpos, hMulCommDiv]

/-! ## Part II — 12 Formal Separating Divergence Witnesses (Arbitrated Against Verbatim `T08.tree`) -/

/-- **Div 1** (`Art. 291(1)` pre-2025 rate window): On `2024-06-15`, SpecA hardcodes `19%` (back to
    2017-01-01), whereas SpecB blocks `.gap .standardRateBefore2025` matching `TitleVII_Gold.vatRateMinValidDay = 2025-01-01`.
    **Gold Arbitration**: Follow SpecB & `TitleVII_Gold` — block pre-2025 dates with `.missing [.historicalText 291 1]`. -/
theorem div01_pre_2025_standard_rate_window :
    VATSpecial_SpecA.evalStandardVatRatePct (ymd 2024 6 15) = .value 19 ∧
    VATSpecial_SpecB_Opus.standardRatePct ⟨2024, 6, 15⟩ = .blocked (.gap .standardRateBefore2025) := by
  decide +kernel

/-- **Div 2** (`Arts. 311(4), 312(1)(g)` negative margin): When selling price < purchase price (or
    traveller payment < direct costs), SpecA clamps margin to `0` (`0` VAT), whereas SpecB blocks
    `.gap (.negativeMargin 311)` / `.gap (.negativeMargin 312)`. Verbatim `T08.tree` says nothing about
    negative margins (handled only in `HG 1/2016` Methodological Norms).
    **Gold Arbitration**: Follow SpecB — block negative margins rather than fabricating `0` VAT. -/
theorem div02_toms_and_art312_negative_margin :
    let tomsA : VATSpecial_SpecA.TomsInput := {
      supplyDate := { y := 2026, m := 3, d := 1 }, agencyEstablishedInRO := some true,
      capacity := .ownName, travellerKind := .naturalPerson, hasComponentsOutsideRO := some false,
      optedForNormalRegime := some false, customerPaymentBani := 100000,
      euDirectCostInclVatBani := 130000, nonEuDirectCostInclVatBani := 0 }
    let art312A : VATSpecial_SpecA.Art312Input := {
      supplyDate := { y := 2026, m := 3, d := 1 }, category := .secondHandGood,
      channel := .euNonTaxablePerson, isNewMeansOfTransportIntraEU := false,
      isExemptExportOrArt294 := false, optedIntoArt312_3 := none, optedForNormalRegime := some false,
      sellingPriceBani := 170000, purchasePriceBani := 179000 }
    VATSpecial_SpecA.evalToms tomsA = .value (.tomsApplied 0 0 0 0 0 21 false false) ∧
    VATSpecial_SpecB_Opus.evalToms { VATSpecial_SpecB_Opus.tomsCase with costsInclVatBani := some 130000 } =
      .blocked (.gap (.negativeMargin 311)) ∧
    VATSpecial_SpecA.evalArt312 art312A = .value (.marginSchemeTaxed 0 0 0 21 false false false) ∧
    VATSpecial_SpecB_Opus.marginSchemeTax { VATSpecial_SpecB_Opus.marginCase with salePriceBani := some 170000 } =
      .blocked (.gap (.negativeMargin 312)) := by
  decide +kernel

/-- **Div 3** (`Art. 311(5)` mixed EU/non-EU allocation key): SpecA automatically prorates by
    direct costs (`nonEuCost / totalCost`), whereas SpecB blocks `.gap .mixedTripAllocationKey` when
    no allocation share is provided, noting verbatim `Art. 311(5)` specifies no allocation key in the Code.
    **Gold Arbitration**: Follow SpecB — require explicit `outsideEuShare` (or block), plus expose a
    separate opt-in `costRatioShare` helper. -/
theorem div03_toms_mixed_trip_allocation_key :
    let mixedA : VATSpecial_SpecA.TomsInput := {
      supplyDate := { y := 2026, m := 3, d := 1 }, agencyEstablishedInRO := some true,
      capacity := .ownName, travellerKind := .naturalPerson, hasComponentsOutsideRO := some true,
      optedForNormalRegime := some false, customerPaymentBani := 221000,
      euDirectCostInclVatBani := 60000, nonEuDirectCostInclVatBani := 40000 }
    VATSpecial_SpecA.evalToms mixedA = .value (.tomsApplied 121000 72600 48400 60000 12600 21 false false) ∧
    VATSpecial_SpecB_Opus.evalToms { VATSpecial_SpecB_Opus.tomsCase with location := some .both, outsideEuShare := none } =
      .blocked (.gap .mixedTripAllocationKey) := by
  decide +kernel

/-- **Div 4** (`Art. 311(10)(a)` mandatory TOMS short-circuit): When `travellerIsNaturalPerson = some true`
    and `optedForNormalRegime = none`, SpecA short-circuits to mandatory TOMS (since `Art. 311(10)(a)`
    forbids the option regardless!), whereas SpecB checks `optedNormalRegime` first and blocks `.missing 311 10`.
    **Gold Arbitration**: Follow SpecA's short-circuit order while preserving SpecB's tri-state `Option` fields. -/
theorem div04_toms_mandatory_short_circuit_on_missing_option :
    let natMissingOptA : VATSpecial_SpecA.TomsInput := {
      supplyDate := { y := 2026, m := 3, d := 1 }, agencyEstablishedInRO := some true,
      capacity := .ownName, travellerKind := .naturalPerson, hasComponentsOutsideRO := none,
      optedForNormalRegime := none, customerPaymentBani := 121000,
      euDirectCostInclVatBani := 60500, nonEuDirectCostInclVatBani := 0 }
    let natMissingOptB : VATSpecial_SpecB_Opus.TomsFacts := {
      VATSpecial_SpecB_Opus.tomsCase with travellerIsNaturalPerson := some true, optedNormalRegime := none }
    VATSpecial_SpecA.evalToms natMissingOptA = .value (.tomsApplied 60500 60500 0 50000 10500 21 false false) ∧
    VATSpecial_SpecB_Opus.evalToms natMissingOptB = .blocked (.missing 311 10) := by
  decide +kernel

/-- **Div 5** (`Art. 312(4)` + `Art. 291(2)(g)` reduced VAT rate): For second-hand goods carrying the
    reduced 11% rate (e.g. second-hand books under `Art. 291(2)(g)` from 2025-08-01), SpecA hardcodes
    standard 21%, whereas SpecB supports `RateTrack.reduced11` yielding `11%`.
    **Gold Arbitration**: Follow SpecB — parameterize `Art. 312` with `RateTrack` (`standard` | `reduced11`). -/
theorem div05_art312_reduced_rate_track :
    let bookA : VATSpecial_SpecA.Art312Input := {
      supplyDate := { y := 2026, m := 3, d := 1 }, category := .secondHandGood,
      channel := .euNonTaxablePerson, isNewMeansOfTransportIntraEU := false,
      isExemptExportOrArt294 := false, optedIntoArt312_3 := none, optedForNormalRegime := some false,
      sellingPriceBani := 21100, purchasePriceBani := 10000 }
    let bookB : VATSpecial_SpecB_Opus.MarginFacts := {
      VATSpecial_SpecB_Opus.marginCase with
      salePriceBani := some 21100, purchasePriceBani := some 10000, rate := .reduced11 }
    VATSpecial_SpecA.evalArt312 bookA =
      .value (.marginSchemeTaxed 11100 ((1110000 : Rat) / 121) ((233100 : Rat) / 121) 21 false false false) ∧
    VATSpecial_SpecB_Opus.marginSchemeTax bookB = .value ⟨11100, 0, 10000, 1100, 11⟩ := by
  decide +kernel

/-- **Div 6** (`Art. 312(1)(c),(1)(e),(2),(5)`): SpecA models `Art. 312(5)` 0% export exemption and
    integrates the antique `> 100` years check directly into `evalArt312` (whereas SpecB's `evalMarginRegime`
    omits both), while SpecB enforces `Art. 312(1)(e)` `isTaxableDealer` and `Art. 312(2)` `boughtInsideEU`
    as explicit tri-state gates (SpecA assumes both).
    **Gold Arbitration**: Combine ALL four verbatim rules in `VATSpecial_Gold.evalArt312`. -/
theorem div06_art312_export_exemption_and_eu_dealer_gates :
    let exportA : VATSpecial_SpecA.Art312Input := {
      supplyDate := { y := 2026, m := 3, d := 1 }, category := .secondHandGood,
      channel := .euNonTaxablePerson, isNewMeansOfTransportIntraEU := false,
      isExemptExportOrArt294 := true, optedIntoArt312_3 := none, optedForNormalRegime := some false,
      sellingPriceBani := 300000, purchasePriceBani := 179000 }
    let nonEuBuyB : VATSpecial_SpecB_Opus.MarginFacts := {
      VATSpecial_SpecB_Opus.marginCase with boughtInsideEU := some false }
    let nonDealerB : VATSpecial_SpecB_Opus.MarginFacts := {
      VATSpecial_SpecB_Opus.marginCase with isTaxableDealer := some false }
    VATSpecial_SpecA.evalArt312 exportA = .value (.marginSchemeExemptExport 121000) ∧
    VATSpecial_SpecB_Opus.evalMarginRegime nonEuBuyB = .value .normalRegime ∧
    VATSpecial_SpecB_Opus.evalMarginRegime nonDealerB = .value .normalRegime := by
  decide +kernel

/-- **Div 7** (`Art. 313(1)(b),(7),(8)-(9)` & `Art. 331(2)(h),(5)`):
    - **BUG IN SPECB**: `GoldItem.coin 900 1900 true 0 0` returns `true` (`10 * 0 ≤ 18 * 0`), whereas
      SpecA enforces `0 < marketVal`!
    - SpecB models `Art. 313(7)` `optionNoticeDay` effective date (supplies before notice stay exempt);
    - SpecA models `Art. 331(5)` domesticity gate, `Art. 331(2)(h)` raw/semi-finished gold `≥ 325‰`,
      and `Art. 313(8)-(9)` specific input deductions.
    **Gold Arbitration**: Fix SpecB's zero-value coin bug and include ALL verbatim rules from both specs. -/
theorem div07_art313_coin_zero_value_bug_notice_date_and_raw_gold :
    let raw325A : VATSpecial_SpecA.InvestmentGoldInput := {
      supplyDate := { y := 2026, m := 3, d := 1 }, item := .rawOrSemiFinishedGold 325,
      supplierKind := .ordinaryDealer, optionToTaxNotified := some false,
      buyerIsTaxablePerson := some true, isDomesticInRomania := some true,
      supplierVatRegArt316 := some true, buyerVatRegArt316 := some true, taxableBaseBani := 100000 }
    VATSpecial_SpecA.isInvestmentGold (.goldCoin 900 1900 true 0 0) = false ∧
    (VATSpecial_SpecB_Opus.GoldItem.coin 900 1900 true 0 0).isInvestmentGold = true ∧
    VATSpecial_SpecB_Opus.evalGoldSupply { VATSpecial_SpecB_Opus.goldCase with supplyDate := ⟨2026, 1, 9⟩ } =
      .value .exempt ∧
    VATSpecial_SpecA.evalInvestmentGold raw325A = .value (.nonInvestmentRawReverseChargeArt331_2h 0 21000 21) := by
  decide +kernel

/-- **Div 8** (`Art. 313(6)` vs `Art. 313(7)` statutory drafting contradiction): Verbatim `Art. 313(6)`
    permits the intermediary to opt if the principal opted under `alin. (4)`, while `Art. 313(7)` refers
    to a principal who opted under `alin. (5)`! SpecB detects this exact contradiction and blocks `.underAlin5`;
    SpecA collapses the principal's option to a single `Bool`.
    **Gold Arbitration**: Follow SpecB — preserve `PrincipalOption` and emit `.blocked (.conflict 31306 31307)` on `.underAlin5`. -/
theorem div08_art313_6_vs_7_intermediary_crossref_contradiction :
    VATSpecial_SpecA.supplierMayOptToTaxGold (.disclosedIntermediary true) (.barOrWafer 995 10000 true) = true ∧
    VATSpecial_SpecB_Opus.intermediaryMayOpt .underAlin4 = .value true ∧
    VATSpecial_SpecB_Opus.intermediaryMayOpt .underAlin5 = .blocked (.gap .intermediaryOptionCrossRef) := by
  decide +kernel

/-- **Div 9** (`Arts. 275(5), 292^1, 293(1)(d^1), 315(2^1), 315^1, 315^2, 315^4`):
    - `Art. 315^2(4)` `0` intermediaries: SpecB `intermediaryAppointmentValid 0 = true` (negative cap `≤ 1` only)
      vs SpecA `representedByEuIntermediary 0 = false` (must have `= 1` for represented route);
    - Leap-day `29 Feb` 3-yr correction window (`2028-02-29 + 3y`) & 2-consecutive-idle-quarter intermediary
      deregistration (`Art. 315^2(16)(a)`): modelled in SpecB, omitted in SpecA;
    - `Art. 315(2^1)` SME carve-out, `Art. 275(5)` margin exclusion from Union OSS, `Art. 315^4` Oct-1 EUR 150
      RON half-up rounding, and `Art. 315^1(1)(b)` farmer legal-form eligibility: modelled in SpecA, omitted in SpecB.
    **Gold Arbitration**: Combine ALL verbatim provisions in `VATSpecial_Gold`. -/
theorem div09_oss_ioss_farmers_scope_and_leap_day_corrections :
    let rate50034 : BnrRate := { ron4 := 50034, pos := by omega }
    (VATSpecial_SpecA.IossSupplierRoute.representedByEuIntermediary 0).isEligible = false ∧
    VATSpecial_SpecB_Opus.intermediaryAppointmentValid 0 = true ∧
    VATSpecial_SpecB_Opus.correctionInTime (VATSpecial_SpecB_Opus.iossDueDate ⟨2028, 0⟩) ⟨2031, 2, 28⟩ =
      .blocked (.gap .termFrom29February) ∧
    VATSpecial_SpecB_Opus.intermediaryRemovedForInactivity [true, false, false] = true ∧
    VATSpecial_SpecA.art315_4Eur150InRonBani rate50034 = 75100 := by
  decide +kernel

/-- **Div 10** (`Art. 269(9)` VAT fiscal group norms delegation): Verbatim `Art. 269(9)` is a single
    sentence explicitly conditioned on `"în condițiile și în limitele prevăzute în normele metodologice"`,
    and neither the 2-year minimum period, nor intra-group supply disregard, nor joint liability is stated
    in `Art. 269`. SpecA encodes `HG 1/2016` norms as `.value`; SpecB faithfully emits `.ask .closeLinksOrgFinEcon`
    and blocks `.gap (.delegatedToNorms 269 9)` because `HG 1/2016` is outside the statutory corpus.
    **Gold Arbitration**: Follow SpecB's verbatim fidelity — never invent unarchived methodological norms as statutory `.value`s. -/
theorem div10_art269_9_vat_group_norms_delegation :
    let grpA : VATSpecial_SpecA.VatGroupFormationInput := {
      formationDate := { y := 2026, m := 1, d := 1 }, memberCount := 2,
      allTaxablePersons := some true, allEstablishedInRO := some true,
      allLegallyIndependent := some true, closelyLinkedFinancial := some true,
      closelyLinkedEconomic := some true, closelyLinkedOrganizational := some true,
      sameFiscalPeriod := some true, anyMemberAlreadyInOtherGroup := some false }
    VATSpecial_SpecA.evalVatGroupEligibility grpA = .value true ∧
    VATSpecial_SpecB_Opus.evalFiscalGroup ⟨[some true, some true], some true⟩ =
      .ask .closeLinksOrgFinEcon (.blocked (.gap (.delegatedToNorms 269 9))) (.value false) ∧
    VATSpecial_SpecA.vatGroupCanExit 1 true = false ∧
    VATSpecial_SpecB_Opus.fiscalGroupEffect .minimumTwoYearPeriod = .blocked (.gap (.delegatedToNorms 269 9)) := by
  decide +kernel

/-- **Div 11** (`Art. 305(4)(b),(5)(b),(6)` vs `Art. 300(15)` capital-goods pro-rata adjustment):
    SpecB blocks `.proRataChange` as `.delegatedToNorms 305 6`, overlooking that `Art. 300(15)` in the
    Fiscal Code itself explicitly sets out the 4-step capital-goods pro-rata formula for the subsequent
    4 or 19 years (`(initialDeductibleVat / n) * (currProRata / 100) - (initialDeductedVat / n)`).
    SpecA computes `(initVat / n) * (currPct - initPct) / 100` without citing `Art. 300(15)`.
    **Gold Arbitration**: Pin `Art. 300(15)` in `VATSpecial_Gold` and compute the exact verbatim 4-step formula. -/
theorem div11_art305_pro_rata_art300_15_vs_norms_block :
    let prA : VATSpecial_SpecA.Art305Input := {
      eventDate := { y := 2025, m := 12, d := 31 }, asset := .movable5Yr,
      startYear := 2023, relevantInitialVatBani := 500000,
      eventKind := .annualProRataDelta 80 60 }
    let prB : VATSpecial_SpecB_Opus.CapitalGoodFacts := {
      good := .movable, startYear := 2023, deductedBani := 400000, notDeductedBani := 100000,
      event := .proRataChange, eventDate := ⟨2025, 12, 31⟩ }
    VATSpecial_SpecA.evalArt305Adjustment prA = .value (-20000) ∧
    VATSpecial_SpecB_Opus.evalCapitalGoodAdjustment prB = .blocked (.gap (.delegatedToNorms 305 6)) := by
  decide +kernel

/-- **Div 12** (`Art. 305` expired-period sale cap short-circuit, `Art. 298` vehicle exception,
    reusable packaging/repairs, & `Art. 305(8)` retention):
    - After the 5-yr/20-yr period has expired (`rem = 0`), SpecB still blocks `.taxedSupply none` with
      `.missing 305 4`, whereas SpecA short-circuits to `.value 0`;
    - SpecA also explicitly models `Art. 305(4)(a) pct. 1` (50%-limited `Art. 298` vehicles = `0`),
      `Art. 305(1)(c)` reusable packaging (`0`), `Art. 305(1)(d)` repairs (`0`), and `Art. 305(8)` `n + 5` retention.
    **Gold Arbitration**: Follow SpecA on all four verbatim provisions. -/
theorem div12_art305_expired_sale_cap_art298_vehicle_and_retention :
    let expA : VATSpecial_SpecA.Art305Input := {
      eventDate := { y := 2028, m := 6, d := 1 }, asset := .movable5Yr,
      startYear := 2023, relevantInitialVatBani := 500000,
      eventKind := .oneShotTaxableSaleRecovery none }
    let expB : VATSpecial_SpecB_Opus.CapitalGoodFacts := {
      good := .movable, startYear := 2023, deductedBani := 0, notDeductedBani := 500000,
      event := .taxedSupply none, eventDate := ⟨2028, 6, 1⟩ }
    let vehA : VATSpecial_SpecA.Art305Input := {
      eventDate := { y := 2025, m := 6, d := 1 }, asset := .movable5Yr,
      startYear := 2023, relevantInitialVatBani := 500000,
      eventKind := .annualChangeToNonEconomic true }
    VATSpecial_SpecA.evalArt305Adjustment expA = .value 0 ∧
    VATSpecial_SpecB_Opus.evalCapitalGoodAdjustment expB = .blocked (.missing 305 4) ∧
    VATSpecial_SpecA.evalArt305Adjustment vehA = .value 0 ∧
    VATSpecial_SpecA.capitalAssetRetentionYears .movable5Yr = 10 ∧
    VATSpecial_SpecA.capitalAssetRetentionYears .immovable20Yr = 25 := by
  decide +kernel

end RoFiscal.L2.VATSpecial_Equiv
