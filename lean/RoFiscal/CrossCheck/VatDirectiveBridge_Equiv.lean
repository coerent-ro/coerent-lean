-- ABOUTME: Blind equivalence arbiter comparing VatDirectiveBridge (SpecA) and VatDirectiveBridge_SpecB (SpecB).
-- ABOUTME: Proves universal shared-domain equivalences and boundary witnesses across EU VAT Arts. 96-98, 284, RO Arts. 291, 310, 310^2, and Legea 161/2026.

import RoFiscal.OtherActs.VatDirectiveBridge
import RoFiscal.CrossCheck.VatDirectiveBridge_SpecB

namespace RoFiscal.CrossCheck.VatDirectiveBridge_Equiv

open RoFiscal.Core
open RoFiscal.OtherActs.VatDirectiveBridge
open RoFiscal.CrossCheck.VatDirectiveBridge_SpecB

/-!
## 0. Canonical Domain Bridges (SpecA <-> SpecB)
-/

/-- Translate SpecA's whole-percentage `VatRateSchedule` into SpecB's basis-point `RateSchedule`. -/
def toSpecBSchedule (s : VatRateSchedule) : RateSchedule :=
  { standard := pct s.standardPct, reduced := s.reducedRatesPct.map pct }

/-- Translate SpecA's 4-track `VatSupplyCategory` into SpecB's `RateClass`. -/
def toSpecBRateClass : VatSupplyCategory → RateClass
  | .standard => .standard
  | .reduced9to11 => .reducedNineKept
  | .former5to11 => .reducedFiveRaised
  | .reclassified9to21 => .reducedNineDropped

/-- Construct SpecB's `CrossBorderSmallEnterpriseClaim` for a taxpayer established in another EU Member State
    whose `-EX` identifier status is given by `hasEx` (communicated on `evalDay` when `true`). -/
def toSpecBCrossBorderClaim
    (evalDay : Day)
    (priorUnionCents currUnionCents priorRoBani currRoBani : Nat)
    (hasEx : Bool) : CrossBorderSmallEnterpriseClaim :=
  { evaluationDay := evalDay
    establishment := .otherMemberState
    unionTurnoverPriorYearEurCents := some priorUnionCents
    unionTurnoverCurrentYearEurCents := some currUnionCents
    roSuppliesPriorYearBani := some priorRoBani
    roSuppliesCurrentYearBani := some currRoBani
    exIdentifier := if hasEx then .communicated evalDay else .notCommunicated }

/-- Construct a qualifying municipality `DwellingSale` in SpecB (using 2025-06-01 when `hasAdv = true`). -/
def toSpecBMunicipalitySale (deliveryDay : Day) (hasAdv : Bool) : DwellingSale :=
  { buyer := .municipalitySubsidisedRent
    deliveryDay := deliveryDay
    usableAreaCentiSqm := some 90000
    valueExclVatBani := some 200000000
    habitableAtDelivery := some false
    reducedRateDwellingDays := some [ymd 2024 6 1]
    advanceContractDay := some (if hasAdv then some (ymd 2025 6 1) else none)
    advancePaidBy20250731Bani := none }

/-- Construct an individual `DwellingSale` in SpecB for the pre-Aug 2025 & transitional comparison. -/
def toSpecBIndividualSale
    (deliveryDay : Day) (meetsCriteria hasAdv noPriorReduced : Bool) : DwellingSale :=
  { buyer := .individual
    deliveryDay := deliveryDay
    usableAreaCentiSqm := some (if meetsCriteria then 9500 else 15000)
    valueExclVatBani := some (if meetsCriteria then 50000000 else 90000000)
    habitableAtDelivery := some meetsCriteria
    reducedRateDwellingDays := some (if noPriorReduced then [] else [ymd 2024 6 1])
    advanceContractDay := some (if hasAdv then some (ymd 2025 6 1) else none)
    advancePaidBy20250731Bani := none }

/-!
## 1. EU Directive Arts. 96–98(1) Rate Compliance & 4-Track Art. 291 Rates
-/

/-- Canonical Romanian rate schedules match identically across SpecA and SpecB, and both certify compliance. -/
theorem equiv_ro_vat_schedules_and_compliance :
    toSpecBSchedule roScheduleBeforeLaw141 = roSchedulePrior ∧
    toSpecBSchedule roScheduleFromLaw141 = roScheduleCodeFromLaw141 ∧
    toSpecBSchedule roScheduleTransitionalHousing = roScheduleWithHousingTransition ∧
    isEUCompliantRateSchedule roScheduleBeforeLaw141 = roSchedulePrior.complies ∧
    isEUCompliantRateSchedule roScheduleFromLaw141 = roScheduleCodeFromLaw141.complies ∧
    isEUCompliantRateSchedule roScheduleTransitionalHousing = roScheduleWithHousingTransition.complies ∧
    roSchedulePrior.complies = true ∧
    roScheduleCodeFromLaw141.complies = true ∧
    roScheduleWithHousingTransition.complies = true := by
  decide +kernel

/-- Boundary violations agree across SpecA and SpecB: 14% standard rate, 4% reduced rate, and 3 distinct reduced rates
    all fail compliance in BOTH specs; exact lower bounds (15% standard, 5% reduced) pass in BOTH. -/
theorem equiv_eu_rate_floor_and_count_boundaries :
    let belowStd : VatRateSchedule := { standardPct := 14, reducedRatesPct := [9] }
    let belowRed : VatRateSchedule := { standardPct := 19, reducedRatesPct := [4] }
    let threeRed : VatRateSchedule := { standardPct := 21, reducedRatesPct := [11, 9, 5] }
    let tightFloor : VatRateSchedule := { standardPct := 15, reducedRatesPct := [5, 6] }
    isEUCompliantRateSchedule belowStd = false ∧ (toSpecBSchedule belowStd).complies = false ∧
    isEUCompliantRateSchedule belowRed = false ∧ (toSpecBSchedule belowRed).complies = false ∧
    isEUCompliantRateSchedule threeRed = false ∧ (toSpecBSchedule threeRed).complies = false ∧
    isEUCompliantRateSchedule tightFloor = true ∧ (toSpecBSchedule tightFloor).complies = true := by
  decide +kernel

/-- Separating witness on duplicate reduced rates (`[11, 11]`):
    SpecA enforces list-level `NoDup` (`false`), while SpecB deduplicates via `eraseDups` (`true`, counting distinct rates). -/
theorem div_duplicate_reduced_rates_policy :
    let dupSched : VatRateSchedule := { standardPct := 21, reducedRatesPct := [11, 11] }
    isEUCompliantRateSchedule dupSched = false ∧
    (toSpecBSchedule dupSched).complies = true := by
  decide +kernel

/-- Universal 4-track Art. 291 rate equivalence across ALL civil days `d` and ALL 4 supply categories:
    - Before `2025-01-01`, SpecA returns `none` and SpecB returns `.outOfScope scopeStart`;
    - From `2025-01-01` onward, SpecA and SpecB produce the exact same percentage rate on every day! -/
theorem equiv_art291_four_tracks_universal (cat : VatSupplyCategory) (d : Day) :
    (d < ymd 2025 1 1 →
      vatRateOn cat d = none ∧ classRateOn (toSpecBRateClass cat) d = .outOfScope scopeStart) ∧
    (ymd 2025 1 1 ≤ d →
      ∃ n : Nat, vatRateOn cat d = some (pctRate n) ∧
        classRateOn (toSpecBRateClass cat) d = .value (pct n)) := by
  constructor
  · intro hPre
    rw [vatRateOn_eq]
    unfold classRateOn vatRateMinValidDay scopeStart
    simp [hPre]
  · intro hGe
    have hNotPre : ¬ (d < ymd 2025 1 1) := Int.not_lt.mpr hGe
    rw [vatRateOn_eq]
    unfold classRateOn vatRateMinValidDay scopeStart vatTransitionDay law141InForce
    by_cases hH1 : d < ymd 2025 8 1
    · cases cat
      · exact ⟨19, by simp [hNotPre, hH1], by simp [toSpecBRateClass, hNotPre, hH1]⟩
      · exact ⟨9, by simp [hNotPre, hH1], by simp [toSpecBRateClass, hNotPre, hH1]⟩
      · exact ⟨5, by simp [hNotPre, hH1], by simp [toSpecBRateClass, hNotPre, hH1]⟩
      · exact ⟨9, by simp [hNotPre, hH1], by simp [toSpecBRateClass, hNotPre, hH1]⟩
    · cases cat
      · exact ⟨21, by simp [hNotPre, hH1], by simp [toSpecBRateClass, hNotPre, hH1]⟩
      · exact ⟨11, by simp [hNotPre, hH1], by simp [toSpecBRateClass, hNotPre, hH1]⟩
      · exact ⟨11, by simp [hNotPre, hH1], by simp [toSpecBRateClass, hNotPre, hH1]⟩
      · exact ⟨21, by simp [hNotPre, hH1], by simp [toSpecBRateClass, hNotPre, hH1]⟩

/-!
## 2. Directive Art. 284(6) / RO Art. 310 SME Cap & 80 RON Headroom
-/

/-- Both specs pin the identical `2025-09-01` OG 22/2025 commencement day and the identical ECB 2018-01-18 `4.6480` rate. -/
theorem equiv_small_enterprise_dates_and_ecb_rate :
    roSmallEnterprise395kEffectiveDay = og22InForce ∧
    roSmallEnterprise395kEffectiveDay = ymd 2025 9 1 ∧
    ecbRate2018_01_18_ron4 = ecbRon20180118Recorded.ron4 ∧
    ecbRate2018_01_18_ron4 = 46480 := by
  decide +kernel

/-- Universal Art. 284(1),(6) domestic SME cap compliance and exact headroom equivalence across ALL ECB FX rates `r`
    and ALL days `d ≥ 2025-09-01`:
    - SpecB `domesticCapCompliance d (some r)` returns `complies = true` iff SpecA `roSmallEnterpriseCompliesAtRate r.ron4`;
    - SpecB `headroomBani * 100` equals SpecA's exact `10^-4 RON` margin `(euSmallEnterpriseDomesticCapEur * r.ron4 - roSmallEnterpriseThresholdRon * 10000)`. -/
theorem equiv_domestic_small_enterprise_cap_universal (d : Day) (r : EcbRate) (hGe : og22InForce ≤ d) :
    ∃ c : CapCompliance,
      domesticCapCompliance d (some r) = .value c ∧
      (c.complies = true ↔ roSmallEnterpriseCompliesAtRate r.ron4) ∧
      c.headroomBani * 100 = (euSmallEnterpriseDomesticCapEur * r.ron4 : Int) - (roSmallEnterpriseThresholdRon * 10000 : Int) := by
  have hStartLt : scopeStart < og22InForce := by decide +kernel
  have hNotPre : ¬ (d < scopeStart) := Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hStartLt) hGe)
  have hNotPreOg : ¬ (d < og22InForce) := Int.not_lt.mpr hGe
  refine ⟨⟨39500000, 850 * r.ron4, decide (39500000 ≤ 850 * r.ron4), (850 * r.ron4 : Int) - 39500000⟩, ?_, ?_, ?_⟩
  · unfold domesticCapCompliance roDomesticCapBani directiveDomesticCapBani
    simp [hNotPre, hNotPreOg]
  · simp only [decide_eq_true_eq]
    unfold roSmallEnterpriseCompliesAtRate roSmallEnterpriseThresholdRon euSmallEnterpriseDomesticCapEur
    omega
  · dsimp only
    unfold euSmallEnterpriseDomesticCapEur roSmallEnterpriseThresholdRon
    omega

/-- Exact Art. 284(6) boundary witnesses at ECB `4.6480` (80.00 RON headroom), `4.6471` (+3.50 RON), `4.6470` (-5.00 RON),
    and pre-OG-22/2025 `2025-08-31` (`300,000 RON` cap with `95,080 RON` headroom in SpecB). -/
theorem equiv_small_enterprise_80_ron_headroom_and_pre_sep2025_cap :
    domesticCapCompliance (ymd 2025 9 1) (some ecbRon20180118Recorded) =
      .value ⟨39500000, 39508000, true, 8000⟩ ∧
    euSmallEnterpriseDomesticCapEur * ecbRate2018_01_18_ron4 - roSmallEnterpriseThresholdRon * 10000 = 800000 ∧
    domesticCapCompliance (ymd 2025 8 31) (some ecbRon20180118Recorded) =
      .value ⟨30000000, 39508000, true, 9508000⟩ ∧
    roDomesticCapBani (ymd 2025 8 31) = 30000000 ∧
    roDomesticCapBani (ymd 2025 9 1) = roSmallEnterpriseThresholdBani ∧
    domesticCapCompliance (ymd 2026 1 1) (some ⟨46470, by decide⟩) =
      .value ⟨39500000, 39499500, false, -500⟩ ∧
    domesticCapCompliance (ymd 2026 1 1) (some ⟨46471, by decide⟩) =
      .value ⟨39500000, 39500350, true, 350⟩ := by
  decide +kernel

/-!
## 3. Art. 310^2 Cross-Border EU SME Eligibility
-/

/-- Universal cross-border SME equivalence for ALL days `d ≥ 2025-09-01`, ALL four turnovers, and `hasEx : Bool`:
    SpecA `crossBorderSmallEnterpriseVerdict` returns `.value true` iff SpecB `crossBorderSmallEnterprise` returns `.value .eligible`. -/
theorem equiv_cross_border_small_enterprise_universal
    (d : Day) (pu cu pr cr : Nat) (hasEx : Bool) (hGe : og22InForce ≤ d) :
    crossBorderSmallEnterpriseVerdict d pu cu pr cr hasEx = .value true ↔
    crossBorderSmallEnterprise (toSpecBCrossBorderClaim d pu cu pr cr hasEx) = .value .eligible := by
  have hStartLt : scopeStart < og22InForce := by decide +kernel
  have hNotPreScope : ¬ (d < scopeStart) := Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hStartLt) hGe)
  have hNotPreOg : ¬ (d < og22InForce) := Int.not_lt.mpr hGe
  have hNotPreRo : ¬ (d < roSmallEnterprise395kEffectiveDay) := hNotPreOg
  have hCovered : ¬ (d < RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.earliest.first) :=
    hNotPreScope
  unfold crossBorderSmallEnterpriseVerdict roCrossBorderSmallEnterpriseEligible crossBorderSmallEnterprise toSpecBCrossBorderClaim
    roDomesticCapBani decideChecks checkAtMost tally
  simp only [hCovered, hNotPreRo, hNotPreScope, hNotPreOg, ↓reduceIte, Verdict.value.injEq,
    Bool.and_eq_true, euSmallEnterpriseUnionCapEurCents, roSmallEnterpriseThresholdBani, unionCapEurCents]
  by_cases hPU : pu ≤ 10000000 <;>
  by_cases hCU : cu ≤ 10000000 <;>
  by_cases hPR : pr ≤ 39500000 <;>
  by_cases hCR : cr ≤ 39500000 <;>
  cases hasEx <;>
  simp [hPU, hCU, hPR, hCR, tally]

/-- Boundary verification for Art. 310^2 cross-border SME across `2025-08-31` / `2025-09-01`, exact caps,
    `+1` cent / `+1` ban over every cap, and `ex = false`:
    - On `2025-08-31` at `395,000 lei`: SpecA blocks (pre-OG-22/2025 ceiling), SpecB rejects against the `300,000 lei` cap;
    - On `2025-09-01`: exact caps pass in BOTH, while `+1` cent/ban over ANY cap or `ex = false` fails in BOTH! -/
theorem equiv_cross_border_small_enterprise_boundaries :
    -- 2025-08-31: SpecA blocks, SpecB rejects 395k against 300k cap
    crossBorderSmallEnterpriseVerdict (ymd 2025 8 31) 10000000 10000000 25000000 39500000 true =
      .blocked (.missing [.historicalText 310 1, .transitionalAct 222025]) ∧
    crossBorderSmallEnterprise (toSpecBCrossBorderClaim (ymd 2025 8 31) 10000000 10000000 25000000 39500000 true) =
      .value (.ineligible [.roSuppliesOverCap .current 30000000]) ∧
    -- 2025-09-01 exact caps: eligible in BOTH
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 10000000 10000000 39500000 39500000 true = .value true ∧
    crossBorderSmallEnterprise (toSpecBCrossBorderClaim (ymd 2025 9 1) 10000000 10000000 39500000 39500000 true) =
      .value .eligible ∧
    -- +1 cent over prior-year Union cap: rejected in BOTH
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 10000001 10000000 39500000 39500000 true = .value false ∧
    crossBorderSmallEnterprise (toSpecBCrossBorderClaim (ymd 2025 9 1) 10000001 10000000 39500000 39500000 true) =
      .value (.ineligible [.unionTurnoverOver100k .prior]) ∧
    -- +1 cent over current-year Union cap: rejected in BOTH
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 10000000 10000001 39500000 39500000 true = .value false ∧
    crossBorderSmallEnterprise (toSpecBCrossBorderClaim (ymd 2025 9 1) 10000000 10000001 39500000 39500000 true) =
      .value (.ineligible [.unionTurnoverOver100k .current]) ∧
    -- +1 ban over prior-year RO cap: rejected in BOTH
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 10000000 10000000 39500001 39500000 true = .value false ∧
    crossBorderSmallEnterprise (toSpecBCrossBorderClaim (ymd 2025 9 1) 10000000 10000000 39500001 39500000 true) =
      .value (.ineligible [.roSuppliesOverCap .prior 39500000]) ∧
    -- +1 ban over current-year RO cap: rejected in BOTH
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 10000000 10000000 39500000 39500001 true = .value false ∧
    crossBorderSmallEnterprise (toSpecBCrossBorderClaim (ymd 2025 9 1) 10000000 10000000 39500000 39500001 true) =
      .value (.ineligible [.roSuppliesOverCap .current 39500000]) ∧
    -- ex = false: rejected in BOTH
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 0 0 0 0 false = .value false ∧
    crossBorderSmallEnterprise (toSpecBCrossBorderClaim (ymd 2025 9 1) 0 0 0 0 false) =
      .value (.ineligible [.exNotCommunicated]) := by
  decide +kernel

/-!
## 4. Residential Housing VAT Rate & Legea 161/2026 Aug 1–6 Refund
-/

/-- Universal municipality residential-building VAT rate equivalence across ALL days `d ≥ 2025-01-01`
    and ALL `hasAdv : Bool` (covering Art. 291(2)(m) pct. 4 pre-Aug-2025, Legea 141/2025 Art. III(4),
    the 2026-08-01..2026-08-06 statutory gap, Legea 161/2026 Art. I(4), and post-2026-10-01 standard 21%). -/
theorem equiv_municipality_housing_rate_universal
    (d : Day) (meets hasAdv noPrior : Bool) (hGe : scopeStart ≤ d) :
    ∃ (n : Nat) (hr : HousingRate),
      evalResidentialHousingRateForBuyer d meets hasAdv noPrior true = .value n ∧
      housingRate (toSpecBMunicipalitySale d hasAdv) = .value hr ∧
      hr.rate = pct n := by
  have hNotPre : ¬ (d < scopeStart) := Int.not_lt.mpr hGe
  have hNotPreA : ¬ (d < vatRateMinValidDay) := hNotPre
  have hAdvLt : ymd 2025 6 1 < ymd 2025 8 1 := by decide +kernel
  rw [evalResidentialHousingRateForBuyer_eq]
  unfold housingRate toSpecBMunicipalitySale
    law141Municipality9PctWindow law161Municipality9PctWindow
    RoFiscal.Corpus.BatchAProvenance.law161EntryIntoForceDay
    RoFiscal.Corpus.BatchAProvenance.law161MunicipalityVatEndDay
    transitionalMunicipalityChecks advanceContractCheck decideChecks
    roStandardRateOn vatTransitionDay law141InForce law141HousingEnd law161HousingEnd
  rw [law161_in_force_is_aug_7]
  by_cases hPreAug : d < ymd 2025 8 1
  · exact ⟨9, ⟨pct 9, .art291_2_m_pt4_2025, []⟩,
      by simp [hNotPreA, hPreAug],
      by simp [hNotPre, hPreAug], rfl⟩
  · by_cases hL141 : d < ymd 2026 8 1
    · have hGeAug : ymd 2025 8 1 ≤ d := Int.not_lt.mp hPreAug
      cases hasAdv
      · exact ⟨21, ⟨pct 21, .standardRate, [.noAdvanceContract]⟩,
          by simp [hNotPreA, hPreAug, hGeAug, hL141],
          by simp [hNotPre, hPreAug, hL141, tally], rfl⟩
      · exact ⟨9, ⟨pct 9, .law141_artIII_4, []⟩,
          by simp [hNotPreA, hPreAug, hGeAug, hL141],
          by simp [hNotPre, hPreAug, hL141, hAdvLt, tally], rfl⟩
    · by_cases hGap : d < ymd 2026 8 7
      · have hNot161 : ¬ (ymd 2026 8 7 ≤ d) := Int.not_le.mpr hGap
        exact ⟨21, ⟨pct 21, .standardRate, [.gapBeforeLaw161]⟩,
          by simp [hNotPreA, hPreAug, hL141, hNot161],
          by simp [hNotPre, hPreAug, hL141, hGap], rfl⟩
      · by_cases hL161 : d < ymd 2026 10 1
        · have hGeAug7 : ymd 2026 8 7 ≤ d := Int.not_lt.mp hGap
          cases hasAdv
          · exact ⟨21, ⟨pct 21, .standardRate, [.noAdvanceContract]⟩,
              by simp [hNotPreA, hPreAug, hL141, hGeAug7, hL161],
              by simp [hNotPre, hPreAug, hL141, hGap, hL161, tally], rfl⟩
          · exact ⟨9, ⟨pct 9, .law161_artI_4, []⟩,
              by simp [hNotPreA, hPreAug, hL141, hGeAug7, hL161],
              by simp [hNotPre, hPreAug, hL141, hGap, hL161, hAdvLt, tally], rfl⟩
        · exact ⟨21, ⟨pct 21, .standardRate, [.transitionEnded]⟩,
            by simp [hNotPreA, hPreAug, hL141, hL161],
            by simp [hNotPre, hPreAug, hL141, hGap, hL161], rfl⟩

/-- Exact residential housing rate agreement across BUG-1 (`2025-03-01` prior purchase `true`/`false`),
    BUG-2 (municipality `2025-05-01` & `2026-08-07`), the Aug 1–6 gap, and Oct 1 2026 `21%`,
    plus explicit architectural-policy witness on individual transitional windows. -/
theorem equiv_residential_housing_boundaries :
    -- BUG-1: 2025-03-01 individual with prior 2024 reduced purchase -> 19% in BOTH
    evalResidentialHousingRateForBuyer (ymd 2025 3 1) true false false false = .value 19 ∧
    housingRate (toSpecBIndividualSale (ymd 2025 3 1) true false false) =
      .value ⟨pct 19, .standardRate, [.priorReducedRateDwelling (ymd 2024 6 1)]⟩ ∧
    -- 2025-03-01 individual with NO prior reduced purchase -> 9% in BOTH
    evalResidentialHousingRateForBuyer (ymd 2025 3 1) true false true false = .value 9 ∧
    housingRate (toSpecBIndividualSale (ymd 2025 3 1) true false true) =
      .value ⟨pct 9, .art291_2_m_pt3_2025, []⟩ ∧
    -- BUG-2: 2025-05-01 municipality delivery -> 9% in BOTH (even with meetsCriteria = false)
    evalResidentialHousingRateForBuyer (ymd 2025 5 1) false false false true = .value 9 ∧
    housingRate (toSpecBMunicipalitySale (ymd 2025 5 1) false) =
      .value ⟨pct 9, .art291_2_m_pt4_2025, []⟩ ∧
    -- 2026-08-03 municipality in Aug 1-6 gap -> 21% in BOTH
    evalResidentialHousingRateForBuyer (ymd 2026 8 3) false true false true = .value 21 ∧
    housingRate (toSpecBMunicipalitySale (ymd 2026 8 3) true) =
      .value ⟨pct 21, .standardRate, [.gapBeforeLaw161]⟩ ∧
    -- 2026-08-07 municipality under Legea 161 Art. I(4) -> 9% in BOTH
    evalResidentialHousingRateForBuyer (ymd 2026 8 7) false true false true = .value 9 ∧
    housingRate (toSpecBMunicipalitySale (ymd 2026 8 7) true) =
      .value ⟨pct 9, .law161_artI_4, []⟩ ∧
    -- 2026-10-01 post-transition -> 21% in BOTH (individual and municipality)
    evalResidentialHousingRateForBuyer (ymd 2026 10 1) true true true false = .value 21 ∧
    housingRate (toSpecBIndividualSale (ymd 2026 10 1) true true true) =
      .value ⟨pct 21, .standardRate, [.transitionEnded]⟩ ∧
    evalResidentialHousingRateForBuyer (ymd 2026 10 1) false true false true = .value 21 ∧
    housingRate (toSpecBMunicipalitySale (ymd 2026 10 1) true) =
      .value ⟨pct 21, .standardRate, [.transitionEnded]⟩ ∧
    -- 2025-08-01 individual without advance contract -> 21% in BOTH
    evalResidentialHousingRateForBuyer (ymd 2025 8 1) true false true false = .value 21 ∧
    housingRate (toSpecBIndividualSale (ymd 2025 8 1) true false true) =
      .value ⟨pct 21, .standardRate, [.noAdvanceContract]⟩ ∧
    -- Architectural policy divergence on individual transitional windows:
    -- SpecA blocks awaiting notarized pre-contract / register / July-20% evidence;
    -- SpecB returns 9% (or 21% in the Aug 1-6 gap) when full DwellingSale evidence is supplied.
    evalResidentialHousingRateForBuyer (ymd 2026 3 15) true true true false =
      .blocked (.missing [.transitionalAct 1412025]) ∧
    housingRate (toSpecBIndividualSale (ymd 2026 3 15) true true true) =
      .value ⟨pct 9, .law141_artIII_1, []⟩ ∧
    evalResidentialHousingRateForBuyer (ymd 2026 8 3) true true true false =
      .blocked (.missing [.transitionalAct 1612026]) ∧
    housingRate (toSpecBIndividualSale (ymd 2026 8 3) true true true) =
      .value ⟨pct 21, .standardRate, [.gapBeforeLaw161]⟩ := by
  decide +kernel

/-- Legea 161/2026 Art. II Aug 1–6 gap-window refund eligibility agreement across SpecA and SpecB:
    - Spread is `12%` (`21% - 9%`) in BOTH;
    - Gap delivery window is `[2026-08-01, 2026-08-07)` (`07-31` barred, `08-01`/`08-03`/`08-06` eligible, `08-07` barred) in BOTH;
    - Refund claims open on `2026-10-01` (`09-30` barred, `10-01` open) in BOTH;
    - First-purchase gate (`some true` eligible, `some false` barred, `none` blocked/missing) and paid-21% gate agree in BOTH;
    - Municipality Art. II(4) gap refund (`hasAdv = true` eligible independent of 600k/first-dwelling; `hasAdv = false` barred) agrees in BOTH! -/
theorem equiv_law161_aug1_6_gap_refund :
    let mkIndivRefund (del claim : Day) (paid21 firstInGap : Option Bool) : GapRefundClaim :=
      { sale := toSpecBIndividualSale del true true true
        rateChargedBp := paid21.map (fun b => if b then pct 21 else pct 9)
        firstQualifyingInGap := firstInGap
        claimDay := claim }
    let mkMuniRefund (del claim : Day) (hasAdv paid21 : Bool) : GapRefundClaim :=
      { sale := toSpecBMunicipalitySale del hasAdv
        rateChargedBp := some (if paid21 then pct 21 else pct 9)
        firstQualifyingInGap := some false
        claimDay := claim }
    -- 12 pp spread
    law161ArtIIRefundRatePct = 12 ∧ refundRate.num = 1200 ∧ refundRate.den = 10000 ∧
    -- Delivery date boundaries: 2026-07-31 (out), 2026-08-01 / 03 / 06 (in), 2026-08-07 (out)
    law161ArtIIRefundEligibleVerdict (ymd 2026 7 31) true true (some true) (some true) = .value false ∧
    gapRefund (mkIndivRefund (ymd 2026 7 31) (ymd 2026 10 1) (some true) (some true)) =
      .value (.barred [.outsideGapWindow (ymd 2026 7 31)]) ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 1) true true (some true) (some true) = .value true ∧
    gapRefund (mkIndivRefund (ymd 2026 8 1) (ymd 2026 10 1) (some true) (some true)) =
      .value (.refundable 6000000) ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 3) true true (some true) (some true) = .value true ∧
    gapRefund (mkIndivRefund (ymd 2026 8 3) (ymd 2026 10 1) (some true) (some true)) =
      .value (.refundable 6000000) ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 6) true true (some true) (some true) = .value true ∧
    gapRefund (mkIndivRefund (ymd 2026 8 6) (ymd 2026 10 1) (some true) (some true)) =
      .value (.refundable 6000000) ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 7) true true (some true) (some true) = .value false ∧
    gapRefund (mkIndivRefund (ymd 2026 8 7) (ymd 2026 10 1) (some true) (some true)) =
      .value (.barred [.outsideGapWindow (ymd 2026 8 7)]) ∧
    -- Claim date boundary: 2026-09-30 vs 2026-10-01
    law161ArtIIRefundClaimableOn (ymd 2026 9 30) = false ∧
    gapRefund (mkIndivRefund (ymd 2026 8 3) (ymd 2026 9 30) (some true) (some true)) =
      .value (.barred [.claimBefore20261001 (ymd 2026 9 30)]) ∧
    law161ArtIIRefundClaimableOn (ymd 2026 10 1) = true ∧
    -- First-purchase & paid-21% gates
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 3) true true (some true) (some false) = .value false ∧
    gapRefund (mkIndivRefund (ymd 2026 8 3) (ymd 2026 10 1) (some true) (some false)) =
      .value (.barred [.notFirstQualifyingDwelling]) ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 3) true true (some true) none =
      .blocked (.missing [.transitionalAct 1612026]) ∧
    gapRefund (mkIndivRefund (ymd 2026 8 3) (ymd 2026 10 1) (some true) none) =
      .missing [.firstQualifyingInGap] ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 3) true true (some false) (some true) = .value false ∧
    gapRefund (mkIndivRefund (ymd 2026 8 3) (ymd 2026 10 1) (some false) (some true)) =
      .value (.barred [.rateNotStandard (pct 9)]) ∧
    -- Municipality Art. II(4) gap refund: eligible with advance contract, barred without
    law161MunicipalityGapRefundEligible (ymd 2026 8 3) true true true = true ∧
    gapRefund (mkMuniRefund (ymd 2026 8 3) (ymd 2026 10 1) true true) =
      .value (.refundable 24000000) ∧
    law161MunicipalityGapRefundEligible (ymd 2026 8 3) true true false = false ∧
    gapRefund (mkMuniRefund (ymd 2026 8 3) (ymd 2026 10 1) false true) =
      .value (.barred [.housing .noAdvanceContract]) := by
  decide +kernel

end RoFiscal.CrossCheck.VatDirectiveBridge_Equiv
