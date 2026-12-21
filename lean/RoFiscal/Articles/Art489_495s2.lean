-- ABOUTME: Verified Fiscal Code Title IX local tax surcharges, relief, 2026 adoption, indexation, competence, sanctions, budget allocation, and transitional rules (Arts. 489-495^2).
-- ABOUTME: Preserves all 10 protected supported rows (493(2)-(3),(4^1),(5)-(6), 494(1)-(3),(10), 495^1(1)) and existing TitleIX_Exemptions / TitleIX_Rem / TitleIX_X paths intact.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.CF.T10
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.LocalTaxes

namespace RoFiscal.Articles.TitleIX_Rem

open RoFiscal.Core

/-!
## Shared Title IX Local-Tax Rounding, Coverage, `Art. 489` Surcharge & `Art. 491` Indexation Primitives

Owned by `Art489_495s2` (`Art. 489(1)–(2)`, `Art. 491(1)–(4)`, `HG 1/2016 Titlul IX pct. 11 lit. n)`),
kept in `namespace RoFiscal.Articles.TitleIX_Rem` to preserve wire and catalog fully-qualified names.
-/

/-- The first fiscal year the corpus holds law text for. Paragraphs that no act amended from then on govern
    fiscal year 2025 in their stored wording. -/
def storedTextFirstYear : Nat := 2025

/-- The first fiscal year of the fee assessments. The wording of `Art. 489(2)` and `Art. 491` that governed
    fiscal year 2025 is stored in `fiscal_code_dated_articles.json` (consolidations of 1 January and 15 March
    2025), and their wording from 18 December 2025 in the current Code. A council that adopts no indexation
    owes the indexed maximum in every covered year: `Art. 491(3)` in the 2025 wording ("se aplică ...
    nivelurile maxime prevăzute de prezentul cod, indexate potrivit prevederilor alin. (1)"), `Art. 491(1)`
    for 2026, `OUG nr. 52/2026 art. II alin. (3)` for 2027 and `Art. 491(1^1)` after that. -/
def localFeeFirstCoveredYear : Nat := storedTextFirstYear

/-- The fiscal year whose indexed levels `OUG nr. 52/2026 art. II alin. (2)` rounds: "Nivelurile rezultate în
    urma indexării impozitelor și taxelor locale, în hotărârile autorităților deliberative, se rotunjesc la
    sutime, prin eliminarea cifrelor rezultate peste aceasta." The paragraph governs fiscal year 2027. -/
def indexedLevelsToHundredthsYear : Nat := 2027

/-- A fee assessment of `fiscalYear`. A year before `firstYear` is before coverage, also when a relief, fixed
    rate or refund bypasses the indexation calculation. A deadline can still fall in the next year. -/
def inLocalFeeYear {α : Type} (fiscalYear : Nat) (result : Verdict α)
    (firstYear : Nat := localFeeFirstCoveredYear) : Verdict α :=
  if fiscalYear < firstYear then .blocked (.beforeCoverage (ymd firstYear 1 1))
  else result

/-- `HG 1/2016 Titlul IX pct. 11 lit. n) (ii)–(iii)`: retain the first two decimal places of an
    intermediate local-tax calculation WITHOUT rounding (truncation toward zero). -/
def trunc2Decimals (q : Rat) : Rat :=
  if 0 ≤ q then
    (((100 * q).floor : Int) : Rat) / 100
  else
    -((((100 * (-q)).floor : Int) : Rat) / 100)

/-- A level of `fiscalYear` after the `Art. 491` indexation, cut to hundredths in `indexedLevelsToHundredthsYear`. -/
def indexedLevel (fiscalYear : Nat) (level : Rat) : Rat :=
  if fiscalYear == indexedLevelsToHundredthsYear then trunc2Decimals level else level

/-- Exact whole-leu half-up rounding (`HG 1/2016 Titlul IX pct. 11 lit. n)`, `DIV-03` resolution):
    fractions `< 50 bani` round down, fractions `≥ 50 bani` round up (magnitude-symmetric on negatives).
    NOTE (`pct. 11 lit. n) (ii)–(iv)`): apply `trunc2Decimals` at intermediate steps before an `Art. 489`
    surcharge, then apply `roundHalfUpLei` ONCE to the final payable claim. -/
def roundHalfUpLei (q : Rat) : Int :=
  Core.roundHalfUpUnit q

/-- Apply `HG 1/2016 Titlul IX pct. 11 lit. n)` whole-leu half-up rounding to an exact `Verdict Rat`. -/
def roundFinalClaimLei (v : Verdict Rat) : Verdict Int :=
  Core.Verdict.map roundHalfUpLei v

/-- Typed statutory blockers for `Art. 489` & `Art. 491`. -/
def blockerMissingArt491Indexation : Blocker := .missing [.transitionalAct 49101]
def blockerMissingHclDecision      (code : Nat) : Blocker := .disputed code
def blockerMissingArt489Quota      : Blocker := .disputed 48902

/-- `Art. 491(1)` inflation indexation & `Art. 489(1)–(2)` local additional quota context (`DIV-02`, `DIV-04`, `DIV-05`, `BUG 9`):
    - `fiscalYear < localFeeFirstCoveredYear`: before coverage. The wording of `Art. 489(2)` and `Art. 491` that
      governed earlier years is not stored.
    - from `localFeeFirstCoveredYear`: requires positive `cumulativeIndexFactor` (`f ≤ 0` blocks `.conflict 491 491`)
      AND explicit `hclAdoptedIndexation` (`none` blocks `.disputed 49101`; `some false` mandates the un-surcharged
      indexed statutory maximum `baseHi * factor`); the `Art. 489(2)` cap is `art489MaxQuotaForYear`. -/
structure LocalTaxContext where
  fiscalYear : Nat
  cumulativeIndexFactor : Option Rat := none
  hclAdoptedIndexation : Option Bool := none
  hclAdditionalQuotaRate : Option Rat := none
deriving DecidableEq, Repr

/-- `Art. 489(2)` maximum local additional quota rate of a fiscal year, read on its 1 January from
    `localAdditionalQuotaCap`: 50% in 2025, 100% from the wording of `Legea 239/2025 art. XII pct. 48`, in force
    from 18 December 2025. An earlier fiscal year is before coverage. -/
def art489MaxQuotaForYear (fiscalYear : Nat) : Verdict Rat :=
  (RoFiscal.Parameters.LocalTaxes.localAdditionalQuotaCap.eval (ymd fiscalYear 1 1)).map (·.toRat)

/-- From `localFeeFirstCoveredYear` the cap of `Art. 489(2)` is the step in force on 1 January. -/
theorem art489MaxQuotaForYear_covered (yr : Nat) (hyr : localFeeFirstCoveredYear ≤ yr) :
    art489MaxQuotaForYear yr =
      .value (RoFiscal.Parameters.LocalTaxes.localAdditionalQuotaCap.stepOn (ymd yr 1 1)).value.toRat := by
  have hfirst : RoFiscal.Parameters.LocalTaxes.localAdditionalQuotaCap.earliest.first ≤ ymd (yr : Int) 1 1 := by
    show ymd 2025 1 1 ≤ ymd (yr : Int) 1 1
    rcases Nat.lt_or_eq_of_le hyr with h | h
    · exact Int.le_of_lt (ymd_jan1_lt (by simp [localFeeFirstCoveredYear, storedTextFirstYear] at h; omega))
    · subst h; decide +kernel
  unfold art489MaxQuotaForYear
  rw [eval_covered _ _ hfirst (by intro stop h; simp [RoFiscal.Parameters.LocalTaxes.localAdditionalQuotaCap] at h)]
  rfl

/-- Before `localFeeFirstCoveredYear` the cap of `Art. 489(2)` is before coverage. -/
theorem art489MaxQuotaForYear_before (yr : Nat) (hyr : yr < localFeeFirstCoveredYear) :
    art489MaxQuotaForYear yr = .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1)) := by
  unfold art489MaxQuotaForYear
  rw [eval_before_coverage _ _
    (ymd_jan1_lt (by simp [localFeeFirstCoveredYear, storedTextFirstYear] at hyr ⊢; omega))]
  rfl

/-- Validate the `Art. 489(2)` additional quota of `fiscalYear` against `[0, art489MaxQuotaForYear]`. -/
def validateArt489Quota (qOpt : Option Rat) (fiscalYear : Nat := 2026) : Verdict (Option Rat) :=
  Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    match qOpt with
    | none => .value none
    | some q =>
        if q < 0 || maxQ < q then .blocked (.conflict 48902 48902)
        else .value (some q)

/-- Resolve the positive `Art. 491` cumulative inflation multiplier of a fiscal year from `localFeeFirstCoveredYear`. -/
def evalArt491Factor (ctx : LocalTaxContext) : Verdict Rat :=
  if ctx.fiscalYear < localFeeFirstCoveredYear then .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1))
  else
    match ctx.cumulativeIndexFactor with
    | none => .blocked blockerMissingArt491Indexation
    | some f => if f ≤ 0 then .blocked (.conflict 491 491) else .value f

/-- Validate a council-adopted rate `r` against `[lo, hi]` with versioned `Art. 489(1)–(2)` additional quota awareness. -/
def validateCouncilRateWithArt489 (code : Nat) (lo hi : Rat)
    (qOpt : Option Rat) (hclRateOpt : Option Rat) (fiscalYear : Nat := 2026) : Verdict Rat :=
  Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    Core.Verdict.bind (validateArt489Quota qOpt fiscalYear) fun qValidated =>
      match hclRateOpt with
      | none => .blocked (blockerMissingHclDecision code)
      | some r =>
          if r < lo then .blocked (.conflict code 491)
          else match qValidated with
          | some q =>
              if hi * (1 + q) < r then .blocked (.conflict code 48902)
              else .value r
          | none =>
              if r ≤ hi then .value r
              else if r ≤ hi * (1 + maxQ) then .blocked blockerMissingArt489Quota
              else .blocked (.conflict code 48902)

/-- Resolve a local-council fixed-leu rate within an `Art. 491(1)`-indexed statutory band `[baseLo, baseHi]`
    and the `Art. 489(1)–(2)` additional quota (`art489MaxQuotaForYear`). A council that adopts no indexation owes
    the indexed maximum (`localFeeFirstCoveredYear`). -/
def evalIndexedBandRate (code : Nat) (baseLo baseHi : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if baseLo < 0 || baseHi < baseLo then .blocked (.conflict code 491)
  else Core.Verdict.bind (validateArt489Quota ctx.hclAdditionalQuotaRate ctx.fiscalYear) fun _ =>
    Core.Verdict.bind (evalArt491Factor ctx) fun factor =>
      let lo := indexedLevel ctx.fiscalYear (baseLo * factor)
      let hi := indexedLevel ctx.fiscalYear (baseHi * factor)
      match ctx.hclAdoptedIndexation with
      | none => .blocked (.disputed 49101)
      | some false => .value hi
      | some true =>
          validateCouncilRateWithArt489 code lo hi ctx.hclAdditionalQuotaRate hclRateOpt ctx.fiscalYear

/-- Resolve a local-council fixed-leu rate bounded by an `Art. 491(1)`-indexed upper cap `[0, baseCap]`. -/
def evalIndexedCappedRate (code : Nat) (baseCap : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat) : Verdict Rat :=
  evalIndexedBandRate code 0 baseCap ctx hclRateOpt

/-- Validate a local-council percentage rate (NOT indexed by `Art. 491`, MAY carry a versioned `Art. 489(1)–(2)`
    additional quota of up to `+100%`). -/
def evalPercentRateWithArt489 (code : Nat) (lo hi : Rat)
    (qOpt : Option Rat) (hclRateOpt : Option Rat) (fiscalYear : Nat := 2026) : Verdict Rat :=
  inLocalFeeYear fiscalYear <|
  if lo < 0 || hi < lo then .blocked (.conflict code code)
  else Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    Core.Verdict.bind (validateArt489Quota qOpt fiscalYear) fun qValidated =>
      match hclRateOpt with
      | none => .blocked (blockerMissingHclDecision code)
      | some r =>
          if r < lo then .blocked (.conflict code code)
          else match qValidated with
          | some q =>
              if hi * (1 + q) < r then .blocked (.conflict code 48902)
              else .value r
          | none =>
              if r ≤ hi then .value r
              else if r ≤ hi * (1 + maxQ) then .blocked blockerMissingArt489Quota
              else .blocked (.conflict code 48902)

/-- Structured result of applying an `Art. 489(1)–(2)` local additional quota surcharge (`BUG 7`),
    preserving BOTH the exact unrounded analytical value and the `HG 1/2016 Titlul IX pct. 11 lit. n) (iii)–(iv)`
    prescribed two-decimal intermediate truncation & final whole-leu payable amount. -/
structure SurchargedClaimResult where
  exactAnalyticalLei : Rat        -- Unrounded `baseTaxExact * (1 + q)`
  intermediateBase2dpLei : Rat    -- `trunc2Decimals baseTaxExact` (HG pct. 11 lit. n) (iii))
  surchargedPreRoundLei : Rat     -- `intermediateBase2dpLei * (1 + q)`
  payableLei : Int                -- `roundHalfUpLei surchargedPreRoundLei` (HG pct. 11 lit. n) (iv))
deriving DecidableEq, Repr

/-- Apply an explicit versioned `Art. 489(1)–(2)` local additional surcharge to an unrounded `*Exact`
    local fee/tax (analytical unrounded value). -/
def evalArt489SurchargeExact (baseTaxExact : Rat) (additionalQuotaRate : Rat)
    (fiscalYear : Nat := 2026) : Verdict Rat :=
  inLocalFeeYear fiscalYear <|
  if baseTaxExact < 0 then .blocked (.conflict 489 489)
  else Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    if additionalQuotaRate < 0 || maxQ < additionalQuotaRate then .blocked (.conflict 48902 48902)
    else .value (baseTaxExact * (1 + additionalQuotaRate))

/-- Apply an explicit versioned `Art. 489(1)–(2)` local additional surcharge following `HG 1/2016
    Titlul IX pct. 11 lit. n) (ii)–(iv)`: truncates the intermediate base to 2 decimal places (`trunc2Decimals`)
    before applying `(1 + q)` and rounding half-up to whole lei, while preserving the exact analytical value! -/
def evalArt489SurchargePayable (baseTaxExact : Rat) (additionalQuotaRate : Rat)
    (fiscalYear : Nat := 2026) : Verdict SurchargedClaimResult :=
  inLocalFeeYear fiscalYear <|
  if baseTaxExact < 0 then .blocked (.conflict 489 489)
  else Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    if additionalQuotaRate < 0 || maxQ < additionalQuotaRate then .blocked (.conflict 48902 48902)
    else
      let exact := baseTaxExact * (1 + additionalQuotaRate)
      let base2dp := trunc2Decimals baseTaxExact
      let surcharged := base2dp * (1 + additionalQuotaRate)
      .value ⟨exact, base2dp, surcharged, roundHalfUpLei surcharged⟩

/-- Apply `HG 1/2016 Titlul IX pct. 11 lit. n) (iii)–(iv)` intermediate two-decimal truncation
    before an `Art. 476(2)` discretionary relief multiplier (`mult ∈ [0, 1]`) and final whole-leu
    half-up rounding (e.g., `10.556` base fee with `10%` relief -> `10.55 * 0.9 = 9.495 -> 9 lei`). -/
def roundClaimWithRelief (baseFeeExact mult : Rat) : Int :=
  if mult == 0 then 0
  else if mult == 1 then roundHalfUpLei baseFeeExact
  else roundHalfUpLei (trunc2Decimals baseFeeExact * mult)

/-- Apply `HG 1/2016 Titlul IX pct. 11 lit. n) (iii)–(iv)` intermediate two-decimal truncation
    for a percentage tax (`Art. 477`, `Art. 481`) when an `Art. 489(1)–(2)` additional quota `q > 0`
    is embedded in the resolved council rate `rate`: truncates the pre-surcharge base tax
    `taxableBase * (rate / (1 + q))` to 2 decimal places before applying `(1 + q)` and final rounding. -/
def roundPercentTaxWithArt489 (taxableBase rate : Rat) (qOpt : Option Rat) : Int :=
  match qOpt with
  | some q =>
      if 0 < q then
        let base2dp := trunc2Decimals (taxableBase * (rate / (1 + q)))
        roundHalfUpLei (base2dp * (1 + q))
      else
        roundHalfUpLei (taxableBase * rate)
  | none => roundHalfUpLei (taxableBase * rate)

/-- Apply `HG 1/2016 Titlul IX pct. 11 lit. n) (iii)` two-decimal intermediate truncation before
    an active `Art. 489(1)–(2)` additional quota embedded in a resolved council rate. -/
def applyIntermediateArt489OnRate (ctx : LocalTaxContext) (amount : Rat) : Rat :=
  match ctx.hclAdditionalQuotaRate with
  | some q =>
      if 0 < q && ctx.hclAdoptedIndexation == some true then
        trunc2Decimals (amount / (1 + q)) * (1 + q)
      else
        amount
  | none => amount

end RoFiscal.Articles.TitleIX_Rem

namespace RoFiscal.Articles.Art489_495s2

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-- Exact half-up percentage computation on natural amounts (`≥ 0.5` rounds up). -/
def natPctHalfUp (base pct : Nat) : Nat :=
  Core.roundHalfUpDivNat (base * pct) 100

/-- Exact half-up rounding of a non-negative `Rat` to `Nat` (`≥ 0.5` rounds up). -/
def ratRoundHalfUpNat (r : Rat) : Nat :=
  Core.roundHalfUpNat r

/-- First Mon-Fri working day of October in `year` (Art. 491(2) EU Official Journal EUR rate date). -/
def firstWorkingDayOfOctober491 (year : Int) : Day :=
  let oct1 := ymd year 10 1
  let dow := Int.emod (oct1 + 3) 7
  if dow == 5 then oct1 + 2
  else if dow == 6 then oct1 + 1
  else oct1

/-- HG 1/2016, Title IX point 11(n): round the liability once, after the increase. -/
private def wholeLeiBani (amount : Nat) : Nat := Core.roundHalfUpBani amount

private def optFact {α : Type} (v : Option α) (key : FactKey) : List FactKey :=
  if v.isNone then [key] else []

/-- A bonus rounded to whole lei cannot exceed 10% of the assessed tax. -/
private def bonusBani495 (assessed : Nat) (pct : Rat) : Nat :=
  min (ratRoundHalfUpNat ((assessed : Rat) * pct / 10000) * 100) (assessed / 1000 * 100)

/-- Corpus leaf pins for Title IX Articles 489, 489^1, 489^2, 490, 491, 492, 493, 494, 495, 495^1, and 495^2. -/
def art489_495s2CorpusPins : List RoFiscal.Corpus.ArtRec :=
  [ RoFiscal.Generated.CF.T10.a_48900
  , RoFiscal.Generated.CF.T10.a_48901
  , RoFiscal.Generated.CF.T10.a_48902
  , RoFiscal.Generated.CF.T10.a_49000
  , RoFiscal.Generated.CF.T10.a_49100
  , RoFiscal.Generated.CF.T10.a_49200
  , RoFiscal.Generated.CF.T10.a_49300
  , RoFiscal.Generated.CF.T10.a_49400
  , RoFiscal.Generated.CF.T10.a_49500
  , RoFiscal.Generated.CF.T10.a_49501
  , RoFiscal.Generated.CF.T10.a_49502 ]

/-!
## 1. Article 489(1)-(8) — Local Additional Quotas and Neglected or Uncultivated Property Surcharges
-/

inductive Art489SurchargeTrack where
  | additionalQuotaArt489_1_2_3
      (isJudicialStampDutyArt494_10_b : Option Bool)
      (hasExecutiveProposalArt489_1 : Option Bool)
      (deliberativeCriteriaAdoptedArt489_3 : Option Bool)
      (additionalQuotaPct : Option Rat)
      (baseTaxAtMaxLevelBani : Option Nat)
  | uncultivatedAgriculturalLandArt489_4
      (consecutiveUncultivatedYears : Option Nat)
      (isThirdOrLaterYear : Option Bool)
      (councilConditionsAdopted : Option Bool)
      (eligibleUseAndBothAnnualReportsServedHg167 : Option Bool)
      (individualDecisionAndFollowingTaxYearHg167 : Option Bool)
      (surchargePct : Option Rat)
      (baseLandTaxBani : Option Nat)
  | neglectedBuiltUpAreaPropertyArt489_5_6_7_8
      (isBuiltUpAreaBuildingOrLand : Option Bool)
      (classificationCriteriaAdoptedArt489_6 : Option Bool)
      (individualHclWithStreetNomenclatureArt489_7_8 : Option Bool)
      (validPermitAndWorksNotifiedToBothHg168 : Option Bool)
      (noticeAndUnremediedFindingForCurrentOwnerHg168 : Option Bool)
      (surchargePct : Option Rat)
      (basePropertyTaxBani : Option Nat)
  | unknown
  deriving Repr, DecidableEq

structure Art489Facts where
  track : Art489SurchargeTrack
  deriving Repr, DecidableEq

inductive Art489OutcomeStatus where
  | validAdditionalQuotaAppliedArt489_1_2_3
  | invalidAdditionalQuotaExcludedOrExceeds100PctOrMissingAuthorityArt489_1_3
  | noAgriculturalIncreaseHg167
  | validUncultivatedLandSurchargeAppliedArt489_4
  | invalidUncultivatedLandPreconditionsOrExceeds500PctArt489_4
  | permittedWorksExceptionHg168
  | validNeglectedBuiltUpAreaSurchargeIndividualHclArt489_5_8
  | invalidNeglectedPropertyPreconditionsOrExceeds500PctArt489_5_8
  | needsEvidence
  deriving Repr, DecidableEq

structure Art489Result where
  outcomeStatus : Art489OutcomeStatus
  surchargedTaxBani : Option Nat
  surchargeAddedBani : Option Nat
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art489MissingFacts (f : Art489Facts) : List FactKey :=
  match f.track with
  | .unknown => [FactKey.inputFact "f_track" []]
  | .additionalQuotaArt489_1_2_3 stamp prop crit pct base =>
      if stamp.isNone then
        [FactKey.inputFact "f_track_additional_quota_art489_1_2_3_is_judicial_stamp_duty_art494_10_b" []]
      else
        optFact prop (FactKey.inputFact "f_track_additional_quota_art489_1_2_3_has_executive_proposal_art489_1" []) ++
        optFact crit (FactKey.inputFact "f_track_additional_quota_art489_1_2_3_deliberative_criteria_adopted_art489_3" []) ++
        optFact pct (FactKey.inputFact "f_track_additional_quota_art489_1_2_3_additional_quota_pct" []) ++
        optFact base (FactKey.inputFact "f_track_additional_quota_art489_1_2_3_base_tax_at_max_level_lei" [])
  | .uncultivatedAgriculturalLandArt489_4 yrs third cond reports decision pct base =>
      let g1 :=
        optFact yrs (FactKey.inputFact "f_track_uncultivated_agricultural_land_art489_4_consecutive_uncultivated_years" []) ++
        optFact third (FactKey.inputFact "f_track_uncultivated_agricultural_land_art489_4_is_third_or_later_year" []) ++
        optFact cond (FactKey.inputFact "f_track_uncultivated_agricultural_land_art489_4_council_conditions_adopted" []) ++
        optFact reports (FactKey.inputFact "f_track_uncultivated_agricultural_land_art489_4_eligible_use_and_both_annual_reports_served_hg167" []) ++
        optFact decision (FactKey.inputFact "f_track_uncultivated_agricultural_land_art489_4_individual_decision_and_following_tax_year_hg167" [])
      if !g1.isEmpty then g1
      else
        optFact pct (FactKey.inputFact "f_track_uncultivated_agricultural_land_art489_4_surcharge_pct" []) ++
        optFact base (FactKey.inputFact "f_track_uncultivated_agricultural_land_art489_4_base_land_tax_lei" [])
  | .neglectedBuiltUpAreaPropertyArt489_5_6_7_8 intra crit indiv excepted finding pct base =>
      let g1 :=
        optFact intra (FactKey.inputFact "f_track_neglected_built_up_area_property_art489_5_6_7_8_is_built_up_area_building_or_land" []) ++
        optFact excepted (FactKey.inputFact "f_track_neglected_built_up_area_property_art489_5_6_7_8_valid_permit_and_works_notified_to_both_hg168" [])
      if !g1.isEmpty then g1
      else
        let g2 :=
          optFact crit (FactKey.inputFact "f_track_neglected_built_up_area_property_art489_5_6_7_8_classification_criteria_adopted_art489_6" []) ++
          optFact indiv (FactKey.inputFact "f_track_neglected_built_up_area_property_art489_5_6_7_8_individual_hcl_with_street_nomenclature_art489_7_8" []) ++
          optFact finding (FactKey.inputFact "f_track_neglected_built_up_area_property_art489_5_6_7_8_notice_and_unremedied_finding_for_current_owner_hg168" [])
        if !g2.isEmpty then g2
        else
          optFact pct (FactKey.inputFact "f_track_neglected_built_up_area_property_art489_5_6_7_8_surcharge_pct" []) ++
          optFact base (FactKey.inputFact "f_track_neglected_built_up_area_property_art489_5_6_7_8_base_property_tax_lei" [])

/-- Article 489 and HG Title IX points 11(n), 167 and 168. The displayed surcharge
    is in bani. The final tax uses the exact product, never the displayed intermediate. -/
def evalArt489LocalSurchargesAndNeglectedProperty (f : Art489Facts) :
    Verdict Art489Result :=
  let need : Verdict Art489Result := .value ⟨.needsEvidence, none, none, art489MissingFacts f⟩
  let deny := fun st => Verdict.value (Art489Result.mk st none none [])
  let applyRate := fun (st : Art489OutcomeStatus) (base : Nat) (pct : Rat) =>
    let added := (base : Rat) * pct / 100
    let payable := ratRoundHalfUpNat ((base + added) / 100) * 100
    Verdict.value (Art489Result.mk st (some payable) (some (ratRoundHalfUpNat added)) [])
  match f.track with
  | .unknown => need
  | .additionalQuotaArt489_1_2_3 stamp prop crit pct base =>
      if stamp == some true || prop == some false || crit == some false ||
          pct.any (fun r => r ≤ 0 || r > 100) then
        deny .invalidAdditionalQuotaExcludedOrExceeds100PctOrMissingAuthorityArt489_1_3
      else
        match stamp, prop, crit, pct, base with
        | some false, some true, some true, some r, some b => applyRate .validAdditionalQuotaAppliedArt489_1_2_3 b r
        | _, _, _, _, _ => need
  | .uncultivatedAgriculturalLandArt489_4 yrs third cond reports decision pct base =>
      if pct == some 0 then
        .value ⟨.noAgriculturalIncreaseHg167, base.map wholeLeiBani, some 0, []⟩
      else if yrs.any (· < 2) || [third, cond, reports, decision].contains (some false) ||
          pct.any (fun r => r < 0 || r > 500) then
        deny .invalidUncultivatedLandPreconditionsOrExceeds500PctArt489_4
      else
        match yrs, third, cond, reports, decision, pct, base with
        | some _, some true, some true, some true, some true, some r, some b =>
            applyRate .validUncultivatedLandSurchargeAppliedArt489_4 b r
        | _, _, _, _, _, _, _ => need
  | .neglectedBuiltUpAreaPropertyArt489_5_6_7_8 intra crit indiv excepted finding pct base =>
      if excepted == some true then deny .permittedWorksExceptionHg168
      else if [intra, crit, indiv, finding].contains (some false) ||
          pct.any (fun r => r ≤ 0 || r > 500) then
        deny .invalidNeglectedPropertyPreconditionsOrExceeds500PctArt489_5_8
      else
        match intra, crit, indiv, excepted, finding, pct, base with
        | some true, some true, some true, some false, some true, some r, some b =>
            applyRate .validNeglectedBuiltUpAreaSurchargeIndividualHclArt489_5_8 b r
        | _, _, _, _, _, _, _ => need

/-!
## 2. Articles 489^1(1)-(4) & 489^2(1)-(4) — Local Council Relief Cap (5% / HG 323 & 395/1996) & 2026 Adoption / Transfer Suspension
-/

inductive Art489_1_2Track where
  | localReliefSchemeArt489_1_1_2_3_4
      (hasCostBenefitAndCouncilCriteriaArt489_1_1_2 : Option Bool)
      (durationFiscalYears : Option Nat)
      (councilAdoptionDate : Option Day)
      (appliesTo2027AndInterimReviewDone : Option Bool)
      (isHg323Or395_1996ExemptUatArt489_1_4 : Option Bool)
      (plannedTotalReliefBani : Option Nat)
      (priorYearReceiptsUpToDayBeforeAdoptionBani : Option Nat)
  | adoption2026AndCommunicationArt489_2_1_2
      (isBucharestMunicipality : Option Bool)
      (adoptedByCompetentCouncil : Option Bool)
      (adoptionDate : Option Day)
      (communicatedToDgrfpAjfpDate : Option Day)
  | transferSuspensionAndResumptionArt489_2_3_4
      (failed3WorkingDayCommunicationArt489_2_2 : Option Bool)
      (isProtectedPayrollOrDisabilitySocialPayment : Option Bool)
      (ownRevenuesSufficientForProtectedPayment : Option Bool)
      (suspendedUnderOtherLaw : Option Bool)
      (proved2026HclApprovalDate : Option Day)
      (approvalProofPresented : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art489_1_2Facts where
  track : Art489_1_2Track
  deriving Repr, DecidableEq

inductive Art489_1_2OutcomeStatus where
  | reliefSchemeCompliantWithin5PctCapArt489_1
  | reliefSchemeCompliant5PctCapExemptHg323Or395Art489_1_4
  | reliefSchemeInvalidDurationDeadlineCriteriaReviewOrExceeds5PctArt489_1
  | adoption2026AndCommunicationTimelyArt489_2_1_2
  | cgmbBucharestAdoption2026AndCommunicationTimelyArt489_2_1_2
  | beforeOug78CommencementRequiresReview
  | invalidAdoptingAuthorityArt489_2_1
  | lateAdoptionTimelyCommunicationArt489_2_1
  | lateCommunicationTriggersSuspensionArt489_2_2_3
  | lateAdoptionAndLateCommunicationArt489_2_1_3
  | stateTransfersSuspendedExceptProtectedPaymentsArt489_2_3
  | protectedPayrollOrSocialPaymentAllowedWhenOwnRevInsufficientArt489_2_3
  | priorSuspensionUnderOtherLawRemainsMaintainedArt489_2_3
  | stateTransfersResumedOnApprovalProofDateArt489_2_4
  | noTransferSuspensionTriggeredArt489_2_3
  | needsEvidence
  deriving Repr, DecidableEq

structure Art489_1_2Result where
  outcomeStatus : Art489_1_2OutcomeStatus
  maxAllowed5PctReliefBani : Option Nat
  communicationDeadline3WorkingDays : Option Day
  resumptionDate : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art489_1_2MissingFacts (f : Art489_1_2Facts) : List FactKey :=
  match f.track with
  | .unknown => [FactKey.inputFact "f_track" []]
  | .localReliefSchemeArt489_1_1_2_3_4 cbOpt durOpt adoptOpt rev2027Opt hgExemptOpt planOpt recOpt =>
      if cbOpt.isNone || durOpt.isNone || adoptOpt.isNone then
        optFact cbOpt (FactKey.inputFact "f_track_local_relief_scheme_art489_1_1_2_3_4_has_cost_benefit_and_council_criteria_art489_1_1_2" []) ++
        optFact durOpt (FactKey.inputFact "f_track_local_relief_scheme_art489_1_1_2_3_4_duration_fiscal_years" []) ++
        optFact adoptOpt (FactKey.inputFact "f_track_local_relief_scheme_art489_1_1_2_3_4_council_adoption_date" [])
      else if durOpt == some 2 && rev2027Opt.isNone then
        [FactKey.inputFact "f_track_local_relief_scheme_art489_1_1_2_3_4_applies_to2027_and_interim_review_done" []]
      else if hgExemptOpt.isNone then
        [FactKey.inputFact "f_track_local_relief_scheme_art489_1_1_2_3_4_is_hg323_or395_1996_exempt_uat_art489_1_4" []]
      else if hgExemptOpt == some false then
        optFact planOpt (FactKey.inputFact "f_track_local_relief_scheme_art489_1_1_2_3_4_planned_total_relief_lei" []) ++
        optFact recOpt (FactKey.inputFact "f_track_local_relief_scheme_art489_1_1_2_3_4_prior_year_receipts_up_to_day_before_adoption_lei" [])
      else []
  | .adoption2026AndCommunicationArt489_2_1_2 buchOpt compOpt adoptOpt commOpt =>
      optFact buchOpt (FactKey.inputFact "f_track_adoption2026_and_communication_art489_2_1_2_is_bucharest_municipality" []) ++
      optFact compOpt (FactKey.inputFact "f_track_adoption2026_and_communication_art489_2_1_2_adopted_by_competent_council" []) ++
      optFact adoptOpt (FactKey.inputFact "f_track_adoption2026_and_communication_art489_2_1_2_adoption_date" []) ++
      optFact commOpt (FactKey.inputFact "f_track_adoption2026_and_communication_art489_2_1_2_communicated_to_dgrfp_ajfp_date" [])
  | .transferSuspensionAndResumptionArt489_2_3_4 failOpt protOpt ownSuffOpt otherLawOpt proofDayOpt proved =>
      if otherLawOpt.isNone then
        [FactKey.inputFact "f_track_transfer_suspension_and_resumption_art489_2_3_4_suspended_under_other_law" []]
      else if failOpt.isNone then
        [FactKey.inputFact "f_track_transfer_suspension_and_resumption_art489_2_3_4_failed3_working_day_communication_art489_2_2" []]
      else if otherLawOpt == some false && failOpt == some true then
        if proved.isNone then
          [FactKey.inputFact "f_track_transfer_suspension_and_resumption_art489_2_3_4_approval_proof_presented" []]
        else if proved == some true then
          optFact proofDayOpt (FactKey.inputFact "f_track_transfer_suspension_and_resumption_art489_2_3_4_proved2026_hcl_approval_date" [])
        else if protOpt.isNone then
          [FactKey.inputFact "f_track_transfer_suspension_and_resumption_art489_2_3_4_is_protected_payroll_or_disability_social_payment" []]
        else
          optFact ownSuffOpt (FactKey.inputFact "f_track_transfer_suspension_and_resumption_art489_2_3_4_own_revenues_sufficient_for_protected_payment" [])
      else []

def evalArt489s1And489s2LocalReliefAndAdoptionTransferSuspension (f : Art489_1_2Facts) :
    Verdict Art489_1_2Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩
  | .localReliefSchemeArt489_1_1_2_3_4 cbOpt durOpt adoptOpt rev2027Opt hgExemptOpt planOpt recOpt =>
      -- OUG 78/2025 Art. I(4), II and III. Prior acts require a separate historical check.
      if adoptOpt.any (· < ymd 2025 12 18) then
        .value ⟨.beforeOug78CommencementRequiresReview, none, none, none, []⟩
      else match cbOpt, durOpt, adoptOpt with
      | some cb, some dur, some adoptDay =>
          let cutoff2025 := ymd 2025 12 31
          if !cb || dur == 0 || dur > 2 || adoptDay > cutoff2025 then
            .value ⟨.reliefSchemeInvalidDurationDeadlineCriteriaReviewOrExceeds5PctArt489_1,
                    none, none, none, []⟩
          else if dur == 2 && rev2027Opt == some false then
            .value ⟨.reliefSchemeInvalidDurationDeadlineCriteriaReviewOrExceeds5PctArt489_1,
                    none, none, none, []⟩
          else if dur == 2 && rev2027Opt.isNone then
            .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩
          else
            match hgExemptOpt with
            | none => .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩
            | some true =>
                .value ⟨.reliefSchemeCompliant5PctCapExemptHg323Or395Art489_1_4,
                        none, none, none, []⟩
            | some false =>
                match planOpt, recOpt with
                | some planned, some receipts =>
                    -- The largest admissible whole-ban amount may never exceed the exact cap.
                    let cap5 := receipts / 20
                    if planned * 100 ≤ receipts * 5 then
                      .value ⟨.reliefSchemeCompliantWithin5PctCapArt489_1,
                              some cap5, none, none, []⟩
                    else
                      .value ⟨.reliefSchemeInvalidDurationDeadlineCriteriaReviewOrExceeds5PctArt489_1,
                              some cap5, none, none, []⟩
                | _, _ => .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩
      | _, _, _ => .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩
  | .adoption2026AndCommunicationArt489_2_1_2 buchOpt compOpt adoptOpt commOpt =>
      if adoptOpt.any (fun a => commOpt.any (· < a)) then
        .blocked (.conflict 48921 48921)
      else if adoptOpt.any (· < ymd 2025 12 18) then
        .value ⟨.beforeOug78CommencementRequiresReview, none, none, none, []⟩
      else if compOpt == some false then
        .value ⟨.invalidAdoptingAuthorityArt489_2_1, none, none, none, []⟩
      else
        match buchOpt, compOpt, adoptOpt with
        | some isBuch, some true, some adoptDay =>
            Core.Verdict.bind (Procedure.CpfBridge.addWorkingDaysVerdict adoptDay 3) fun dueDay =>
              match commOpt with
              | none => .value ⟨.needsEvidence, none, some dueDay, none, art489_1_2MissingFacts f⟩
              | some commDay =>
                  -- Paragraph (3) cross-refers only to breach of the communication duty.
                  let late := adoptDay > ymd 2025 12 31
                  let st : Art489_1_2OutcomeStatus :=
                    if commDay > dueDay then
                      if late then .lateAdoptionAndLateCommunicationArt489_2_1_3
                      else .lateCommunicationTriggersSuspensionArt489_2_2_3
                    else if late then .lateAdoptionTimelyCommunicationArt489_2_1
                    else if isBuch then .cgmbBucharestAdoption2026AndCommunicationTimelyArt489_2_1_2
                    else .adoption2026AndCommunicationTimelyArt489_2_1_2
                  .value ⟨st, none, some dueDay, none, []⟩
        | _, _, _ => .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩
  | .transferSuspensionAndResumptionArt489_2_3_4 failOpt protOpt ownSuffOpt otherLawOpt proofDayOpt proved =>
      match otherLawOpt with
      | none => .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩
      | some true =>
          .value ⟨.priorSuspensionUnderOtherLawRemainsMaintainedArt489_2_3,
                  none, none, none, []⟩
      | some false =>
          match failOpt with
          | none => .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩
          | some false =>
              .value ⟨.noTransferSuspensionTriggeredArt489_2_3,
                      none, none, none, []⟩
          | some true =>
              match proofDayOpt with
              | some pDay =>
                  if proved == some false then
                    .blocked (.conflict 48922 48922)
                  else if pDay < ymd 2025 12 18 then
                    .value ⟨.beforeOug78CommencementRequiresReview, none, none, none, []⟩
                  else
                    .value ⟨.stateTransfersResumedOnApprovalProofDateArt489_2_4,
                            none, none, some pDay, []⟩
              | none =>
                  if proved != some false then .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩
                  else match protOpt, ownSuffOpt with
                  | some true, some false =>
                      .value ⟨.protectedPayrollOrSocialPaymentAllowedWhenOwnRevInsufficientArt489_2_3,
                              none, none, none, []⟩
                  | some false, _ | some true, some true =>
                      .value ⟨.stateTransfersSuspendedExceptProtectedPaymentsArt489_2_3,
                              none, none, none, []⟩
                  | _, _ => .value ⟨.needsEvidence, none, none, none, art489_1_2MissingFacts f⟩

/-!
## 3. Article 491(1)-(4) — Annual Inflation Indexation & Heavy Goods Vehicle Euro/Directive 1999/62/EC Indexation
-/

inductive Art491IndexationTrack where
  | generalLeiTaxInflation2026Art491_1_4
      (isExcludedArt457Or465_4_7Or470_2_3_1 : Option Bool)
      (councilIndexedIn2025ByDec31 : Option Bool)
      (priorYearInflationPct : Option Rat)
      (baseAmountOrMaxLevelBani : Option Nat)
  | heavyGoodsVehicleEuroArt491_2_3_4
      (councilOrCgmbAdoptedByDec31_2025 : Option Bool)
      (eurRateReferenceDate : Option Day)
      (firstOctWorkingDayEurRonRate : Option Rat)
      (directive1999_62MinEur : Option Rat)
  | unknown
  deriving Repr, DecidableEq

structure Art491Facts where
  track : Art491IndexationTrack
  deriving Repr, DecidableEq

inductive Art491OutcomeStatus where
  | excludedFromArt491_1InflationIndexation
  | councilInflationIndexationAppliedFor2026Art491_1_4
  | omitted2025IndexationAppliesIndexedMaxLevelsArt491_1
  | negativeInflationNoUpwardIndexationAppliedArt491_1
  | hgvEuroIndexationApprovedForNextFiscalYearArt491_2_4
  | hgvIndexationMissingCouncilOrCgmbApprovalByDec31_2025Art491_3_4
  | needsEvidence
  deriving Repr, DecidableEq

structure Art491Result where
  outcomeStatus : Art491OutcomeStatus
  indexedAmountBani : Option Nat
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art491MissingFacts (f : Art491Facts) : List FactKey :=
  match f.track with
  | .unknown => [FactKey.inputFact "f_track" []]
  | .generalLeiTaxInflation2026Art491_1_4 exclOpt idxOpt inflOpt baseOpt =>
      if exclOpt.isNone then
        [FactKey.inputFact "f_track_general_lei_tax_inflation2026_art491_1_4_is_excluded_art457_or465_4_7_or470_2_3_1" []]
      else
        optFact idxOpt (FactKey.inputFact "f_track_general_lei_tax_inflation2026_art491_1_4_council_indexed_in2025_by_dec31" []) ++
        optFact inflOpt (FactKey.inputFact "f_track_general_lei_tax_inflation2026_art491_1_4_prior_year_inflation_pct" []) ++
        optFact baseOpt (FactKey.inputFact "f_track_general_lei_tax_inflation2026_art491_1_4_base_amount_or_max_level_lei" [])
  | .heavyGoodsVehicleEuroArt491_2_3_4 apprOpt refDateOpt rateOpt minEurOpt =>
      optFact apprOpt (FactKey.inputFact "f_track_heavy_goods_vehicle_euro_art491_2_3_4_council_or_cgmb_adopted_by_dec31_2025" []) ++
      optFact refDateOpt (FactKey.inputFact "f_track_heavy_goods_vehicle_euro_art491_2_3_4_eur_rate_reference_date" []) ++
      optFact rateOpt (FactKey.inputFact "f_track_heavy_goods_vehicle_euro_art491_2_3_4_first_oct_working_day_eur_ron_rate" []) ++
      optFact minEurOpt (FactKey.inputFact "f_track_heavy_goods_vehicle_euro_art491_2_3_4_directive1999_62_min_eur" [])

def evalArt491LocalTaxInflationAndHgvEuroIndexation (f : Art491Facts) :
    Verdict Art491Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, art491MissingFacts f⟩
  | .generalLeiTaxInflation2026Art491_1_4 exclOpt idxOpt inflOpt baseOpt =>
      if exclOpt == some true then
        .value ⟨.excludedFromArt491_1InflationIndexation, none, []⟩
      else
        match exclOpt, idxOpt, inflOpt, baseOpt with
        | some false, some idxDone, some inflPct, some baseBani =>
            if decide (inflPct < (0 : Rat)) then
              .value ⟨.negativeInflationNoUpwardIndexationAppliedArt491_1, some baseBani, []⟩
            else
              let factor : Rat := (1 : Rat) + inflPct / (100 : Rat)
              let indexed := ratRoundHalfUpNat ((baseBani : Rat) * factor)
              if idxDone then
                .value ⟨.councilInflationIndexationAppliedFor2026Art491_1_4, some indexed, []⟩
              else
                .value ⟨.omitted2025IndexationAppliesIndexedMaxLevelsArt491_1, some indexed, []⟩
        | _, _, _, _ => .value ⟨.needsEvidence, none, art491MissingFacts f⟩
  | .heavyGoodsVehicleEuroArt491_2_3_4 apprOpt refDateOpt rateOpt minEurOpt =>
      match apprOpt, refDateOpt, rateOpt, minEurOpt with
      | some appr, some refDay, some eurRate, some minEur =>
          if decide (eurRate ≤ (0 : Rat)) || decide (minEur < (0 : Rat)) then
            .blocked (.conflict 49121 49121)
          else if refDay != firstWorkingDayOfOctober491 2025 then
            .blocked (.conflict 49122 49122)
          else
            let indexedBani := ratRoundHalfUpNat (minEur * eurRate * (100 : Rat))
            if appr then
              .value ⟨.hgvEuroIndexationApprovedForNextFiscalYearArt491_2_4, some indexedBani, []⟩
            else
              .value ⟨.hgvIndexationMissingCouncilOrCgmbApprovalByDec31_2025Art491_3_4, some indexedBani, []⟩
      | _, _, _, _ => .value ⟨.needsEvidence, none, art491MissingFacts f⟩

/-!
## 4. Articles 490, 492 & 493(1),(4),(7),(8) — Institutional Competence, Ticketing Breaches, Council Fine Indexation & OG 2/2001
Preserves all 5 protected supported provisions `493(2),(3),(4^1),(5),(6)` untouched.
-/

inductive Art490To493Track where
  | localControlAndCollectionArt490
      (isLocalTaxOrRelatedFineOrPenalty : Option Bool)
  | implementingNormsCompetenceArt492
      (draftedJointlyByMfpAndMdrap : Option Bool)
  | liabilityAndOg2_2001RegimeArt493_1_8
      (constitutesCriminalOffence : Option Bool)
      (isTitleIXContravention : Option Bool)
      (isDisciplinaryBreach : Option Bool)
  | ticketingBreachAndFineIndexationArt493_4_7
      (breachedTicketingTechnicalNormsArt493_4 : Option Bool)
      (isLegalPersonArt493_5 : Option Bool)
      (councilIndexationFactorPctArt491 : Option Rat)
  | unknown
  deriving Repr, DecidableEq

structure Art490To493Facts where
  track : Art490To493Track
  deriving Repr, DecidableEq

inductive Art490To493OutcomeStatus where
  | localAuthoritiesAndSpecialBodiesCompetentArt490
  | outsideArt490LocalTaxScope
  | validJointMfpAndMdrapNormCompetenceArt492
  | invalidNormCompetenceRequiresJointMfpAndMdrapArt492
  | criminalLiabilityAppliesArt493_1
  | criminalAndConcurrentDisciplinaryLiabilityApplyArt493_1
  | contraventionalLiabilityGovernedByOg2_2001Art493_1_8
  | contraventionalOg2_2001AndConcurrentDisciplinaryLiabilityApplyArt493_1_8
  | disciplinaryLiabilityAppliesArt493_1
  | noTitleIXLiabilityTriggeredArt493_1
  | ticketingContraventionFineBandAndIndexedLimitsComputedArt493_4_7
  | negativeInflationNominalFineBandUnchangedArt493_4_7
  | noTicketingContraventionArt493_4
  | needsEvidence
  deriving Repr, DecidableEq

structure Art490To493Result where
  outcomeStatus : Art490To493OutcomeStatus
  indexedMinFineBani : Option Nat
  indexedMaxFineBani : Option Nat
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art490To493MissingFacts (f : Art490To493Facts) : List FactKey :=
  match f.track with
  | .unknown => [FactKey.inputFact "f_track" []]
  | .localControlAndCollectionArt490 isLocOpt =>
      optFact isLocOpt (FactKey.inputFact "f_track_local_control_and_collection_art490_is_local_tax_or_related_fine_or_penalty" [])
  | .implementingNormsCompetenceArt492 jointOpt =>
      optFact jointOpt (FactKey.inputFact "f_track_implementing_norms_competence_art492_drafted_jointly_by_mfp_and_mdrap" [])
  | .liabilityAndOg2_2001RegimeArt493_1_8 crimOpt contrOpt discOpt =>
      optFact crimOpt (FactKey.inputFact "f_track_liability_and_og2_2001_regime_art493_1_8_constitutes_criminal_offence" []) ++
      (if crimOpt == some false then
        optFact contrOpt (FactKey.inputFact "f_track_liability_and_og2_2001_regime_art493_1_8_is_title_ix_contravention" [])
      else []) ++
      optFact discOpt (FactKey.inputFact "f_track_liability_and_og2_2001_regime_art493_1_8_is_disciplinary_breach" [])
  | .ticketingBreachAndFineIndexationArt493_4_7 breachOpt pjOpt inflPctOpt =>
      if breachOpt.isNone then
        [FactKey.inputFact "f_track_ticketing_breach_and_fine_indexation_art493_4_7_breached_ticketing_technical_norms_art493_4" []]
      else
        optFact pjOpt (FactKey.inputFact "f_track_ticketing_breach_and_fine_indexation_art493_4_7_is_legal_person_art493_5" []) ++
        optFact inflPctOpt (FactKey.inputFact "f_track_ticketing_breach_and_fine_indexation_art493_4_7_council_indexation_factor_pct_art491_pct" [])

def evalArt490To492And493CompetenceAndContraventionRegime (f : Art490To493Facts) :
    Verdict Art490To493Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, art490To493MissingFacts f⟩
  | .localControlAndCollectionArt490 isLocOpt =>
      match isLocOpt with
      | some true => .value ⟨.localAuthoritiesAndSpecialBodiesCompetentArt490, none, none, []⟩
      | some false => .value ⟨.outsideArt490LocalTaxScope, none, none, []⟩
      | none => .value ⟨.needsEvidence, none, none, art490To493MissingFacts f⟩
  | .implementingNormsCompetenceArt492 jointOpt =>
      match jointOpt with
      | some true => .value ⟨.validJointMfpAndMdrapNormCompetenceArt492, none, none, []⟩
      | some false => .value ⟨.invalidNormCompetenceRequiresJointMfpAndMdrapArt492, none, none, []⟩
      | none => .value ⟨.needsEvidence, none, none, art490To493MissingFacts f⟩
  | .liabilityAndOg2_2001RegimeArt493_1_8 crimOpt contrOpt discOpt =>
      if crimOpt == some true && contrOpt == some true then
        .blocked (.conflict 49311 49311)
      else
        match crimOpt, contrOpt, discOpt with
        | some true, _, some true =>
            .value ⟨.criminalAndConcurrentDisciplinaryLiabilityApplyArt493_1, none, none, []⟩
        | some true, _, some false =>
            .value ⟨.criminalLiabilityAppliesArt493_1, none, none, []⟩
        | some false, some true, some true =>
            .value ⟨.contraventionalOg2_2001AndConcurrentDisciplinaryLiabilityApplyArt493_1_8, none, none, []⟩
        | some false, some true, some false =>
            .value ⟨.contraventionalLiabilityGovernedByOg2_2001Art493_1_8, none, none, []⟩
        | some false, some false, some true =>
            .value ⟨.disciplinaryLiabilityAppliesArt493_1, none, none, []⟩
        | some false, some false, some false =>
            .value ⟨.noTitleIXLiabilityTriggeredArt493_1, none, none, []⟩
        | _, _, _ => .value ⟨.needsEvidence, none, none, art490To493MissingFacts f⟩
  | .ticketingBreachAndFineIndexationArt493_4_7 breachOpt pjOpt inflPctOpt =>
      if breachOpt == some false then
        .value ⟨.noTicketingContraventionArt493_4, none, none, []⟩
      else
        match breachOpt, pjOpt, inflPctOpt with
        | some true, some isPj, some inflPct =>
            -- Nominal Art. 493(4): 325-1,578 lei; +300% (= 4x) for legal persons per Art. 493(5)
            let mult : Nat := if isPj then 4 else 1
            let nomMinBani : Nat := 32500 * mult
            let nomMaxBani : Nat := 157800 * mult
            if decide (inflPct < (0 : Rat)) then
              .value ⟨.negativeInflationNominalFineBandUnchangedArt493_4_7,
                      some nomMinBani, some nomMaxBani, []⟩
            else
              let factor : Rat := (1 : Rat) + inflPct / (100 : Rat)
              let idxMin := ratRoundHalfUpNat ((nomMinBani : Rat) * factor)
              let idxMax := ratRoundHalfUpNat ((nomMaxBani : Rat) * factor)
              .value ⟨.ticketingContraventionFineBandAndIndexedLimitsComputedArt493_4_7,
                      some idxMin, some idxMax, []⟩
        | _, _, _ => .value ⟨.needsEvidence, none, none, art490To493MissingFacts f⟩

/-!
## 5. Article 494(4)-(9), (12) — Local/County/Bucharest Revenue & Fines Allocation + Free 15-Working-Day Information Duty
Preserves all 4 protected supported provisions `494(1),(2),(3),(10)` untouched.
-/

inductive Art494StreamKind where
  | ordinaryVehicleTaxSurchargesOrFinesArt494_4
  | heavyGoodsVehicleArt470_5_6SurchargesOrFinesArt494_5
  | chapterVFeesStandardLocalArt494_6
  | chapterVCountyPresidentPermitWithCommuneMayorOpinionArt494_6
  | chapterVCountyPresidentPermitWithoutCommuneMayorOpinionArt494_6
  | advertisingDisplayFeeOrFinesArt494_7
  | entertainmentTaxOrFinesArt494_8
  | otherLocalFeesArt486OrFinesArt494_9
  | unknown
  deriving Repr, DecidableEq

inductive Art494Track where
  | revenueAndFinesRoutingArt494_4_to_9
      (stream : Art494StreamKind)
      (isBucharestMunicipality : Option Bool)
      (amountCollectedBani : Option Nat)
  | freeInfoRequestAnd15WorkingDayDutyArt494_12
      (requestedByLocalFiscalDepartment : Option Bool)
      (fiscallyRelevantOrTaxpayerAssetId : Option Bool)
      (entityHoldsInfoOrDocuments : Option Bool)
      (requestReceiptDate : Option Day)
      (deliveryDate : Option Day)
      (feeChargedToLocalAuthority : Option Bool)
      (thirdPartyRequestCompliesHg170 : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art494Facts where
  track : Art494Track
  deriving Repr, DecidableEq

inductive Art494OutcomeStatus where
  | full100PctToLocalUatBudgetArt494
  | full100PctToBucharestSectorHg169
  | full100PctToCountyBudgetArt494_6
  | split60Local40CountyRoadWorksOnlyArt494_5
  | split60Sector40BucharestRoadWorksOnlyArt494_5
  | split50Commune50CountyBudgetArt494_6
  | freeDisclosureTimelyWithin15WorkingDaysArt494_12
  | timelyDisclosureFeeBreachOnlyArt494_12
  | lateDisclosureSubjectToArt493_4_1FineArt494_12
  | lateDisclosureAndFeeBreachArt494_12
  | outsideArt494_12DisclosureDuty
  | needsEvidence
  deriving Repr, DecidableEq

structure Art494Result where
  outcomeStatus : Art494OutcomeStatus
  localOrSectorShareBani : Option Nat
  countyOrBucharestShareBani : Option Nat
  disclosureDeadline15WorkingDays : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art494MissingFacts (f : Art494Facts) : List FactKey :=
  match f.track with
  | .unknown => [FactKey.inputFact "f_track" []]
  | .revenueAndFinesRoutingArt494_4_to_9 stream buchOpt amtOpt =>
      (if stream == .unknown then [FactKey.inputFact "f_track_revenue_and_fines_routing_art494_4_to_9_stream" []] else []) ++
      optFact amtOpt (FactKey.inputFact "f_track_revenue_and_fines_routing_art494_4_to_9_amount_collected_lei" []) ++
      (if stream == .heavyGoodsVehicleArt470_5_6SurchargesOrFinesArt494_5 then
        optFact buchOpt (FactKey.inputFact "f_track_revenue_and_fines_routing_art494_4_to_9_is_bucharest_municipality" [])
      else [])
  | .freeInfoRequestAnd15WorkingDayDutyArt494_12 dept rel holds receipt delivery fee requestOk =>
      if dept.isNone || rel.isNone || holds.isNone then
        optFact dept (FactKey.inputFact "f_track_free_info_request_and15_working_day_duty_art494_12_requested_by_local_fiscal_department" []) ++
        optFact rel (FactKey.inputFact "f_track_free_info_request_and15_working_day_duty_art494_12_fiscally_relevant_or_taxpayer_asset_id" []) ++
        optFact holds (FactKey.inputFact "f_track_free_info_request_and15_working_day_duty_art494_12_entity_holds_info_or_documents" [])
      else if requestOk.isNone then
        [FactKey.inputFact "f_track_free_info_request_and15_working_day_duty_art494_12_third_party_request_complies_hg170" []]
      else if receipt.isNone then
        [FactKey.inputFact "f_track_free_info_request_and15_working_day_duty_art494_12_request_receipt_date" []]
      else if delivery.isNone then
        [FactKey.inputFact "f_track_free_info_request_and15_working_day_duty_art494_12_delivery_date" []]
      else
        optFact fee (FactKey.inputFact "f_track_free_info_request_and15_working_day_duty_art494_12_fee_charged_to_local_authority" [])

def evalArt494BudgetAllocationAndFreeInfoDuty (f : Art494Facts) :
    Verdict Art494Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, none, art494MissingFacts f⟩
  | .revenueAndFinesRoutingArt494_4_to_9 stream buchOpt amtOpt =>
      match stream, amtOpt with
      | .unknown, _ | _, none => .value ⟨.needsEvidence, none, none, none, art494MissingFacts f⟩
      | .ordinaryVehicleTaxSurchargesOrFinesArt494_4, some amt
      | .advertisingDisplayFeeOrFinesArt494_7, some amt
      | .entertainmentTaxOrFinesArt494_8, some amt
      | .otherLocalFeesArt486OrFinesArt494_9, some amt =>
          if buchOpt == some true then
            .value ⟨.full100PctToBucharestSectorHg169, some amt, some 0, none, []⟩
          else .value ⟨.full100PctToLocalUatBudgetArt494, some amt, some 0, none, []⟩
      | .chapterVFeesStandardLocalArt494_6, some amt =>
          .value ⟨.full100PctToLocalUatBudgetArt494, some amt, some 0, none, []⟩
      | .chapterVCountyPresidentPermitWithoutCommuneMayorOpinionArt494_6, some amt =>
          .value ⟨.full100PctToCountyBudgetArt494_6, some 0, some amt, none, []⟩
      | .chapterVCountyPresidentPermitWithCommuneMayorOpinionArt494_6, some amt =>
          let communeHalf := (amt + 1) / 2
          .value ⟨.split50Commune50CountyBudgetArt494_6, some communeHalf, some (amt - communeHalf), none, []⟩
      | .heavyGoodsVehicleArt470_5_6SurchargesOrFinesArt494_5, some amt =>
          match buchOpt with
          | none => .value ⟨.needsEvidence, none, none, none, art494MissingFacts f⟩
          | some isBuch =>
              let s60 := natPctHalfUp amt 60
              let s40 := amt - s60
              if isBuch then
                .value ⟨.split60Sector40BucharestRoadWorksOnlyArt494_5, some s60, some s40, none, []⟩
              else
                .value ⟨.split60Local40CountyRoadWorksOnlyArt494_5, some s60, some s40, none, []⟩
  | .freeInfoRequestAnd15WorkingDayDutyArt494_12 dept rel holds receipt delivery fee requestOk =>
      if [dept, rel, holds, requestOk].contains (some false) then
        .value ⟨.outsideArt494_12DisclosureDuty, none, none, none, []⟩
      else if receipt.any (fun d => delivery.any (· < d)) then
        .blocked (.conflict 49421 49421)
      else
        match dept, rel, holds, receipt, requestOk with
        | some true, some true, some true, some recDay, some true =>
            Core.Verdict.bind (Procedure.CpfBridge.addWorkingDaysVerdict recDay 15) fun dueDay =>
              -- A charge violates the free-disclosure duty. Only a missed deadline
              -- establishes the timing element of Art. 493(4^1).
              let st : Art494OutcomeStatus := match delivery, fee with
                | some d, charged =>
                    if d > dueDay then
                      if charged == some true then .lateDisclosureAndFeeBreachArt494_12
                      else .lateDisclosureSubjectToArt493_4_1FineArt494_12
                    else if charged == some true then .timelyDisclosureFeeBreachOnlyArt494_12
                    else if charged == some false then .freeDisclosureTimelyWithin15WorkingDaysArt494_12
                    else .needsEvidence
                | _, _ => .needsEvidence
              .value ⟨st, none, none, some dueDay, if st == .needsEvidence then art494MissingFacts f else []⟩
        | _, _, _, _, _ => .value ⟨.needsEvidence, none, none, none, art494MissingFacts f⟩

/-!
## 6. Articles 495(a)-(g), 495^1(2) & 495^2 — Transitional 2016 Declarations/Adoption/Early-Payment Bonus & 2021 Mixed-Use Declaration
Preserves protected supported `495^1(1)` untouched.
-/

inductive Art495MayorUnavailabilityGround where
  | mayorAvailable
  | mandateCeasedOrSuspendedByLawArt495_g
  | criminalPreventiveMeasurePreventingDutiesArt495_g
  | otherNonStatutoryReason
  | unknown
  deriving Repr, DecidableEq

inductive Art495TransitionalTrack where
  | adoptionAndPublicNotice2016Art495_f_g
      (officialGazettePublicationDate : Option Day)
      (adoptionOrDecisionDate : Option Day)
      (councilDissolved : Option Bool)
      (mayorUnavailability : Option Art495MayorUnavailabilityGround)
      (hasAjfpOpinion : Option Bool)
      (broughtToPublicNotice : Option Bool)
  | earlyPaymentBonus2016ByJune30Art495_1_2
      (paidFullAnnualTaxDate : Option Day)
      (annualTaxDueBani : Option Nat)
      (councilBonusPct : Option Rat)
  | mixedUseNonResidentialAreaDeclaration2021Art495_2
      (isNaturalPersonOwnerArt495_2 : Option Bool)
      (ownedMixedUseBuildingOn2020_12_31 : Option Bool)
      (nonResidentialAreaDeclaredViaItl001By2020_12_31 : Option Bool)
      (declarationCoversNonResidentialArea : Option Bool)
      (selfDeclarationFilingDate : Option Day)
  | unknown
  deriving Repr, DecidableEq

structure Art495Facts where
  track : Art495TransitionalTrack
  deriving Repr, DecidableEq

inductive Art495OutcomeStatus where
  | localCouncilOrCgmbAdoptsWithin60DaysArt495_f
  | mayorDispositionWithPublicNoticeWithin60DaysArt495_g
  | secretaryOrDesignatedDecisionWithAjfpOpinionAndPublicNoticeArt495_g
  | lateAdoptionOrDecisionAfter60DayDeadlineArt495_f_g
  | invalidFallbackMissingStatutoryGroundAjfpOpinionOrPublicNoticeArt495_g
  | qualifiesFor2016EarlyPaymentBonusArt495_1_2
  | ineligiblePaidAfterJune30_2016OrBonusOutsidePositiveTo10PctArt495_1_2
  | exemptViaPriorItl001DeclarationArt495_2_b
  | compliant2021MixedUseSelfDeclarationByMarch15Art495_2_a
  | breachLateOrMissingNonResidentialAreaDeclarationArt495_2_a
  | notApplicableNot2020NaturalPersonMixedUseOwnerArt495_2
  | needsEvidence
  deriving Repr, DecidableEq

structure Art495Result where
  outcomeStatus : Art495OutcomeStatus
  statutoryDeadline : Option Day
  bonusAmountBani : Option Nat
  netPayableAfterBonusBani : Option Nat
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art495MissingFacts (f : Art495Facts) : List FactKey :=
  match f.track with
  | .unknown => [FactKey.inputFact "f_track" []]
  | .adoptionAndPublicNotice2016Art495_f_g _ adoptOpt dissOpt unavailOpt ajfpOpt pubNoticeOpt =>
      if adoptOpt.isNone then
        [FactKey.inputFact "f_track_adoption_and_public_notice2016_art495_f_g_adoption_or_decision_date" []]
      else if dissOpt.isNone then
        [FactKey.inputFact "f_track_adoption_and_public_notice2016_art495_f_g_council_dissolved" []]
      else if dissOpt == some true then
        let unavailMissing :=
          match unavailOpt with
          | none | some .unknown => [FactKey.inputFact "f_track_adoption_and_public_notice2016_art495_f_g_mayor_unavailability" []]
          | some _ => []
        let ajfpMissing :=
          match unavailOpt with
          | some .mandateCeasedOrSuspendedByLawArt495_g
          | some .criminalPreventiveMeasurePreventingDutiesArt495_g =>
              optFact ajfpOpt (FactKey.inputFact "f_track_adoption_and_public_notice2016_art495_f_g_has_ajfp_opinion" [])
          | _ => []
        unavailMissing ++
        optFact pubNoticeOpt (FactKey.inputFact "f_track_adoption_and_public_notice2016_art495_f_g_brought_to_public_notice" []) ++
        ajfpMissing
      else []
  | .earlyPaymentBonus2016ByJune30Art495_1_2 payOpt taxOpt bonusPctOpt =>
      optFact payOpt (FactKey.inputFact "f_track_early_payment_bonus2016_by_june30_art495_1_2_paid_full_annual_tax_date" []) ++
      optFact taxOpt (FactKey.inputFact "f_track_early_payment_bonus2016_by_june30_art495_1_2_annual_tax_due_lei" []) ++
      optFact bonusPctOpt (FactKey.inputFact "f_track_early_payment_bonus2016_by_june30_art495_1_2_council_bonus_pct" [])
  | .mixedUseNonResidentialAreaDeclaration2021Art495_2 natOpt ownOpt itlOpt coversOpt fileOpt =>
      if natOpt.isNone then
        [FactKey.inputFact "f_track_mixed_use_non_residential_area_declaration2021_art495_2_is_natural_person_owner_art495_2" []]
      else if ownOpt.isNone then
        [FactKey.inputFact "f_track_mixed_use_non_residential_area_declaration2021_art495_2_owned_mixed_use_building_on2020_12_31" []]
      else if itlOpt.isNone then
        [FactKey.inputFact "f_track_mixed_use_non_residential_area_declaration2021_art495_2_non_residential_area_declared_via_itl001_by2020_12_31" []]
      else if natOpt == some true && ownOpt == some true && itlOpt == some false then
        optFact coversOpt (FactKey.inputFact "f_track_mixed_use_non_residential_area_declaration2021_art495_2_declaration_covers_non_residential_area" []) ++
        optFact fileOpt (FactKey.inputFact "f_track_mixed_use_non_residential_area_declaration2021_art495_2_self_declaration_filing_date" [])
      else []

def evalArt495To495_2TransitionalLocalTaxRules (f : Art495Facts) :
    Verdict Art495Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, none, art495MissingFacts f⟩
  | .adoptionAndPublicNotice2016Art495_f_g pubOpt adoptOpt dissOpt unavailOpt ajfpOpt pubNoticeOpt =>
      let pubDay := ymd 2015 9 10
      if pubOpt.any (· != pubDay) then
        .blocked (.outOfScope 49501)
      else
        let due60 := pubDay + 60
        if adoptOpt.any (· < pubDay) then .blocked (.conflict 49502 49502)
        else if adoptOpt.any (· > due60) then
          .value ⟨.lateAdoptionOrDecisionAfter60DayDeadlineArt495_f_g, some due60, none, none, []⟩
        else
          let invalid := Art495OutcomeStatus.invalidFallbackMissingStatutoryGroundAjfpOpinionOrPublicNoticeArt495_g
          let st : Art495OutcomeStatus := match adoptOpt, dissOpt with
            | some _, some false => .localCouncilOrCgmbAdoptsWithin60DaysArt495_f
            | some _, some true =>
                if pubNoticeOpt == some false then invalid
                else match unavailOpt, pubNoticeOpt with
                  | some .otherNonStatutoryReason, _ => invalid
                  | some .mayorAvailable, some true => .mayorDispositionWithPublicNoticeWithin60DaysArt495_g
                  | some .mandateCeasedOrSuspendedByLawArt495_g, _
                  | some .criminalPreventiveMeasurePreventingDutiesArt495_g, _ =>
                      if ajfpOpt == some false then invalid
                      else if ajfpOpt == some true && pubNoticeOpt == some true then
                        .secretaryOrDesignatedDecisionWithAjfpOpinionAndPublicNoticeArt495_g
                      else .needsEvidence
                  | _, _ => .needsEvidence
            | _, _ => .needsEvidence
          .value ⟨st, some due60, none, none, if st == .needsEvidence then art495MissingFacts f else []⟩
  | .earlyPaymentBonus2016ByJune30Art495_1_2 payOpt taxOpt bonusPctOpt =>
      let jan1_2016 := ymd 2016 1 1
      let june30_2016 := ymd 2016 6 30
      match payOpt, taxOpt, bonusPctOpt with
      | some payDay, some taxBani, some bonusPct =>
          if payDay < jan1_2016 then
            .blocked (.conflict 49511 49511)
          else if payDay ≤ june30_2016 && bonusPct > 0 && bonusPct ≤ 10 then
            let assessed := wholeLeiBani taxBani
            let bonus := bonusBani495 assessed bonusPct
            .value ⟨.qualifiesFor2016EarlyPaymentBonusArt495_1_2,
                    some june30_2016, some bonus, some (assessed - bonus), []⟩
          else
            .value ⟨.ineligiblePaidAfterJune30_2016OrBonusOutsidePositiveTo10PctArt495_1_2,
                    some june30_2016, none, some (wholeLeiBani taxBani), []⟩
      | _, _, _ => .value ⟨.needsEvidence, some june30_2016, none, none, art495MissingFacts f⟩
  | .mixedUseNonResidentialAreaDeclaration2021Art495_2 natOpt ownOpt itlOpt coversOpt fileOpt =>
      let dec31_2020 := ymd 2020 12 31
      let march15_2021 := ymd 2021 3 15
      if natOpt == some false || ownOpt == some false then
        .value ⟨.notApplicableNot2020NaturalPersonMixedUseOwnerArt495_2, none, none, none, []⟩
      else
        match natOpt, ownOpt with
        | some true, some true =>
            match itlOpt with
            | none => .value ⟨.needsEvidence, some march15_2021, none, none, art495MissingFacts f⟩
            | some true =>
                .value ⟨.exemptViaPriorItl001DeclarationArt495_2_b, some march15_2021, none, none, []⟩
            | some false =>
                if fileOpt.any (· < dec31_2020) then .blocked (.conflict 49521 49521)
                else if coversOpt == some false || fileOpt.any (· > march15_2021) then
                  .value ⟨.breachLateOrMissingNonResidentialAreaDeclarationArt495_2_a,
                          some march15_2021, none, none, []⟩
                else if coversOpt == some true && fileOpt.isSome then
                  .value ⟨.compliant2021MixedUseSelfDeclarationByMarch15Art495_2_a,
                          some march15_2021, none, none, []⟩
                else .value ⟨.needsEvidence, some march15_2021, none, none, art495MissingFacts f⟩
        | _, _ => .value ⟨.needsEvidence, none, none, none, art495MissingFacts f⟩

/-!
## Universal Kernel-Verified Invariants (8 `∀` proofs + 10 `decide +kernel` regressions)
-/

/-- **U1 (`Art. 489(1)`)**: Judicial stamp duties (`Art. 494(10)(b)`) are universally excluded from
    local additional quotas regardless of executive proposal, criteria, percentage, or base. -/
theorem art489_1_judicial_stamp_duty_always_excluded
    (prop crit : Option Bool) (pct : Option Rat) (base : Option Nat) :
    evalArt489LocalSurchargesAndNeglectedProperty
      ⟨.additionalQuotaArt489_1_2_3 (some true) prop crit pct base⟩ =
      .value ⟨.invalidAdditionalQuotaExcludedOrExceeds100PctOrMissingAuthorityArt489_1_3,
              none, none, []⟩ := by
  rfl

/-- **U2 (`Art. 489^1(1)`)**: A valid 1-year 2026-only HG-exempt relief scheme is universally
    compliant regardless of `appliesTo2027AndInterimReviewDone` (no second-year review required). -/
theorem art489_1_1_one_year_scheme_never_requires_2027_review
    (rev2027 : Option Bool) (planned rec : Option Nat) :
    evalArt489s1And489s2LocalReliefAndAdoptionTransferSuspension
      ⟨.localReliefSchemeArt489_1_1_2_3_4
        (some true) (some 1) (some (ymd 2025 12 18)) rev2027 (some true) planned rec⟩ =
      .value ⟨.reliefSchemeCompliant5PctCapExemptHg323Or395Art489_1_4,
              none, none, none, []⟩ := by
  rfl

/-- **U3 (`Art. 491(1)`)**: Taxes expressly carved out by Art. 491(1) (`Art. 457`, `Art. 465(4)&(7)`,
    `Art. 470(2)&(3^1)`) are universally excluded from Art. 491(1) inflation indexation. -/
theorem art491_1_carved_out_taxes_always_excluded
    (idx : Option Bool) (infl : Option Rat) (base : Option Nat) :
    evalArt491LocalTaxInflationAndHgvEuroIndexation
      ⟨.generalLeiTaxInflation2026Art491_1_4 (some true) idx infl base⟩ =
      .value ⟨.excludedFromArt491_1InflationIndexation, none, []⟩ := by
  rfl

/-- **U4 (`Art. 493(1)-(2)`)**: Simultaneous criminal offence and Title IX contravention is universally
    blocked under Art. 493(2)'s mutual-exclusion carve-out. -/
theorem art493_1_2_criminal_and_contravention_conflict (disc : Option Bool) :
    evalArt490To492And493CompetenceAndContraventionRegime
      ⟨.liabilityAndOg2_2001RegimeArt493_1_8 (some true) (some true) disc⟩ =
      .blocked (.conflict 49311 49311) := by
  rfl

/-- **U5 (`Art. 494(5)`)**: Heavy goods vehicle 60%/40% splits with half-up rounding universally
    conserve 100% of the collected amount (`s60 + s40 = amt`) for every `amt : Nat`. -/
theorem art494_5_heavy_vehicle_split_conserves_total (isBuch : Bool) (amt : Nat) :
    let s60 := natPctHalfUp amt 60
    let s40 := amt - s60
    s60 + s40 = amt ∧
    evalArt494BudgetAllocationAndFreeInfoDuty
      ⟨.revenueAndFinesRoutingArt494_4_to_9
        .heavyGoodsVehicleArt470_5_6SurchargesOrFinesArt494_5 (some isBuch) (some amt)⟩ =
      .value ⟨if isBuch then .split60Sector40BucharestRoadWorksOnlyArt494_5
              else .split60Local40CountyRoadWorksOnlyArt494_5,
              some s60, some s40, none, []⟩ := by
  have hle : natPctHalfUp amt 60 ≤ amt := by
    unfold natPctHalfUp Core.roundHalfUpDivNat
    simp only [show (100 : Nat) ≠ 0 by omega, ↓reduceIte]
    split <;> omega
  constructor
  · omega
  · cases isBuch <;> rfl

/-- **U6 (`Art. 494(6)`)**: County-president urbanism/building permit fees issued without commune
    mayor opinion universally route 100% to the county budget (`local = 0, county = amt`). -/
theorem art494_6_county_permit_without_opinion_100pct_county (buch : Option Bool) (amt : Nat) :
    evalArt494BudgetAllocationAndFreeInfoDuty
      ⟨.revenueAndFinesRoutingArt494_4_to_9
        .chapterVCountyPresidentPermitWithoutCommuneMayorOpinionArt494_6 buch (some amt)⟩ =
      .value ⟨.full100PctToCountyBudgetArt494_6, some 0, some amt, none, []⟩ := by
  rfl

/-- **U7 (`Art. 494(6)`)**: County-president urbanism/building permit fees issued with the commune
    mayor's opinion universally conserve 100% of the fee across the half-up 50%/50% split. -/
theorem art494_6_county_permit_50_50_conserves_total (buch : Option Bool) (amt : Nat) :
    let half := (amt + 1) / 2
    half + (amt - half) = amt ∧
    evalArt494BudgetAllocationAndFreeInfoDuty
      ⟨.revenueAndFinesRoutingArt494_4_to_9
        .chapterVCountyPresidentPermitWithCommuneMayorOpinionArt494_6 buch (some amt)⟩ =
      .value ⟨.split50Commune50CountyBudgetArt494_6,
              some half, some (amt - half), none, []⟩ := by
  constructor
  · omega
  · rfl

/-- HG 11(n)(v): the whole-leu bonus never exceeds 10% of the rounded annual tax,
    and bonus plus net payable exactly restores that assessment. -/
theorem art495_1_2_early_bonus_conserves_total (taxBani : Nat) (bonusPct : Rat)
    (h1 : 0 < bonusPct) (h10 : bonusPct ≤ 10) :
    let assessed := wholeLeiBani taxBani
    let bonus := bonusBani495 assessed bonusPct
    bonus * 10 ≤ assessed ∧ bonus + (assessed - bonus) = assessed ∧
    evalArt495To495_2TransitionalLocalTaxRules
      ⟨.earlyPaymentBonus2016ByJune30Art495_1_2 (some (ymd 2016 6 30)) (some taxBani) (some bonusPct)⟩ =
      .value ⟨.qualifiesFor2016EarlyPaymentBonusArt495_1_2,
              some (ymd 2016 6 30), some bonus, some (assessed - bonus), []⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bonusBani495
    omega
  · unfold bonusBani495
    omega
  · simp [evalArt495To495_2TransitionalLocalTaxRules, h1, h10]
    decide

-- Kernel Regressions (`decide +kernel`)

theorem art489_neglected_500pct :
    evalArt489LocalSurchargesAndNeglectedProperty
      ⟨.neglectedBuiltUpAreaPropertyArt489_5_6_7_8 (some true) (some true) (some true) (some false) (some true) (some 500) (some 100000)⟩ =
      .value ⟨.validNeglectedBuiltUpAreaSurchargeIndividualHclArt489_5_8, some 600000, some 500000, []⟩ := by
  decide +kernel

theorem art489_1_one_year_scheme_compliant_without_2027_review :
    evalArt489s1And489s2LocalReliefAndAdoptionTransferSuspension
      ⟨.localReliefSchemeArt489_1_1_2_3_4
        (some true) (some 1) (some (ymd 2025 12 18)) (some false) (some false) (some 40000) (some 1000000)⟩ =
      .value ⟨.reliefSchemeCompliantWithin5PctCapArt489_1, some 50000, none, none, []⟩ := by
  decide +kernel

theorem art489_2_3_working_days_communication :
    evalArt489s1And489s2LocalReliefAndAdoptionTransferSuspension
      ⟨.adoption2026AndCommunicationArt489_2_1_2 (some false) (some true) (some (ymd 2025 12 18)) (some (ymd 2025 12 23))⟩ =
      .value ⟨.adoption2026AndCommunicationTimelyArt489_2_1_2,
              none, some (ymd 2025 12 23), none, []⟩ := by
  decide +kernel

theorem art489_2_cgmb_bucharest_distinguished :
    evalArt489s1And489s2LocalReliefAndAdoptionTransferSuspension
      ⟨.adoption2026AndCommunicationArt489_2_1_2 (some true) (some true) (some (ymd 2025 12 18)) (some (ymd 2025 12 23))⟩ =
      .value ⟨.cgmbBucharestAdoption2026AndCommunicationTimelyArt489_2_1_2,
              none, some (ymd 2025 12 23), none, []⟩ := by
  decide +kernel

theorem art489_2_reverse_chronology_blocked :
    evalArt489s1And489s2LocalReliefAndAdoptionTransferSuspension
      ⟨.adoption2026AndCommunicationArt489_2_1_2 (some false) (some true) (some (ymd 2025 12 20)) (some (ymd 2025 12 1))⟩ =
      .blocked (.conflict 48921 48921) := by
  decide +kernel

theorem art491_omitted_2025_indexation_fallback :
    evalArt491LocalTaxInflationAndHgvEuroIndexation
      ⟨.generalLeiTaxInflation2026Art491_1_4 (some false) (some false) (some (56 / 10 : Rat)) (some 100000)⟩ =
      .value ⟨.omitted2025IndexationAppliesIndexedMaxLevelsArt491_1, some 105600, []⟩ := by
  decide +kernel

theorem art493_ticketing_legal_person_indexed :
    evalArt490To492And493CompetenceAndContraventionRegime
      ⟨.ticketingBreachAndFineIndexationArt493_4_7 (some true) (some true) (some (10 : Rat))⟩ =
      .value ⟨.ticketingContraventionFineBandAndIndexedLimitsComputedArt493_4_7,
              some 143000, some 694320, []⟩ := by
  decide +kernel

theorem art494_5_one_ban_half_up :
    evalArt494BudgetAllocationAndFreeInfoDuty
      ⟨.revenueAndFinesRoutingArt494_4_to_9
        .heavyGoodsVehicleArt470_5_6SurchargesOrFinesArt494_5 (some false) (some 1)⟩ =
      .value ⟨.split60Local40CountyRoadWorksOnlyArt494_5, some 1, some 0, none, []⟩ := by
  decide +kernel

theorem art494_12_free_disclosure_15_working_days :
    evalArt494BudgetAllocationAndFreeInfoDuty
      ⟨.freeInfoRequestAnd15WorkingDayDutyArt494_12
        (some true) (some true) (some true) (some (ymd 2026 3 2)) (some (ymd 2026 3 23)) (some false) (some true)⟩ =
      .value ⟨.freeDisclosureTimelyWithin15WorkingDaysArt494_12,
              none, none, some (ymd 2026 3 23), []⟩ := by
  decide +kernel

theorem art495_2_mixed_use_legal_person_not_applicable :
    evalArt495To495_2TransitionalLocalTaxRules
      ⟨.mixedUseNonResidentialAreaDeclaration2021Art495_2 (some false) (some true) (some false) (some false) (some (ymd 2021 4 1))⟩ =
      .value ⟨.notApplicableNot2020NaturalPersonMixedUseOwnerArt495_2, none, none, none, []⟩ := by
  decide +kernel

/-- The example in HG 1/2016 Title IX point 11(n) also checks the 10% bonus limit.
    The adjacent half-leu boundary guards against intermediate rounding. -/
theorem art489_and_495_bonus_rounding :
    let quota := fun b p => evalArt489LocalSurchargesAndNeglectedProperty
      ⟨.additionalQuotaArt489_1_2_3 (some false) (some true) (some true) (some p) (some b)⟩
    quota 5514 21 = .value ⟨.validAdditionalQuotaAppliedArt489_1_2_3, some 6700, some 1158, []⟩ ∧
    quota 100033 50 = .value ⟨.validAdditionalQuotaAppliedArt489_1_2_3, some 150000, some 50017, []⟩ ∧
    evalArt495To495_2TransitionalLocalTaxRules
      ⟨.earlyPaymentBonus2016ByJune30Art495_1_2 (some (ymd 2016 6 30)) (some 6700) (some 10)⟩ =
      .value ⟨.qualifiesFor2016EarlyPaymentBonusArt495_1_2, some (ymd 2016 6 30), some 600, some 6100, []⟩ := by
  decide +kernel

/-- Only the 2025 reference rate sets the 2026 table. Art. 470(5) includes a zero row. -/
theorem art491_2026_reference_year :
    let assess := fun y => evalArt491LocalTaxInflationAndHgvEuroIndexation
      ⟨.heavyGoodsVehicleEuroArt491_2_3_4 (some true) (some (ymd y 10 1)) (some 5) (some 0)⟩
    assess 2025 = .value ⟨.hgvEuroIndexationApprovedForNextFiscalYearArt491_2_4, some 0, []⟩ ∧
    assess 2026 = .blocked (.conflict 49122 49122) := by
  decide +kernel

/-- The fee and timing duties are independent. A charge never cures a reversed chronology. -/
theorem art494_fee_and_timing :
    let assess := fun d => evalArt494BudgetAllocationAndFreeInfoDuty
      ⟨.freeInfoRequestAnd15WorkingDayDutyArt494_12
        (some true) (some true) (some true) (some (ymd 2026 3 2)) (some (ymd 2026 3 d)) (some true) (some true)⟩
    assess 1 = .blocked (.conflict 49421 49421) ∧
    assess 23 = .value ⟨.timelyDisclosureFeeBreachOnlyArt494_12, none, none, some (ymd 2026 3 23), []⟩ ∧
    assess 24 = .value ⟨.lateDisclosureAndFeeBreachArt494_12, none, none, some (ymd 2026 3 23), []⟩ := by
  decide +kernel

theorem art489_495s2_missing_facts_checks :
    (evalArt489LocalSurchargesAndNeglectedProperty ⟨.unknown⟩).map (·.missingFacts) =
      .value [FactKey.inputFact "f_track" []] ∧
    (evalArt489s1And489s2LocalReliefAndAdoptionTransferSuspension
      ⟨.localReliefSchemeArt489_1_1_2_3_4 (some true) (some 2) (some (ymd 2025 12 20)) none none none none⟩).map (·.missingFacts) =
      .value [FactKey.inputFact "f_track_local_relief_scheme_art489_1_1_2_3_4_applies_to2027_and_interim_review_done" []] ∧
    (evalArt491LocalTaxInflationAndHgvEuroIndexation
      ⟨.generalLeiTaxInflation2026Art491_1_4 none none none none⟩).map (·.missingFacts) =
      .value [FactKey.inputFact "f_track_general_lei_tax_inflation2026_art491_1_4_is_excluded_art457_or465_4_7_or470_2_3_1" []] ∧
    (evalArt490To492And493CompetenceAndContraventionRegime
      ⟨.localControlAndCollectionArt490 none⟩).map (·.missingFacts) =
      .value [FactKey.inputFact "f_track_local_control_and_collection_art490_is_local_tax_or_related_fine_or_penalty" []] ∧
    (evalArt494BudgetAllocationAndFreeInfoDuty
      ⟨.revenueAndFinesRoutingArt494_4_to_9 .heavyGoodsVehicleArt470_5_6SurchargesOrFinesArt494_5 none (some 1000)⟩).map (·.missingFacts) =
      .value [FactKey.inputFact "f_track_revenue_and_fines_routing_art494_4_to_9_is_bucharest_municipality" []] ∧
    (evalArt495To495_2TransitionalLocalTaxRules
      ⟨.mixedUseNonResidentialAreaDeclaration2021Art495_2 (some true) (some true) none none none⟩).map (·.missingFacts) =
      .value [FactKey.inputFact "f_track_mixed_use_non_residential_area_declaration2021_art495_2_non_residential_area_declared_via_itl001_by2020_12_31" []] := by
  decide +kernel

end RoFiscal.Articles.Art489_495s2

namespace RoFiscal.Articles.TitleIX_X

open RoFiscal.Core

/-- `Art. 489(2), (4)-(5)` local additional (`≤ 100%`) and neglected-property (`≤ 500%`) surcharges (`D16`).
    NOTE (`HG 1/2016 pct. 11 lit. n) (ii), (iv)`, Opus `N2`): callers composing intermediate calculations MUST pass
    an unrounded `*Exact` `baseTax` and apply whole-leu `roundHalfUpLei` ONCE AFTER the Art. 489 surcharge. -/
def evalArt489Surcharge (baseTax : Rat) (additionalRate : Rat) (neglectedRate : Rat) : Verdict Rat :=
  if baseTax < 0 then .blocked (.conflict 489 489)
  else if additionalRate < 0 || 1 < additionalRate then .blocked (.conflict 4892 4892)
  else if neglectedRate < 0 || 5 < neglectedRate then .blocked (.conflict 4894 4895)
  else .value (baseTax * (1 + additionalRate) * (1 + neglectedRate))

end RoFiscal.Articles.TitleIX_X
