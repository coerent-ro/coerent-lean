-- ABOUTME: Formalization of Romanian Fiscal Code Art. 300(1)-(20) and HG 1/2016 Titlul VII pct. 70 & 79 pro-rata rules.
-- ABOUTME: Covers actual/planned status, Art. 300(5) investments, Art. 287/300(7) exclusions, CPF 75/155(2) notices, pools, dated Art. 305(9) capital adjustments, and Art. 300(18).

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.L3.CPFBridge
import RoFiscal.L3.VATDirectiveBridge

namespace RoFiscal.L2.TitleVII_Gold

open RoFiscal.Core

/-- Calendar date (`y-m-d`) for rules counting calendar years or anniversaries (`Arts. 282, 287, 305`). -/
structure CivilDate where
  y : Int
  m : Nat
  d : Nat
deriving DecidableEq, Repr

def CivilDate.day (c : CivilDate) : Day := ymd c.y c.m c.d
def CivilDate.valid (c : CivilDate) : Bool := validDate c.y c.m c.d

namespace BlockId
def invalidProRataPct           : Nat := 30008 -- Art. 300(8): pro-rata percentage outside 0..100
end BlockId

def fkArt300ProRataEntitlement : FactKey := .transitionalAct 30001
def fkProRataZeroTurnover      : FactKey := .transitionalAct 30010

/-- Former `Art. 305(9)` de minimis threshold (`1,000 lei` = `100,000 bani`), repealed effective `2024-07-01`
    (`HG 1/2016 Titlul VII pct. 79(4)` — F6 sync with `VATSpecial_Gold`). -/
def art305DeMinimisRepealDay : Day := ymd 2024 7 1
def art305FormerDeMinimisBani : Rat := 100000

/-- F6 (former `Art. 305(9)`, repealed `2024-07-01`, `HG VII pct. 79(4)`):
    for events strictly prior to `2024-07-01`, an adjustment with `|adj| < 100,000 bani` (`1,000 lei`)
    is suppressed to `0`; adjustments with `|adj| ≥ 100,000 bani` (and all events on/after `2024-07-01`)
    remain due in full. -/
def applyArt305DeMinimis (eventDay : Day) (adjExactBani : Rat) : Rat :=
  if eventDay < art305DeMinimisRepealDay then
    if -art305FormerDeMinimisBani < adjExactBani && adjExactBani < art305FormerDeMinimisBani then 0
    else adjExactBani
  else adjExactBani

end RoFiscal.L2.TitleVII_Gold

namespace RoFiscal.L2.Art300_Gold

open RoFiscal.Core RoFiscal.L3.CPFBridge RoFiscal.L3.VATDirectiveBridge

/-- Exact upward ceiling integer percentage `ceil(100 * num / den)` (`Art. 300(8)`). -/
def ceilProRataPct300 (num den : Nat) : Option Nat :=
  if den == 0 || den < num then none
  else some ((100 * num + den - 1) / den)

/-- Effective central-budget D300/notice deadline applying `CPF Art. 155(2)` (Dec 25 -> Dec 21 pullback
    or previous working day) and `CPF Art. 75` / `CPC Art. 181(2)` (next working day roll) over the
    verified Romanian holiday calendar (`2025..2032`). -/
private def effectiveD300Deadline (year : Int) (month dom : Nat) : Verdict Day :=
  if month == 12 && dom == 25 then
    prevWorkingDayVerdict (ymd year 12 21)
  else
    nextWorkingDayVerdict (ymd year month dom)

/-!
## 1. Mixed-Regime & Partially Taxable Status (`Art. 300(1)-(2)` & `HG 1/2016 pct. 70(1)`)
-/

inductive TaxpayerStatus300 where
  | nonTaxablePersonOnly
  | fullyTaxableDeductibleOnly
  | fullyTaxableNonDeductibleOnly
  | mixedRegimeTaxablePerson
  | partiallyTaxableDeductibleOnly
  | partiallyTaxableNonDeductibleOnly
  | partiallyTaxableAndMixedRegime
deriving DecidableEq, Repr

inductive PurchaseScope300_2 where
  | nonTaxableActivityArt269Only
  | taxableDeductibleOnly
  | taxableNonDeductibleOnly
  | mixedWithinTaxableKnownAllocationHG70_1
  | mixedWithinTaxableUnknownProportion
  | inseparableTaxableAndNonTaxable
deriving DecidableEq, Repr

inductive EntitlementRule300_2 where
  | deniedNonTaxableActivityArt300_2
  | deniedTaxableNonDeductibleArt300_4
  | fullDeductionArt300_3
  | directAttributionKnownSplitHG70_1
  | proRataRequiredMixedRegime
  | proRataPermittedInseparableRecords
  | pendingActualTaxableCapacityArt300_2
  | directAttributionRequiredSeparateRecords
  | missingSeparateRecordsEvidence
  | conflictingStatusAndPurchaseScope
deriving DecidableEq, Repr

structure TaxpayerStatus300Facts where
  /-- Actual non-taxable operations outside VAT scope (`Art. 269`). -/
  hasActualNonTaxableActivityArt269 : Bool
  /-- Actual taxable-person operations carrying a right to deduct. -/
  hasActualDeductibleTaxableOps : Bool
  /-- Planned/forecast taxable-person operations carrying a right to deduct (`Art. 300(1)` sentence 1). -/
  hasPlannedDeductibleTaxableOps : Bool := false
  /-- Actual taxable-person operations without a right to deduct. -/
  hasActualNonDeductibleTaxableOps : Bool
  /-- Planned/forecast taxable-person operations without a right to deduct (`Art. 300(1)` sentence 1). -/
  hasPlannedNonDeductibleTaxableOps : Bool := false
  canKeepSeparateRecords : Option Bool := none
  purchaseScope : PurchaseScope300_2
deriving DecidableEq, Repr

structure TaxpayerStatus300Result where
  status : TaxpayerStatus300
  isMixedRegime : Bool
  isPartiallyTaxable : Bool
  entitlementRule : EntitlementRule300_2
  proRataPermitted : Bool
deriving DecidableEq, Repr

/-- Evaluates `Art. 300(1)-(2)` and `HG 1/2016 pct. 70(1)`:
    - `Art. 300(1)` sentence 1 allows actual OR planned operations for mixed-regime status;
    - `Art. 300(1)` sentence 2 requires ACTUAL operations in both capacities for partially taxable status;
    - Validates `purchaseScope` against the entity's status (rejecting contradictions such as
      `nonTaxablePersonOnly` with taxable deduction or pro rata);
    - Distinguishes known partial allocation (`HG 70(1)` direct split) from unknown proportion (pro rata). -/
def evalArt300TaxpayerStatus (f : TaxpayerStatus300Facts) : TaxpayerStatus300Result :=
  let hasActualTaxable := f.hasActualDeductibleTaxableOps || f.hasActualNonDeductibleTaxableOps
  let hasDeductible := f.hasActualDeductibleTaxableOps || f.hasPlannedDeductibleTaxableOps
  let hasNonDeductible := f.hasActualNonDeductibleTaxableOps || f.hasPlannedNonDeductibleTaxableOps
  let hasAnyTaxable := hasDeductible || hasNonDeductible
  let isPartially := f.hasActualNonTaxableActivityArt269 && hasActualTaxable
  let isMixed := hasDeductible && hasNonDeductible
  let st : TaxpayerStatus300 :=
    if !hasAnyTaxable then .nonTaxablePersonOnly
    else if isPartially then
      if isMixed then .partiallyTaxableAndMixedRegime
      else if hasDeductible then .partiallyTaxableDeductibleOnly
      else .partiallyTaxableNonDeductibleOnly
    else
      if isMixed then .mixedRegimeTaxablePerson
      else if hasDeductible then .fullyTaxableDeductibleOnly
      else .fullyTaxableNonDeductibleOnly
  let (rule, allowProRata) : EntitlementRule300_2 × Bool :=
    match f.purchaseScope with
    | .nonTaxableActivityArt269Only =>
        if !f.hasActualNonTaxableActivityArt269 then (.conflictingStatusAndPurchaseScope, false)
        else (.deniedNonTaxableActivityArt300_2, false)
    | .taxableNonDeductibleOnly =>
        if !hasNonDeductible then (.conflictingStatusAndPurchaseScope, false)
        else (.deniedTaxableNonDeductibleArt300_4, false)
    | .taxableDeductibleOnly =>
        if !hasDeductible then (.conflictingStatusAndPurchaseScope, false)
        else (.fullDeductionArt300_3, false)
    | .mixedWithinTaxableKnownAllocationHG70_1 =>
        if !isMixed then (.conflictingStatusAndPurchaseScope, false)
        else (.directAttributionKnownSplitHG70_1, false)
    | .mixedWithinTaxableUnknownProportion =>
        if !isMixed then (.conflictingStatusAndPurchaseScope, false)
        else (.proRataRequiredMixedRegime, true)
    | .inseparableTaxableAndNonTaxable =>
        if !f.hasActualNonTaxableActivityArt269 || !hasAnyTaxable then
          (.conflictingStatusAndPurchaseScope, false)
        else if !isPartially then
          -- Art. 300(1) sentence 2 & Art. 300(2) last sentence: inseparable-records pro-rata permission
          -- applies only to a partially taxable person (requiring actual operations in both capacities).
          (.pendingActualTaxableCapacityArt300_2, false)
        else match f.canKeepSeparateRecords with
          | some false => (.proRataPermittedInseparableRecords, true)
          | some true => (.directAttributionRequiredSeparateRecords, false)
          | none => (.missingSeparateRecordsEvidence, false)
  ⟨st, isMixed, isPartially, rule, allowProRata⟩

/-!
## 2. Mixed Purchases & Mixed Investments with `Art. 305` Subsequent Adjustment (`Art. 300(3)-(5),(20)` & `HG 1/2016 pct. 70(1)-(2), 79(15)`)
-/

inductive PurchaseMode300_5 where
  | exclusiveDeductibleArt300_3
  | exclusiveNonDeductibleArt300_4
  | knownPartialSplitHG70_1
  | mixedUnknownProportionArt300_5
  | mixedInvestmentInProgressArt300_5
  | mixedInvestmentFirstUseArt305
deriving DecidableEq, Repr

inductive MixedInvestmentOutcome300 where
  | deductedFull
  | deductedZero
  | deductedKnownSplitHG70_1
  | deductedByProRataArt300_5
  | deductedFullDuringInvestmentDeferredArt305
  | adjustedFirstUseUnderArt305
  | noArt305AdjustmentDue
  | suppressedByFormerDeMinimisArt305_9
  | outsideArt305AdjustmentWindow
  | missingArt305TimelineEvidence
  | conflictingAllocationFacts
  | waivedUnderArt300_20
  | invalidParameters
  | missingRequiredParameters
deriving DecidableEq, Repr

structure MixedInvestment300Facts where
  mode : PurchaseMode300_5
  inputVatBani : Nat
  waiveDeductionOptOutArt300_20 : Bool := false
  proRataPct : Option Nat := none
  knownDeductibleShareBani : Option Nat := none
  /-- For `mixedInvestmentFirstUseArt305`: VAT actually deducted during the investment phase (separate from current-period deduction). -/
  priorDeductedInvestmentVatBani : Option Nat := none
  investmentIsImmovable : Option Bool := none
  /-- Exact rational deductible proportion at first use (`num / den`, e.g. `625 / 1000` for `62.5%` or `60 / 100` for `60%`). -/
  firstUseDeductibleNumerator : Option Nat := none
  firstUseDeductibleDenominator : Option Nat := none
  /-- `Art. 305(3)` adjustment-period start year (required for `mixedInvestmentFirstUseArt305`). -/
  art305StartYear : Option Nat := none
  /-- Event year of the `Art. 305(4)(a)/(5)(a)` identifiable first-use adjustment (or derived from `art305FirstUseEventDate`). -/
  art305AdjustmentYear : Option Nat := none
  /-- Exact date of the identifiable first-use event (`Art. 305(4)(a),(5)(a)`, `HG 70(2)`, `HG 79(15) Ex. 4`),
      determining pre- vs post-`2024-07-01` `OUG 78/2024` de minimis applicability in 2024. -/
  art305FirstUseEventDate : Option TitleVII_Gold.CivilDate := none
deriving DecidableEq, Repr

structure MixedInvestment300Result where
  outcome : MixedInvestmentOutcome300
  deductibleNowBani : Option Rat
  subsequentArt305AnnualAdjustmentBani : Option Rat
  art305AdjustmentRequired : Bool
deriving DecidableEq, Repr

/-- Evaluates `Art. 300(3)-(5),(20)` and `HG 1/2016 pct. 70(1)-(2), 79(15)`:
    - Rejects mutually exclusive `mixedUnknownProportionArt300_5` combined with `knownDeductibleShareBani`;
    - Separates current-period deduction (`deductibleNowBani = 0` on `mixedInvestmentFirstUseArt305`) from
      previously deducted investment VAT (`priorDeductedInvestmentVatBani`);
    - Supports exact fractional direct-use splits (`firstUseDeductibleNumerator / firstUseDeductibleDenominator`, e.g. `62.5%`);
    - Does NOT allow a current `Art. 300(20)` waiver to erase an `Art. 305` clawback on previously deducted VAT;
    - Requires `art305StartYear` and event date/year for `mixedInvestmentFirstUseArt305`, blocks events before
      coverage first, and enforces exact event-period `OUG 78/2024` (`2024-07-01`) de minimis timing
      (withholding a definitive obligation in 2024 when `|rawAdj| < 1,000 lei` and exact event date is absent). -/
def evalArt300MixedAndInvestment (f : MixedInvestment300Facts) : Verdict MixedInvestment300Result :=
  match f.mode with
  | .mixedInvestmentFirstUseArt305 =>
      -- The adjustment is tested on its event day, or its year, before any other fact.
      let eventBeforeCoverage : Bool :=
        match f.art305FirstUseEventDate, f.art305AdjustmentYear with
        | some ed, _ => ed.valid && decide (ed.day < vatRateMinValidDay)
        | none, some ay => decide (ymd (ay : Int) 12 31 < vatRateMinValidDay)
        | none, none => false
      if eventBeforeCoverage then .blocked (.beforeCoverage vatRateMinValidDay) else
      -- A current-period Art. 300(20) waiver NEVER suppresses Art. 305 adjustment on already-deducted investment VAT!
      match f.priorDeductedInvestmentVatBani, f.investmentIsImmovable,
            f.firstUseDeductibleNumerator, f.firstUseDeductibleDenominator with
      | some priorDed, some immov, some num, some den =>
          if f.inputVatBani < priorDed || den == 0 || den < num then
            .value ⟨.invalidParameters, none, none, false⟩
          else
            let eventDateInvalid : Bool :=
              match f.art305FirstUseEventDate with
              | none => false
              | some ed => !ed.valid
            if eventDateInvalid then
              .value ⟨.invalidParameters, none, none, false⟩
            else
              let dateYearConflict : Bool :=
                match f.art305FirstUseEventDate, f.art305AdjustmentYear with
                | some ed, some ay => ed.y != (ay : Int)
                | _, _ => false
              if dateYearConflict then
                .value ⟨.invalidParameters, none, none, false⟩
              else
                  let effEventYearOpt : Option Nat :=
                    match f.art305FirstUseEventDate, f.art305AdjustmentYear with
                    | some ed, _ => some ed.y.toNat
                    | none, some ay => some ay
                    | none, none => none
                  match f.art305StartYear, effEventYearOpt with
                  | none, _ | _, none =>
                      .value ⟨.missingArt305TimelineEvidence, some 0, none, false⟩
                  | some sy, some ey =>
                      let periodNat : Nat := if immov then 20 else 5
                      if ey < sy then
                        .value ⟨.invalidParameters, none, none, false⟩
                      else if sy + periodNat ≤ ey then
                        .value ⟨.outsideArt305AdjustmentWindow, some 0, some 0, false⟩
                      else
                        let period : Rat := (periodNat : Rat)
                        let targetDed : Rat := (f.inputVatBani : Rat) * (num : Rat) / (den : Rat)
                        let rawAdj : Rat := (targetDed - (priorDed : Rat)) / period
                        if rawAdj == 0 then
                          .value ⟨.noArt305AdjustmentDue, some 0, some 0, false⟩
                        else
                          let belowFormerDeMinimis : Bool :=
                            -TitleVII_Gold.art305FormerDeMinimisBani < rawAdj && rawAdj < TitleVII_Gold.art305FormerDeMinimisBani
                          let finalAdjOpt : Option Rat :=
                            if ey ≤ 2023 then
                              some (TitleVII_Gold.applyArt305DeMinimis (ymd (ey : Int) 12 31) rawAdj)
                            else if 2025 ≤ ey then
                              some rawAdj
                            else
                              -- ey == 2024 straddles the 2024-07-01 OUG 78/2024 repeal boundary
                              if !belowFormerDeMinimis then
                                some rawAdj
                              else match f.art305FirstUseEventDate with
                                | some ed => some (TitleVII_Gold.applyArt305DeMinimis ed.day rawAdj)
                                | none => none
                          match finalAdjOpt with
                          | none =>
                              .value ⟨.missingArt305TimelineEvidence, some 0, none, false⟩
                          | some finalAdj =>
                              if finalAdj == 0 then
                                .value ⟨.suppressedByFormerDeMinimisArt305_9, some 0, some 0, false⟩
                              else
                                .value ⟨.adjustedFirstUseUnderArt305, some 0, some finalAdj, true⟩
      | _, _, _, _ => .value ⟨.missingRequiredParameters, none, none, false⟩
  | _ =>
      if f.waiveDeductionOptOutArt300_20 then
        .value ⟨.waivedUnderArt300_20, some 0, some 0, false⟩
      else match f.mode with
        | .exclusiveDeductibleArt300_3 =>
            .value ⟨.deductedFull, some (f.inputVatBani : Rat), some 0, false⟩
        | .exclusiveNonDeductibleArt300_4 =>
            .value ⟨.deductedZero, some 0, some 0, false⟩
        | .knownPartialSplitHG70_1 =>
            match f.knownDeductibleShareBani with
            | none => .value ⟨.missingRequiredParameters, none, none, false⟩
            | some share =>
                if f.inputVatBani < share then .value ⟨.invalidParameters, none, none, false⟩
                else .value ⟨.deductedKnownSplitHG70_1, some (share : Rat), some 0, false⟩
        | .mixedUnknownProportionArt300_5 =>
            if f.knownDeductibleShareBani.isSome then
              .value ⟨.conflictingAllocationFacts, none, none, false⟩
            else match f.proRataPct with
              | none => .value ⟨.missingRequiredParameters, none, none, false⟩
              | some pct =>
                  if 100 < pct then .value ⟨.invalidParameters, none, none, false⟩
                  else .value ⟨.deductedByProRataArt300_5, some ((f.inputVatBani : Rat) * (pct : Rat) / 100), some 0, false⟩
        | .mixedInvestmentInProgressArt300_5 =>
            .value ⟨.deductedFullDuringInvestmentDeferredArt305, some (f.inputVatBani : Rat), none, true⟩
        | .mixedInvestmentFirstUseArt305 =>
            .value ⟨.invalidParameters, none, none, false⟩

/-!
## 3. Annual Definitive Pro Rata, `Art. 300(7)` Exclusions, `Art. 287` Lineage & Open Question #1 (`Art. 300(6)-(8),(19)` & `HG 1/2016 pct. 70(3)-(4)`)
-/

/-- Underlying operation classification under `Art. 300(7)(a)-(c)` (preserved even on `Art. 287` adjustments!). -/
inductive TurnoverKind300_7 where
  | ordinarySupply
  | usedCapitalGoodNonRealEstate
  | selfSupplyOrTransferArt270_271
  | financialArt292_2a
  | realEstateNonCapital
  | usedCapitalGoodRealEstate
deriving DecidableEq, Repr

structure TurnoverLine300 where
  /-- General VAT chargeability date of the supply or of the `Art. 287` adjustment (`Art. 300(8),(19)`). -/
  generalChargeDay : Day
  amountInclPriceSubsidyBani : Int
  allowsDeduction : Bool
  /-- Underlying `Art. 300(7)` classification (preserved for `Art. 287` base adjustments so credits on excluded
      disposals stay excluded and credits on disputed real-estate sales track the same dispute!). -/
  kind : TurnoverKind300_7
  /-- Whether this line is a signed `Art. 287` taxable-base adjustment (discount, return, bad debt, etc.). -/
  isArt287BaseAdjustment : Bool := false
  /-- `HG 1/2016 pct. 70(4)(a)`: requires limited technical equipment and personnel resources. -/
  limitedTechAndStaffResources : Bool := false
  /-- `HG 1/2016 pct. 70(4)(b)`: not directly linked to the main economic activity. -/
  notDirectlyLinkedToMainActivity : Bool := false
  /-- `HG 1/2016 pct. 70(4)(c)`: insignificant purchases and deductible VAT for this operation. -/
  insignificantPurchasesAndVat : Bool := false
deriving DecidableEq, Repr

/-- `HG 1/2016 Titlul VII pct. 70(4)`: cumulative 3-factor test for whether an operation is incidental. -/
def TurnoverLine300.isIncidentalHG70_4 (r : TurnoverLine300) : Bool :=
  r.limitedTechAndStaffResources && r.notDirectlyLinkedToMainActivity && r.insignificantPurchasesAndVat

inductive ProRataComputationStatus300 where
  | computedDefinitive
  | disputedNonIncidentalCapitalRealEstate300_7aVs7c
  | invalidNegativeOrZeroDenominator
deriving DecidableEq, Repr

structure AnnualProRata300Facts where
  year : Int
  lines : List TurnoverLine300
  publicFundingWithoutRightBani : Nat := 0
  filingYearEndAdjustmentReturn : Bool := true
deriving DecidableEq, Repr

structure AnnualProRata300Result where
  status : ProRataComputationStatus300
  /-- Definitive pro rata percentage (ceiling-rounded) when unambiguous. -/
  definitiveProRataPct : Option Nat
  /-- Under Reading 1 (`Art. 300(7)(a)` excludes used capital real estate even if non-incidental). -/
  proRataExcludingCapitalRealEstatePct : Option Nat
  /-- Under Reading 2 (`Art. 300(7)(a)`'s reference to `lit. c)` sends non-incidental real estate into pro rata). -/
  proRataIncludingNonIncidentalCapitalRealEstatePct : Option Nat
  /-- `Art. 300(8)` last sentence: filing obligation to attach calculation-method document to D300. -/
  calculationMethodAttachmentRequired : Bool
deriving DecidableEq, Repr

private def aggregateLines300 (year : Int) (lines : List TurnoverLine300)
    (publicFunding : Nat) (includeNonIncidentalCapitalRealEstate : Bool) : Int × Int × Bool :=
  lines.foldl (fun (num, den, hasDisputed) r =>
    if r.generalChargeDay < ymd year 1 1 || r.generalChargeDay > ymd year 12 31 then
      (num, den, hasDisputed)
    else
      let inc := r.isIncidentalHG70_4
      let (included, disputed) : Bool × Bool :=
        match r.kind with
        | .ordinarySupply => (true, false)
        | .usedCapitalGoodNonRealEstate | .selfSupplyOrTransferArt270_271 => (false, false)
        | .financialArt292_2a | .realEstateNonCapital => (!inc, false)
        | .usedCapitalGoodRealEstate =>
            if inc then (false, false)
            else (includeNonIncidentalCapitalRealEstate, true)
      if !included then (num, den, hasDisputed || disputed)
      else
        let amt := r.amountInclPriceSubsidyBani
        (if r.allowsDeduction then num + amt else num, den + amt, hasDisputed || disputed)
  ) (0, (publicFunding : Int), false)

private def pctFromTotals300 (num den : Int) : Option Nat :=
  if den ≤ 0 || num < 0 || den < num then none
  else ceilProRataPct300 num.toNat den.toNat

private def annualProRata (f : AnnualProRata300Facts) : AnnualProRata300Result :=
  let (numExcl, denExcl, hasDisputed) := aggregateLines300 f.year f.lines f.publicFundingWithoutRightBani false
  let (numIncl, denIncl, _) := aggregateLines300 f.year f.lines f.publicFundingWithoutRightBani true
  let pctExcl := pctFromTotals300 numExcl denExcl
  let pctIncl := pctFromTotals300 numIncl denIncl
  if hasDisputed then
    ⟨.disputedNonIncidentalCapitalRealEstate300_7aVs7c, none, pctExcl, pctIncl, f.filingYearEndAdjustmentReturn⟩
  else match pctExcl with
    | none => ⟨.invalidNegativeOrZeroDenominator, none, none, pctIncl, f.filingYearEndAdjustmentReturn⟩
    | some p => ⟨.computedDefinitive, some p, some p, pctIncl, f.filingYearEndAdjustmentReturn⟩

/-- Evaluates `Art. 300(6)-(8),(19)` and `HG 1/2016 pct. 70(3)-(4)`:
    - Blocks a year that ends before coverage (`beforeCoverage`);
    - Filters rows by general VAT chargeability year (`Art. 300(8),(19)`), preserving the original `Art. 300(7)`
      exclusion/dispute classification on signed `Art. 287` adjustments (`isArt287BaseAdjustment = true`);
    - Enforces `Art. 300(7)(a)-(c)` exclusions using the 3-factor cumulative incidental test (`HG 70(4)`);
    - Preserves `.disputedNonIncidentalCapitalRealEstate300_7aVs7c` whenever a non-incidental used real-estate
      capital good is present in that year, EVEN when both readings numerically round to the same percentage! -/
def evalArt300TurnoverExclusionsAndProRata (f : AnnualProRata300Facts) : Verdict AnnualProRata300Result :=
  if ymd f.year 12 31 < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else .value (annualProRata f)

/-!
## 4. Provisional Pro Rata, Effective `CPF 75 / 155(2)` Deadlines & Notification Compliance (`Art. 300(9)-(10)`)
-/

inductive VatFilingPeriod300 where
  | monthly
  | quarterly
deriving DecidableEq, Repr

inductive ProvisionalStage300 where
  | annualContinuingArt300_9
  | newlyMixedMidYearArt300_10a
  | newlyRegisteredArt300_10b
  | reregisteredDifferentYearArt300_10b
  | reregisteredSameYearArt300_10c
  | purchasesOnlyFutureMixedArt300_10d
deriving DecidableEq, Repr

inductive EstimationBasis300 where
  | priorYearDefinitive
  | currentYearEstimatedOps
  | continuedPriorProvisional
  | firstSalesYearEstimatedOps
deriving DecidableEq, Repr

inductive NoticeCompliance300 where
  | notRegisteredArt316
  | noNoticeRequired
  | noticeRequiredPendingSubmission
  | compliantNoticeSubmitted
  | timelySubmissionMissingCommunicatedRate
  | missingCalculationMethodInNotice
  | communicatedRateMismatch
  | invalidNoticeDateBeforeEventOrYear
  | lateNoticeSubmitted
  | missingRequiredInputs
  | invalidInputs
deriving DecidableEq, Repr

structure ProvisionalNotice300Facts where
  year : Int
  taxpayerRegisteredArt316 : Bool
  stage : ProvisionalStage300
  filingPeriod : VatFilingPeriod300
  /-- Required ONLY for `300(10)(a)-(b)` (`1..12`); optional for `(9)`, `(10)(c)`, `(10)(d)`. -/
  eventMonth : Option Nat := none
  priorYearDefinitivePct : Option Nat := none
  priorSameYearProvisionalPct : Option Nat := none
  estimatedPct : Option Nat := none
  mixChangedVsPriorYear : Bool := false
  noticeSubmittedDay : Option Day := none
  calculationMethodIncluded : Option Bool := none
  /-- Optional rate stated in the submitted notice (verified against the computed provisional rate if provided). -/
  communicatedProRataPct : Option Nat := none
deriving DecidableEq, Repr

structure ProvisionalNotice300Result where
  provisionalProRataPct : Option Nat
  estimationBasis : Option EstimationBasis300
  noticeRequired : Bool
  calculationMethodRequired : Bool
  noticeDeadline : Option Day
  compliance : NoticeCompliance300
deriving DecidableEq, Repr

/-- Nominal first `Art. 323` VAT return due date `(year, month, 25)` following monthly or quarterly period. -/
private def firstReturnNominalYmd323 (year : Int) (month : Nat) (period : VatFilingPeriod300) :
    Option (Int × Nat × Nat) :=
  if month < 1 || 12 < month then none
  else
    let endMonth : Nat :=
      match period with
      | .monthly => month
      | .quarterly =>
          if month ≤ 3 then 3
          else if month ≤ 6 then 6
          else if month ≤ 9 then 9
          else 12
    if endMonth == 12 then some (year + 1, 1, 25)
    else some (year, endMonth + 1, 25)

private def checkNoticeCompliance300 (earliestDay deadline : Day) (expectedPct : Nat) (methodRequired : Bool)
    (submitted : Option Day) (methodIncluded : Option Bool) (communicatedPct : Option Nat) : NoticeCompliance300 :=
  match submitted with
  | none => .noticeRequiredPendingSubmission
  | some d =>
      if d < earliestDay then .invalidNoticeDateBeforeEventOrYear
      else if deadline < d then .lateNoticeSubmitted
      else if methodRequired && methodIncluded != some true then .missingCalculationMethodInNotice
      else match communicatedPct with
        | some cp => if cp != expectedPct then .communicatedRateMismatch else .compliantNoticeSubmitted
        | none => .timelySubmissionMissingCommunicatedRate

/-- Evaluates `Art. 300(9)-(10)` for monthly and quarterly `Art. 322` filers:
    - Applies `CPF Art. 75`, `CPC Art. 181(2)` (weekend/holiday forward roll: e.g. Sun Jan 25 -> Mon Jan 26,
      Sat Apr 25 -> Mon Apr 27) and `CPF Art. 155(2)` (Dec 25 -> Dec 21 pullback: Nov monthly due Dec 21);
    - Blocks cleanly outside the verified `2025..2032` Romanian holiday calendar;
    - Never silently falls back to `estimatedPct` when `mixChangedVsPriorYear = false` and prior rate is missing;
    - Enforces lower date bounds (`≥ Jan 1` of `year` for `(9)` or `≥ 1st of eventMonth` for `(10)(a)-(b)`);
    - Requires `eventMonth` only for `(10)(a)-(b)` and verifies `communicatedProRataPct` when supplied. -/
def evalArt300ProvisionalAndNotice (f : ProvisionalNotice300Facts) : Verdict ProvisionalNotice300Result :=
  if ymd f.year 12 31 < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else if !f.taxpayerRegisteredArt316 then
    .value ⟨none, none, false, false, none, .notRegisteredArt316⟩
  else match f.stage with
    | .annualContinuingArt300_9 =>
        match effectiveD300Deadline f.year 1 25 with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value deadline =>
            let (pctOpt, basis) :=
              if f.mixChangedVsPriorYear then (f.estimatedPct, EstimationBasis300.currentYearEstimatedOps)
              else (f.priorYearDefinitivePct, EstimationBasis300.priorYearDefinitive)
            match pctOpt with
            | none => .value ⟨none, some basis, true, true, some deadline, .missingRequiredInputs⟩
            | some p =>
                if 100 < p then .value ⟨none, some basis, true, true, some deadline, .invalidInputs⟩
                else
                  let comp := checkNoticeCompliance300 (ymd f.year 1 1) deadline p true
                    f.noticeSubmittedDay f.calculationMethodIncluded f.communicatedProRataPct
                  .value ⟨some p, some basis, true, true, some deadline, comp⟩
    | .newlyMixedMidYearArt300_10a | .newlyRegisteredArt300_10b | .reregisteredDifferentYearArt300_10b =>
        match f.eventMonth with
        | none => .value ⟨none, some .currentYearEstimatedOps, true, false, none, .missingRequiredInputs⟩
        | some m =>
            match firstReturnNominalYmd323 f.year m f.filingPeriod with
            | none => .value ⟨none, some .currentYearEstimatedOps, true, false, none, .invalidInputs⟩
            | some (dy, dm, dd) =>
                match effectiveD300Deadline dy dm dd with
                | .blocked b => .blocked b
                | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                | .value deadline =>
                    match f.estimatedPct with
                    | none => .value ⟨none, some .currentYearEstimatedOps, true, false, some deadline, .missingRequiredInputs⟩
                    | some p =>
                        if 100 < p then
                          .value ⟨none, some .currentYearEstimatedOps, true, false, some deadline, .invalidInputs⟩
                        else
                          let comp := checkNoticeCompliance300 (ymd f.year m 1) deadline p false
                            f.noticeSubmittedDay f.calculationMethodIncluded f.communicatedProRataPct
                          .value ⟨some p, some .currentYearEstimatedOps, true, false, some deadline, comp⟩
    | .reregisteredSameYearArt300_10c =>
        match f.priorSameYearProvisionalPct with
        | some p =>
            if 100 < p then .value ⟨none, some .continuedPriorProvisional, false, false, none, .invalidInputs⟩
            else .value ⟨some p, some .continuedPriorProvisional, false, false, none, .noNoticeRequired⟩
        | none => .value ⟨none, some .continuedPriorProvisional, false, false, none, .missingRequiredInputs⟩
    | .purchasesOnlyFutureMixedArt300_10d =>
        match f.estimatedPct with
        | some p =>
            if 100 < p then .value ⟨none, some .firstSalesYearEstimatedOps, false, false, none, .invalidInputs⟩
            else .value ⟨some p, some .firstSalesYearEstimatedOps, false, false, none, .noNoticeRequired⟩
        | none => .value ⟨none, some .firstSalesYearEstimatedOps, false, false, none, .missingRequiredInputs⟩

/-!
## 5. Definitive Deduction, Purchases-Only Pool & Year-End Regularization (`Art. 300(12)-(14)`)
-/

inductive RegularizationRegime300 where
  | ordinaryAnnualArt300_12
  | registrationExceptionArt300_10bOrC
  | purchasesOnlyPoolArt300_10d_13
deriving DecidableEq, Repr

inductive ReturnPlacement300 where
  | lastPeriodOfYearD300RegularizationRow
  | lastReturnUponVatCancellationD300
  | deferredUntilFirstSalesYearEndArt300_13
  | unresolvedCancellationBeforeFirstSalesYearArt300_13
  | missingDefinitiveProRataPct
  | invalidInputs
deriving DecidableEq, Repr

structure MixedPurchaseLine300 where
  inputVatBani : Nat
  provisionalDeductedBani : Nat
  /-- `true` ONLY when the taxpayer elected FULL 100% deduction during investment under `Art. 300(5)` sentence 2
      (adjusted later under `Art. 305`, NOT in the `Art. 300(12)-(13)` pro-rata regularization).
      Ordinary mixed investments deducted provisionally at pro rata have this flag `false` and ARE regularized! -/
  electedFullDeductionMixedInvestmentArt300_5 : Bool := false
  inProvisionalProRataPeriod : Bool := true
deriving DecidableEq, Repr

structure Regularization300Facts where
  regime : RegularizationRegime300
  lines : List MixedPurchaseLine300
  /-- Optional while deferred under `Art. 300(13)` before first sales year closes or when `onlyDeductibleOpsInFirstSalesYear = true`. -/
  definitiveProRataPct : Option Nat := none
  firstSalesYearClosed : Bool := true
  onlyDeductibleOpsInFirstSalesYear : Bool := false
  vatRegistrationCancelled : Bool := false
deriving DecidableEq, Repr

structure Regularization300Result where
  eligibleInputVatBani : Nat
  provisionalDeductedBani : Nat
  definitiveDeductibleBani : Option Rat
  regularizationDeltaBani : Option Rat
  effectiveFinalPct : Option Nat
  returnPlacement : ReturnPlacement300
  calculationMethodAttachmentRequired : Bool
deriving DecidableEq, Repr

/-- Evaluates `Art. 300(12)-(14)`:
    - Rejects inconsistent purchase lines where `provisionalDeductedBani > inputVatBani`;
    - Excludes ONLY investments where the taxpayer elected full `Art. 300(5)` deduction (NOT provisional mixed investments);
    - Preserves `Art. 300(13)` deferral without requiring an unknowable `definitiveProRataPct` before first sales close;
    - Blocks premature pool release on VAT cancellation before first sales year closes
      (`.unresolvedCancellationBeforeFirstSalesYearArt300_13`) instead of overriding `Art. 300(13)`. -/
def evalArt300YearEndAndPoolRegularization (f : Regularization300Facts) : Regularization300Result :=
  let hasInvalidLine : Bool := f.lines.any (fun l => decide (l.inputVatBani < l.provisionalDeductedBani))
  let pctInvalid : Bool :=
    match f.definitiveProRataPct with
    | some p => decide (100 < p)
    | none => false
  if hasInvalidLine || pctInvalid then
    ⟨0, 0, none, none, none, .invalidInputs, false⟩
  else
    let eligibleLines := f.lines.filter (fun l =>
      match f.regime with
      | .ordinaryAnnualArt300_12 => !l.electedFullDeductionMixedInvestmentArt300_5
      | .registrationExceptionArt300_10bOrC =>
          !l.electedFullDeductionMixedInvestmentArt300_5 && l.inProvisionalProRataPeriod
      | .purchasesOnlyPoolArt300_10d_13 => !l.electedFullDeductionMixedInvestmentArt300_5)
    let totalInput := eligibleLines.foldl (fun acc l => acc + l.inputVatBani) 0
    let totalProv := eligibleLines.foldl (fun acc l => acc + l.provisionalDeductedBani) 0
    if f.regime == .purchasesOnlyPoolArt300_10d_13 && !f.firstSalesYearClosed then
      if f.vatRegistrationCancelled then
        ⟨totalInput, totalProv, none, none, none, .unresolvedCancellationBeforeFirstSalesYearArt300_13, false⟩
      else
        ⟨totalInput, totalProv, none, some 0, none, .deferredUntilFirstSalesYearEndArt300_13, false⟩
    else
      let finalPctOpt : Option Nat :=
        if f.regime == .purchasesOnlyPoolArt300_10d_13 && f.onlyDeductibleOpsInFirstSalesYear then some 100
        else f.definitiveProRataPct
      match finalPctOpt with
      | none =>
          ⟨totalInput, totalProv, none, none, none, .missingDefinitiveProRataPct, false⟩
      | some finalPct =>
          let defDed : Rat := (totalInput : Rat) * (finalPct : Rat) / 100
          let delta : Rat := defDed - (totalProv : Rat)
          let placement : ReturnPlacement300 :=
            if f.vatRegistrationCancelled then .lastReturnUponVatCancellationD300
            else .lastPeriodOfYearD300RegularizationRow
          ⟨totalInput, totalProv, some defDed, some delta, some finalPct, placement, true⟩

/-!
## 6. Capital Goods Subsequent Annual Pro-Rata Adjustment (`Art. 300(15)`, `Art. 305` & `HG 1/2016 pct. 79(16),(20)`)
-/

inductive CapitalAdjustmentStatus300_15 where
  | adjustmentDueLastPeriodD300
  | noProRataChangeZeroAdjustment
  | zeroBasisNoAdjustment
  | suppressedByFormerDeMinimisArt305_9
  | outsideAdjustmentPeriodNoAdjustment
  | invalidParameters
deriving DecidableEq, Repr

structure CapitalAdjustment300_15Facts where
  isImmovable : Bool
  /-- `Art. 305(3)` adjustment-period start year (acquisition/first-use year, NOT a delayed deduction year). -/
  art305StartYear : Nat
  adjustmentYear : Nat
  initialDeductibleVatBani : Nat
  /-- Optional paid VAT basis for cash-VAT capital goods (`HG 1/2016 pct. 79(20)`): when supplied,
      annual adjustment is computed on `paidBasisVatBani` instead of total invoice VAT. -/
  paidBasisVatBani : Option Nat := none
  initialDefinitiveProRataPct : Nat
  currentYearDefinitiveProRataPct : Nat
deriving DecidableEq, Repr

structure CapitalAdjustment300_15Result where
  status : CapitalAdjustmentStatus300_15
  annualFractionDenominator : Nat
  annualAdjustmentBani : Option Rat
  reportInLastPeriodD300RegularizationRow : Bool
deriving DecidableEq, Repr

/-- Evaluates `Art. 300(15) pct. 1-4`, `Art. 305`, and `HG 1/2016 pct. 79(16),(20)`:
    - Blocks historical pre-2017 adjustment years (matching `TitleVII_Gold.evalCapitalGoodAnnualProRataAdjustment`);
    - Reuses `TitleVII_Gold.applyArt305DeMinimis` at `ymd adjustmentYear 12 31`: suppresses `|adj| < 1,000 lei`
      for `adjustmentYear ≤ 2023` (former `Art. 305(9)`) and reports all non-zero amounts from `2024` onward
      (following `OUG 78/2024` repeal from `2024-07-01`);
    - Returns `.noProRataChangeZeroAdjustment` (not due) when percentages are unchanged;
    - Supports `HG 79(20)` cash-VAT paid-basis restriction via `paidBasisVatBani`. -/
def evalArt300CapitalGoodAnnualAdjustment (f : CapitalAdjustment300_15Facts) :
    Verdict CapitalAdjustment300_15Result :=
  let denom : Nat := if f.isImmovable then 20 else 5
  let subsequentYears : Nat := if f.isImmovable then 19 else 4
  let paidInvalid : Bool :=
    match f.paidBasisVatBani with
    | some p => decide (f.initialDeductibleVatBani < p)
    | none => false
  if ymd (f.adjustmentYear : Int) 12 31 < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else if 100 < f.initialDefinitiveProRataPct || 100 < f.currentYearDefinitiveProRataPct || paidInvalid then
    .value ⟨.invalidParameters, denom, none, false⟩
  else if f.adjustmentYear ≤ f.art305StartYear ||
          f.art305StartYear + subsequentYears < f.adjustmentYear then
    .value ⟨.outsideAdjustmentPeriodNoAdjustment, denom, some 0, false⟩
  else if f.currentYearDefinitiveProRataPct == f.initialDefinitiveProRataPct then
    .value ⟨.noProRataChangeZeroAdjustment, denom, some 0, false⟩
  else
    let basisVat : Nat := f.paidBasisVatBani.getD f.initialDeductibleVatBani
    if basisVat == 0 then
      .value ⟨.zeroBasisNoAdjustment, denom, some 0, false⟩
    else
      let step1 : Rat := (basisVat : Rat) / (denom : Rat)
      let step2 : Rat := step1 * (f.currentYearDefinitiveProRataPct : Rat) / 100
      let step3 : Rat := ((basisVat : Rat) * (f.initialDefinitiveProRataPct : Rat) / 100) / (denom : Rat)
      let rawAdj : Rat := step2 - step3
      let adjDay : Day := ymd (f.adjustmentYear : Int) 12 31
      let finalAdj : Rat := TitleVII_Gold.applyArt305DeMinimis adjDay rawAdj
      if rawAdj != 0 && finalAdj == 0 then
        .value ⟨.suppressedByFormerDeMinimisArt305_9, denom, some 0, false⟩
      else
        .value ⟨.adjustmentDueLastPeriodD300, denom, some finalAdj, finalAdj != 0⟩

/-!
## 7. Special & Sectoral Pro Rata (`Art. 300(18)` & Open Question #2)
-/

inductive SpecialProRataBasis300 where
  | taxpayerApprovedSingleArt300_16a
  | taxpayerAuthorizedSectoralArt300_16b
  | ministryImposedSingleArt300_17a
  | ministryImposedSectoralArt300_17b
deriving DecidableEq, Repr

inductive SpecialProRataOutcome300_18 where
  | computedFromMinistryDecisionOpsArt300_18a
  | computedFromSectorOpsArt300_18b
  | missingDistinctSectorAccountingArt300_16b
  | missingRequiredTurnoverTotals
  | statutoryDefectOmittedArt300_17a
  | statutoryDefectCollisionArt300_17b
  | invalidZeroOrExcessTurnover
deriving DecidableEq, Repr

structure SpecialProRata300_18Facts where
  basis : SpecialProRataBasis300
  hasDistinctSectorAccounting : Option Bool := none
  approvedMidYear : Bool := false
  /-- Required for `Art. 300(16)(a)` and `Art. 300(17)(a)/(b)` comparison; optional for `(16)(b)`. -/
  decisionDeductibleTurnoverBani : Option Nat := none
  decisionTotalTurnoverBani : Option Nat := none
  /-- Required for `Art. 300(16)(b)` and `Art. 300(17)(b)` comparison; optional for `(16)(a)`. -/
  sectorDeductibleTurnoverBani : Option Nat := none
  sectorTotalTurnoverBani : Option Nat := none
deriving DecidableEq, Repr

structure SpecialProRata300_18Result where
  outcome : SpecialProRataOutcome300_18
  specialProRataPct : Option Nat
  decisionOpsPct : Option Nat
  sectorOpsPct : Option Nat
  requiresRecalculationFromYearStart : Bool
  /-- `true` ONLY when a valid special or sectoral pro rata was computed for the `Art. 300(6)-(15)` rules. -/
  extendsArt300_6To15 : Bool
deriving DecidableEq, Repr

private def optCeilPct (numOpt denOpt : Option Nat) : Option (Option Nat) :=
  match numOpt, denOpt with
  | some num, some den => some (ceilProRataPct300 num den)
  | _, _ => none

/-- Evaluates `Art. 300(18)` from supplied Ministry-decision and/or sector turnover totals:
    - Conditional inputs: `(16)(a)` requires only decision totals; `(16)(b)` requires only sector totals
      plus `hasDistinctSectorAccounting = some true`;
    - `extendsArt300_6To15` is `true` ONLY on validly computed `(16)(a)`/`(16)(b)` outcomes (never on errors/defects);
    - Preserves Open Question #2 for the enacted `Art. 300(17)(a)` omission and `Art. 300(17)(b)` collision. -/
def evalArt300SpecialProRata (f : SpecialProRata300_18Facts) : SpecialProRata300_18Result :=
  let decOpt := optCeilPct f.decisionDeductibleTurnoverBani f.decisionTotalTurnoverBani
  let secOpt := optCeilPct f.sectorDeductibleTurnoverBani f.sectorTotalTurnoverBani
  let decPct : Option Nat := decOpt.join
  let secPct : Option Nat := secOpt.join
  match f.basis with
  | .taxpayerApprovedSingleArt300_16a =>
      match decOpt with
      | none => ⟨.missingRequiredTurnoverTotals, none, none, secPct, false, false⟩
      | some none => ⟨.invalidZeroOrExcessTurnover, none, none, secPct, false, false⟩
      | some (some p) => ⟨.computedFromMinistryDecisionOpsArt300_18a, some p, some p, secPct, f.approvedMidYear, true⟩
  | .taxpayerAuthorizedSectoralArt300_16b =>
      if f.hasDistinctSectorAccounting != some true then
        ⟨.missingDistinctSectorAccountingArt300_16b, none, decPct, secPct, false, false⟩
      else match secOpt with
        | none => ⟨.missingRequiredTurnoverTotals, none, decPct, none, false, false⟩
        | some none => ⟨.invalidZeroOrExcessTurnover, none, decPct, none, false, false⟩
        | some (some p) => ⟨.computedFromSectorOpsArt300_18b, some p, decPct, some p, false, true⟩
  | .ministryImposedSingleArt300_17a =>
      ⟨.statutoryDefectOmittedArt300_17a, none, decPct, secPct, false, false⟩
  | .ministryImposedSectoralArt300_17b =>
      ⟨.statutoryDefectCollisionArt300_17b, none, decPct, secPct, false, false⟩

/-!
## 8. Kernel-Verified Theorems & Counterexample Proofs
-/

/-- **Universal Exact Ceiling Theorem (`Art. 300(8)`)**:
    For every `num ≤ den` with `0 < den`, `ceilProRataPct300 num den = some p` with `p ≤ 100`
    and `100 * num ≤ p * den`. -/
theorem art300_8_ceil_bounds (num den : Nat) (hPos : 0 < den) (hLe : num ≤ den) :
    ∃ p, ceilProRataPct300 num den = some p ∧ p ≤ 100 ∧ 100 * num ≤ p * den := by
  have hNe : (den == 0) = false := by
    have : den ≠ 0 := by omega
    simp [this]
  have hNotLt : ¬ (den < num) := by omega
  refine ⟨(100 * num + den - 1) / den, ?_, ?_, ?_⟩
  · unfold ceilProRataPct300
    simp [hNe, hNotLt]
  · have hLt : (100 * num + den - 1) / den < 101 := Nat.div_lt_of_lt_mul (by omega)
    omega
  · have hDivMod : den * ((100 * num + den - 1) / den) + (100 * num + den - 1) % den = 100 * num + den - 1 :=
      Nat.div_add_mod (100 * num + den - 1) den
    have hModLt : (100 * num + den - 1) % den < den := Nat.mod_lt _ hPos
    have hMul : ((100 * num + den - 1) / den) * den = den * ((100 * num + den - 1) / den) :=
      Nat.mul_comm _ _
    omega

/-- **Closed Counterexample & Open-Question Proofs (All Independent-Review Findings)**:
    1. `Art. 300(9)-(10)` effective `CPF 75 / 155(2)` dates: Sun Jan 25 2026 -> Mon Jan 26 timely;
       Feb 2026 Q1 -> Mon Apr 27 timely; Nov 2026 monthly -> Mon Dec 21 (Dec 22 late); Jan 2 2025 notice rejected;
       missing prior rate with unchanged mix returns `.missingRequiredInputs` (no silent fallback);
    2. `Art. 300(15)`: the HG 79(16) machine years 2017 to 2020 and the de minimis years 2023 and 2024 are before
       coverage; HG 79(20) cash-VAT paid basis in 2026 (`36,000` of `48,000`, 40%->60%) = `+1,440`, and a zero
       paid basis gives no adjustment;
    3. `Art. 300(5)` & `HG 79(15) Ex. 4`: 6M building (`priorDeducted = 6M`, 60%) -> `deductibleNow = 0`, `-120,000/yr`;
       `62.5%` fractional split works; current waiver does NOT erase Art. 305 adjustment; first-use events of 2024 and
       an adjustment year of 2016 are before coverage; provisional mixed investment (`40k` on `100k`, 30% final)
       regularizes to `-10k`;
    4. `Art. 300(13)-(14)`: deferral without `definitiveProRataPct`; cancellation before first sales blocked;
       `1,200` provisional on `1,000` VAT rejected;
    5. `Art. 287` credits preserve `Art. 300(7)` exclusion (`60/100` + `-10` discount on excluded machine = `60%`)
       and dispute (`60% / 32%`), and equal-rounding non-incidental real estate (`60% / 60%`) preserves dispute status;
    6. `Art. 300(1)-(2)`: planned-only streams do not make partially taxable today; `nonTaxablePersonOnly` + taxable scope conflicts;
       `Art. 300(18)` conditional inputs & `extendsArt300_6To15 = false` on defect. -/
theorem art300_review_counterexamples_verified :
    -- 1. Art. 300(9)-(10) effective CPF 75 / CPF 155(2) deadlines & communicated-rate requirement
    (evalArt300ProvisionalAndNotice {
        year := 2026, taxpayerRegisteredArt316 := true, stage := .annualContinuingArt300_9,
        filingPeriod := .monthly, priorYearDefinitivePct := some 45,
        noticeSubmittedDay := some (ymd 2026 1 26), calculationMethodIncluded := some true,
        communicatedProRataPct := some 45
      } = .value ⟨some 45, some .priorYearDefinitive, true, true, some (ymd 2026 1 26), .compliantNoticeSubmitted⟩) ∧
    (evalArt300ProvisionalAndNotice {
        year := 2026, taxpayerRegisteredArt316 := true, stage := .annualContinuingArt300_9,
        filingPeriod := .monthly, priorYearDefinitivePct := some 45,
        noticeSubmittedDay := some (ymd 2026 1 26), calculationMethodIncluded := some true,
        communicatedProRataPct := none
      } = .value ⟨some 45, some .priorYearDefinitive, true, true, some (ymd 2026 1 26), .timelySubmissionMissingCommunicatedRate⟩) ∧
    (evalArt300ProvisionalAndNotice {
        year := 2026, taxpayerRegisteredArt316 := true, stage := .newlyMixedMidYearArt300_10a,
        filingPeriod := .quarterly, eventMonth := some 2, estimatedPct := some 60,
        noticeSubmittedDay := some (ymd 2026 4 27), communicatedProRataPct := some 60
      } = .value ⟨some 60, some .currentYearEstimatedOps, true, false, some (ymd 2026 4 27), .compliantNoticeSubmitted⟩) ∧
    (evalArt300ProvisionalAndNotice {
        year := 2026, taxpayerRegisteredArt316 := true, stage := .newlyMixedMidYearArt300_10a,
        filingPeriod := .monthly, eventMonth := some 11, estimatedPct := some 60,
        noticeSubmittedDay := some (ymd 2026 12 22)
      } = .value ⟨some 60, some .currentYearEstimatedOps, true, false, some (ymd 2026 12 21), .lateNoticeSubmitted⟩) ∧
    (evalArt300ProvisionalAndNotice {
        year := 2026, taxpayerRegisteredArt316 := true, stage := .annualContinuingArt300_9,
        filingPeriod := .monthly, priorYearDefinitivePct := none, estimatedPct := some 80,
        mixChangedVsPriorYear := false
      } = .value ⟨none, some .priorYearDefinitive, true, true, some (ymd 2026 1 26), .missingRequiredInputs⟩) ∧
    (evalArt300ProvisionalAndNotice {
        year := 2026, taxpayerRegisteredArt316 := true, stage := .newlyRegisteredArt300_10b,
        filingPeriod := .monthly, eventMonth := some 10, estimatedPct := some 60,
        noticeSubmittedDay := some (ymd 2025 1 2)
      } = .value ⟨some 60, some .currentYearEstimatedOps, true, false, some (ymd 2026 11 25), .invalidNoticeDateBeforeEventOrYear⟩) ∧
    -- 2. Art. 300(15) HG 79(16) machine & OUG 78/2024 de minimis & HG 79(20) paid basis
    (evalArt300CapitalGoodAnnualAdjustment ⟨false, 2016, 2017, 4000000, none, 30, 50⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt300CapitalGoodAnnualAdjustment ⟨false, 2016, 2018, 4000000, none, 30, 20⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt300CapitalGoodAnnualAdjustment ⟨false, 2016, 2019, 4000000, none, 30, 25⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt300CapitalGoodAnnualAdjustment ⟨false, 2016, 2020, 4000000, none, 30, 70⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt300CapitalGoodAnnualAdjustment ⟨false, 2022, 2023, 499995, none, 100, 0⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt300CapitalGoodAnnualAdjustment ⟨false, 2022, 2024, 499995, none, 100, 0⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt300CapitalGoodAnnualAdjustment ⟨false, 2025, 2026, 4800000, some 3600000, 40, 60⟩ =
      .value ⟨.adjustmentDueLastPeriodD300, 5, some 144000, true⟩) ∧
    (evalArt300CapitalGoodAnnualAdjustment ⟨false, 2025, 2026, 4800000, some 0, 40, 60⟩ =
      .value ⟨.zeroBasisNoAdjustment, 5, some 0, false⟩) ∧
    -- 3. Art. 300(5) HG 79(15) Ex. 4 (deductibleNow = 0); first-use events of 2024 and a 2016 adjustment are before coverage
    (evalArt300MixedAndInvestment {
        mode := .mixedInvestmentFirstUseArt305, inputVatBani := 600000000,
        waiveDeductionOptOutArt300_20 := true, priorDeductedInvestmentVatBani := some 600000000,
        investmentIsImmovable := some true,
        firstUseDeductibleNumerator := some 60, firstUseDeductibleDenominator := some 100,
        art305StartYear := some 2025, art305AdjustmentYear := some 2026
      } = .value ⟨.adjustedFirstUseUnderArt305, some 0, some (-12000000), true⟩) ∧
    (evalArt300MixedAndInvestment {
        mode := .mixedInvestmentFirstUseArt305, inputVatBani := 4000000,
        priorDeductedInvestmentVatBani := some 4000000, investmentIsImmovable := some true,
        firstUseDeductibleNumerator := some 3, firstUseDeductibleDenominator := some 5,
        art305StartYear := some 2023, art305FirstUseEventDate := some ⟨2024, 4, 15⟩
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt300MixedAndInvestment {
        mode := .mixedInvestmentFirstUseArt305, inputVatBani := 4000000,
        priorDeductedInvestmentVatBani := some 4000000, investmentIsImmovable := some true,
        firstUseDeductibleNumerator := some 3, firstUseDeductibleDenominator := some 5,
        art305StartYear := some 2023, art305FirstUseEventDate := some ⟨2024, 7, 1⟩
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt300MixedAndInvestment {
        mode := .mixedInvestmentFirstUseArt305, inputVatBani := 5000000,
        priorDeductedInvestmentVatBani := some 5000000, investmentIsImmovable := some true,
        firstUseDeductibleNumerator := some 3, firstUseDeductibleDenominator := some 5,
        art305StartYear := some 2015, art305AdjustmentYear := some 2016
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt300MixedAndInvestment {
        mode := .mixedInvestmentFirstUseArt305, inputVatBani := 10000000,
        priorDeductedInvestmentVatBani := some 10000000, investmentIsImmovable := some true,
        firstUseDeductibleNumerator := some 625, firstUseDeductibleDenominator := some 1000,
        art305StartYear := some 2025, art305AdjustmentYear := some 2026
      } = .value ⟨.adjustedFirstUseUnderArt305, some 0, some (-187500), true⟩) ∧
    (evalArt300MixedAndInvestment {
        mode := .mixedUnknownProportionArt300_5, inputVatBani := 100000,
        proRataPct := some 35, knownDeductibleShareBani := some 60000
      } = .value ⟨.conflictingAllocationFacts, none, none, false⟩) ∧
    -- 4. Art. 300(12)-(14): provisional mixed investment regularizes (-10k), deferral needs no rate, cancellation blocked
    (evalArt300YearEndAndPoolRegularization {
        regime := .ordinaryAnnualArt300_12,
        lines := [{ inputVatBani := 10000000, provisionalDeductedBani := 4000000,
                    electedFullDeductionMixedInvestmentArt300_5 := false }],
        definitiveProRataPct := some 30
      } = ⟨10000000, 4000000, some 3000000, some (-1000000), some 30, .lastPeriodOfYearD300RegularizationRow, true⟩) ∧
    (evalArt300YearEndAndPoolRegularization {
        regime := .purchasesOnlyPoolArt300_10d_13,
        lines := [{ inputVatBani := 100000, provisionalDeductedBani := 40000 }],
        definitiveProRataPct := none, firstSalesYearClosed := false, vatRegistrationCancelled := false
      } = ⟨100000, 40000, none, some 0, none, .deferredUntilFirstSalesYearEndArt300_13, false⟩) ∧
    (evalArt300YearEndAndPoolRegularization {
        regime := .purchasesOnlyPoolArt300_10d_13,
        lines := [{ inputVatBani := 100000, provisionalDeductedBani := 40000 }],
        definitiveProRataPct := some 70, firstSalesYearClosed := false, vatRegistrationCancelled := true
      } = ⟨100000, 40000, none, none, none, .unresolvedCancellationBeforeFirstSalesYearArt300_13, false⟩) ∧
    -- 5. Art. 287 credit preserves Art. 300(7) exclusion (60%) & dispute (60%/32%) + equal-rounding dispute preserved!
    (evalArt300TurnoverExclusionsAndProRata {
        year := 2026,
        lines := [
          { generalChargeDay := ymd 2026 2 10, amountInclPriceSubsidyBani := 6000, allowsDeduction := true, kind := .ordinarySupply },
          { generalChargeDay := ymd 2026 2 15, amountInclPriceSubsidyBani := 4000, allowsDeduction := false, kind := .ordinarySupply },
          { generalChargeDay := ymd 2026 3 10, amountInclPriceSubsidyBani := 5000, allowsDeduction := true, kind := .usedCapitalGoodNonRealEstate },
          { generalChargeDay := ymd 2026 4 10, amountInclPriceSubsidyBani := -1000, allowsDeduction := true,
            kind := .usedCapitalGoodNonRealEstate, isArt287BaseAdjustment := true }
        ]
      } = .value ⟨.computedDefinitive, some 60, some 60, some 60, true⟩) ∧
    (evalArt300TurnoverExclusionsAndProRata {
        year := 2026,
        lines := [
          { generalChargeDay := ymd 2026 2 10, amountInclPriceSubsidyBani := 6000, allowsDeduction := true, kind := .ordinarySupply },
          { generalChargeDay := ymd 2026 2 15, amountInclPriceSubsidyBani := 4000, allowsDeduction := false, kind := .ordinarySupply },
          { generalChargeDay := ymd 2026 3 10, amountInclPriceSubsidyBani := 10000, allowsDeduction := false, kind := .usedCapitalGoodRealEstate },
          { generalChargeDay := ymd 2026 4 10, amountInclPriceSubsidyBani := -1000, allowsDeduction := false,
            kind := .usedCapitalGoodRealEstate, isArt287BaseAdjustment := true }
        ]
      } = .value ⟨.disputedNonIncidentalCapitalRealEstate300_7aVs7c, none, some 60, some 32, true⟩) ∧
    -- 6. Art. 300(1)-(2) planned-only vs actual & contradiction rejection + Art. 300(18) extends=false on defect
    (evalArt300TaxpayerStatus {
        hasActualNonTaxableActivityArt269 := true, hasActualDeductibleTaxableOps := false,
        hasPlannedDeductibleTaxableOps := true, hasActualNonDeductibleTaxableOps := false,
        hasPlannedNonDeductibleTaxableOps := true, purchaseScope := .mixedWithinTaxableUnknownProportion
      } = ⟨.mixedRegimeTaxablePerson, true, false, .proRataRequiredMixedRegime, true⟩) ∧
    (evalArt300TaxpayerStatus {
        hasActualNonTaxableActivityArt269 := true, hasActualDeductibleTaxableOps := false,
        hasPlannedDeductibleTaxableOps := true, hasActualNonDeductibleTaxableOps := false,
        hasPlannedNonDeductibleTaxableOps := false, canKeepSeparateRecords := some false,
        purchaseScope := .inseparableTaxableAndNonTaxable
      } = ⟨.fullyTaxableDeductibleOnly, false, false, .pendingActualTaxableCapacityArt300_2, false⟩) ∧
    (evalArt300TaxpayerStatus {
        hasActualNonTaxableActivityArt269 := true, hasActualDeductibleTaxableOps := false,
        hasActualNonDeductibleTaxableOps := false, purchaseScope := .taxableDeductibleOnly
      } = ⟨.nonTaxablePersonOnly, false, false, .conflictingStatusAndPurchaseScope, false⟩) ∧
    (evalArt300SpecialProRata {
        basis := .ministryImposedSectoralArt300_17b,
        decisionDeductibleTurnoverBani := some 8000, decisionTotalTurnoverBani := some 10000,
        sectorDeductibleTurnoverBani := some 2000, sectorTotalTurnoverBani := some 10000
      } = ⟨.statutoryDefectCollisionArt300_17b, none, some 80, some 20, false, false⟩) := by
  decide +kernel

/-- A pro-rata year that ends before coverage is blocked before any line is read. -/
example :
    evalArt300TurnoverExclusionsAndProRata { year := 2024, lines := [] } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

end RoFiscal.L2.Art300_Gold
