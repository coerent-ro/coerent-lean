-- ABOUTME: Kernel-verified Gold evaluators for Legea 227/2015 Article 26 (Titlul II - Provizioane, ajustari pentru depreciere si rezerve).
-- ABOUTME: Covers paragraphs (1) through (12), including FIFO Art. 26(9^1) reserves and the explicit Art. 26(1)(c) vs Art. 26(11) statutory conflict.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02

namespace RoFiscal.Articles.ProfitDeep

/-- `Art. 26(1) lit. j)` verbatim debtor bankruptcy / individual insolvency proceedings. -/
inductive DebtorProceeding where
  | ordinary
  | companyBankruptcyByCourt
  | individualInsolvencyPlan
  | individualLiquidation
  | individualSimplifiedInsolvency
deriving DecidableEq, Repr

/-- `Art. 26(9^1)` tax-facility reserve use classification (`OUG 8/2026`). -/
inductive FacilityReserveUse where
  | retainedUntilLiquidation
  | capitalIncreaseOrLossCoverage
  | distributionToShareholders
deriving DecidableEq, Repr

end RoFiscal.Articles.ProfitDeep

namespace RoFiscal.Articles.Art26

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.ProfitDeep (DebtorProceeding FacilityReserveUse)

/-! ## 1. Provenance Pinning for All 13 Active Paragraphs of Article 26 -/

private def art26_cites : List Cite := [
  { art := 2600, para :=  100, textSha := 0x9464e2597291482116029d1abb277cfc1e9e40ac4bf166c812be31dd94c94cab }, -- Art. 26(1)
  { art := 2600, para :=  200, textSha := 0x331d001d376ac6d546125085f2a4b6850d943c77c93303a6b473e4fd0288229c }, -- Art. 26(2)
  { art := 2600, para :=  300, textSha := 0xd43ec54027a9b1a5bc2397acd8083757c407feb7ab5dfe78560ed2310e88ef37 }, -- Art. 26(3)
  { art := 2600, para :=  400, textSha := 0x037b0d40e61dc922eda632f44be670bf3169f1b1834006b3ac0f438951886a57 }, -- Art. 26(4)
  { art := 2600, para :=  500, textSha := 0x1cc998a1cdb36f51974a575ca3c47340c94754f2930743ff7b23159e8bc45579 }, -- Art. 26(5)
  { art := 2600, para :=  600, textSha := 0x6feb93ce5bcf52e8a0a5ed33e53e823b91fe4c0b8937b9747289bd3ec6237570 }, -- Art. 26(6)
  { art := 2600, para :=  700, textSha := 0x6ef6b98f00bfd12ec0d29d607b12e4d6fe199339a4b3d9ba170f911112a2f1da }, -- Art. 26(7)
  { art := 2600, para :=  800, textSha := 0xae1362bc41fcf70793d85a8814b5cb7db39d788073d3149f9e72cdb1e1e267a2 }, -- Art. 26(8)
  { art := 2600, para :=  900, textSha := 0x033f7390e78a4943a1dd54501d42a4a4e430e86453001b868a90fbd903e4d0dc }, -- Art. 26(9)
  { art := 2600, para :=  901, textSha := 0x3d460b1e9449996e78f619fb9978b58a613c4e8a1c6a8740e93afcbaa2911c92 }, -- Art. 26(9^1)
  { art := 2600, para := 1000, textSha := 0x7010a44e63129f72862056022e471b707219b8d58d4f9dab080b7ec81c3d0329 }, -- Art. 26(10)
  { art := 2600, para := 1100, textSha := 0x97f7a4cc691551453827471891b51c63743ee114effc7efd3428c9d1f834ff55 }, -- Art. 26(11)
  { art := 2600, para := 1200, textSha := 0xc28d7ebacd297175f3c25c77aba3514640e1316a47484c43275f76ff46aed60d }  -- Art. 26(12)
]

private def citeMatchesT02 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T02.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem art26_cites_fresh :
    art26_cites.all citeMatchesT02 = true := by
  decide +kernel

/-! ## 1b. Core Art. 26 Legal Reserve, Receivable Impairment & Art. 26(9^1) Lockup -/

private theorem clampNonneg_of_nonneg (a : Rat) (ha : 0 ≤ a) : RatUtil.clampNonneg a = a := by
  simp [RatUtil.clampNonneg, ha]

structure LegalReserveFacts where
  accountingProfit : Rat
  citExpense : Rat
  bookedAddition : Rat
  openingReserve : Rat
  subscribedPaidInCapital : Rat
deriving DecidableEq, Repr

structure LegalReserveResult where
  annual5PctCap : Rat
  capital20PctCeiling : Rat
  headroom : Rat
  deductible : Rat
  nonDeductibleBooked : Rat
  newDeductibleBalance : Rat
deriving DecidableEq, Repr

/-- `Art. 26(1) lit. a)` legal reserve deduction capped by actual `bookedAddition`,
    `5%` of gross profit (`profit + cit`), and `20%` (`1/5`) paid-in capital headroom. -/
def evalLegalReserve (inp : LegalReserveFacts) : LegalReserveResult :=
  let annCap := (5 / 100 : Rat) * RatUtil.clampNonneg (inp.accountingProfit + inp.citExpense)
  let ceil := (20 / 100 : Rat) * RatUtil.clampNonneg inp.subscribedPaidInCapital
  let openBal := RatUtil.clampNonneg inp.openingReserve
  let room := RatUtil.clampNonneg (ceil - openBal)
  let booked := RatUtil.clampNonneg inp.bookedAddition
  let ded := RatUtil.minRat booked (RatUtil.minRat annCap room)
  { annual5PctCap := annCap
    capital20PctCeiling := ceil
    headroom := room
    deductible := ded
    nonDeductibleBooked := booked - ded
    newDeductibleBalance := openBal + ded }

theorem legalReserve_conservation_and_bounds (inp : LegalReserveFacts)
    (hOpenLeCeil : RatUtil.clampNonneg inp.openingReserve ≤ (20 / 100 : Rat) * RatUtil.clampNonneg inp.subscribedPaidInCapital) :
    let r := evalLegalReserve inp
    r.deductible + r.nonDeductibleBooked = RatUtil.clampNonneg inp.bookedAddition ∧
    r.deductible ≤ r.annual5PctCap ∧
    r.newDeductibleBalance ≤ r.capital20PctCeiling := by
  dsimp only [evalLegalReserve] at hOpenLeCeil ⊢
  refine ⟨by grind, Rat.le_trans (RatUtil.minRat_le_right _ _) (RatUtil.minRat_le_left _ _), ?_⟩
  rw [Rat.add_comm, Rat.add_le_iff_le_sub, clampNonneg_of_nonneg _ (RatUtil.sub_nonneg_of_le hOpenLeCeil)]
  exact Rat.le_trans (RatUtil.minRat_le_right _ _) (RatUtil.minRat_le_right _ _)

structure ReceivableImpairmentFacts where
  receivableGrossInclVat : Rat
  recordedAdjustment : Rat
  isClientReceivable : Bool
  registeredDay : Day
  daysOverdue : Nat
  isGuaranteedByThirdParty : Bool
  isAffiliatedDebtor : Bool
  proceeding : DebtorProceeding
deriving DecidableEq, Repr

/-- `Art. 26(1) lit. c), j), (11), (12)` receivable impairment deductibility evaluator. -/
def evalReceivableImpairment (inp : ReceivableImpairmentFacts) : Verdict Rat :=
  if inp.isGuaranteedByThirdParty || inp.isAffiliatedDebtor then
    .value 0
  else
    let base := RatUtil.minRat (RatUtil.clampNonneg inp.recordedAdjustment) (RatUtil.clampNonneg inp.receivableGrossInclVat)
    if inp.proceeding != .ordinary then
      if !inp.isClientReceivable && inp.registeredDay < ymd 2016 1 1 then
        .value 0
      else
        .value base
    else if !inp.isClientReceivable then
      if inp.daysOverdue ≤ 270 || inp.registeredDay < ymd 2016 1 1 then
        .value 0
      else
        .blocked (.conflict 2601 2611)
    else if inp.registeredDay < ymd 2024 1 1 then
      .blocked (.missing [.historicalText 2600 1200])
    else if 270 < inp.daysOverdue then
      .value ((30 / 100 : Rat) * base)
    else
      .value 0

theorem receivable_guaranteed_or_affiliated_zero (inp : ReceivableImpairmentFacts)
    (h : inp.isGuaranteedByThirdParty = true ∨ inp.isAffiliatedDebtor = true) :
    evalReceivableImpairment inp = .value 0 := by
  unfold evalReceivableImpairment
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

/-- `Art. 26(9^1)` (reinvested-profit `Art. 22(5)` reserve 5-year lockup). -/
def evalArt26s9s1Lockup (amount : Rat) (yearsHeldAfterConstitution : Nat) (useKind : FacilityReserveUse) : Rat :=
  let a := RatUtil.clampNonneg amount
  match useKind with
  | .retainedUntilLiquidation => 0
  | .capitalIncreaseOrLossCoverage => if yearsHeldAfterConstitution < 5 then a else 0
  | .distributionToShareholders => if yearsHeldAfterConstitution < 5 then a else (50 / 100 : Rat) * a

/-! ## 2. Legal Reserve Constitution, Patrimony & Capital Reduction Recapture (`Art. 26(1)(a)` & `Art. 26(8)`) -/

inductive LegalReserveBaseKind where
  | subscribedPaidInCapital
  | patrimony
deriving DecidableEq, Repr

inductive CapitalReductionException where
  | none
  | statutoryReorganizationExcessOverOneFifth
  | utilitySupplierDebtConversionShareLoss
  | unknown
deriving DecidableEq, Repr

inductive LegalReserveStatus where
  | calculatedNoRecapture
  | calculatedWithCapitalReductionRecapture
  | calculatedRecaptureExemptByException
  | requiresPriorExcessReconciliation
  | invalidReserveOrUseAmount
  | needsEvidence
deriving DecidableEq, Repr

structure LegalReserveAndReductionFacts where
  baseKind : LegalReserveBaseKind
  accountingProfitLei : Rat
  citExpenseLei : Rat
  bookedAdditionOrIncreaseLei : Rat
  openingDeductedReserveLei : Rat
  openingTotalLegalReserveLei : Option Rat
  priorYtdDeductedAdditionLei : Rat
  priorCapitalOrPatrimonyLei : Rat
  currentCapitalOrPatrimonyLei : Rat
  priorExcessFromLawfulReorganization : Option Bool
  reductionException : CapitalReductionException
  exceptionCoveredLossAmountLei : Option Rat
  utilityReserveUsedForShareLossLei : Option Rat
deriving DecidableEq, Repr

structure LegalReserveAndReductionResult where
  status : LegalReserveStatus
  annual5PctCapLei : Rat
  current20PctCeilingLei : Rat
  deductibleAdditionLei : Option Rat
  nonDeductibleAdditionLei : Option Rat
  recapturedRevenueLikeLei : Option Rat
  exemptUtilityConsumedReserveLei : Option Rat
  closingDeductedReserveLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 26(1) lit. a)`, `Art. 26(8)`, `Art. 26(10)`, and `HG 1/2016 Titlul II pct. 19(1)`:
    - Under `Art. 26(1) lit. a)`, caps the legal reserve addition against BOTH the cumulative 5%
      annual profit cap (less `priorYtdDeductedAdditionLei`) AND remaining room under 20% of
      capital/patrimony measured against `openingTotalLegalReserveLei` (never conflating total
      legal reserve with previously deducted reserve).
    - Under `Art. 26(8)`, isolates ONLY the newly attributable ceiling loss on capital reduction:
      pre-existing excess from a lawful reorganization is preserved, while an unsupported prior
      excess (`priorExcessFromLawfulReorganization = some false`) triggers `.requiresPriorExcessReconciliation`.
    - For utility-supplier debt-conversion share losses, tracks actual reserve consumed
      (`utilityReserveUsedForShareLossLei`) separately from the verified share-loss limit
      (`exceptionCoveredLossAmountLei`), removing BOTH consumed exempt reserve and recaptured
      amounts from `closingDeductedReserveLei` so exempt reserve use is never taxed on a later cut. -/
def evalArt26LegalReserveAndCapitalReduction (f : LegalReserveAndReductionFacts) :
    LegalReserveAndReductionResult :=
  let annCap := (5 / 100 : Rat) * RatUtil.clampNonneg (f.accountingProfitLei + f.citExpenseLei)
  let priorCap := RatUtil.clampNonneg f.priorCapitalOrPatrimonyLei
  let currCap := RatUtil.clampNonneg f.currentCapitalOrPatrimonyLei
  let priorCeil := (20 / 100 : Rat) * priorCap
  let currCeil := (20 / 100 : Rat) * currCap
  let openBal := RatUtil.clampNonneg f.openingDeductedReserveLei
  let booked := RatUtil.clampNonneg f.bookedAdditionOrIncreaseLei
  let priorYtd := RatUtil.clampNonneg f.priorYtdDeductedAdditionLei
  let totalValid : Bool :=
    match f.openingTotalLegalReserveLei with
    | none => true
    | some tot => decide (openBal ≤ tot)
  if !totalValid then
    ⟨.invalidReserveOrUseAmount, annCap, currCeil, none, none, none, none, none, []⟩
  else
    let capitalReduced := decide (currCap < priorCap)
    let totalExcessOverNewCeil := RatUtil.clampNonneg (openBal - currCeil)
    let hasCapCutExcess := capitalReduced && decide (0 < totalExcessOverNewCeil)
    -- Helper: applies Art. 26(8) + HG pct. 19(1) utility share-loss consumption consistently
    -- independently of whether a positive ceiling excess also exists!
    -- Any bookedAdditionOrIncreaseLei represents subsequent replenishment after actual use;
    -- if consumption brings the remaining reserve below currCeil, room is tested against the
    -- remaining total reserve (totalOpen - usedAmt) and remaining annual 5% cap on BOTH sides
    -- of the ceiling.
    let applyUtilityConsumption (attrExcess : Rat) (capCutMode : Bool) : LegalReserveAndReductionResult :=
      match f.exceptionCoveredLossAmountLei, f.utilityReserveUsedForShareLossLei with
      | some lossAmt, some usedAmt =>
          if lossAmt < 0 ∨ usedAmt < 0 ∨ openBal < usedAmt then
            ⟨.invalidReserveOrUseAmount, annCap, currCeil, none, none, none, none, none, []⟩
          else
            let eligibleExemptUse := RatUtil.minRat usedAmt lossAmt
            let unexemptDirectUse := usedAmt - eligibleExemptUse
            let afterUse := openBal - usedAmt
            let capCutRecapture :=
              if capCutMode then
                RatUtil.minRat (RatUtil.clampNonneg (afterUse - currCeil)) (RatUtil.clampNonneg (attrExcess - usedAmt))
              else 0
            let taxableRecapture := unexemptDirectUse + capCutRecapture
            let balAfterReduction := afterUse - capCutRecapture
            if booked == 0 || currCeil ≤ afterUse then
              let st :=
                if 0 < taxableRecapture then .calculatedWithCapitalReductionRecapture
                else if 0 < eligibleExemptUse then .calculatedRecaptureExemptByException
                else .calculatedNoRecapture
              ⟨st, annCap, currCeil, some 0, some booked, some taxableRecapture,
                some eligibleExemptUse, some balAfterReduction, []⟩
            else
              match f.openingTotalLegalReserveLei with
              | none =>
                  ⟨.needsEvidence, annCap, currCeil, none, none, none, none, none,
                    [.inputFact "f_opening_total_legal_reserve_lei" []]⟩
              | some totalOpen =>
                  let remAnnCap := RatUtil.clampNonneg (annCap - priorYtd)
                  let room := RatUtil.clampNonneg (currCeil - RatUtil.clampNonneg (totalOpen - usedAmt))
                  let ded := RatUtil.minRat booked (RatUtil.minRat remAnnCap room)
                  let st :=
                    if 0 < taxableRecapture then .calculatedWithCapitalReductionRecapture
                    else if 0 < eligibleExemptUse then .calculatedRecaptureExemptByException
                    else .calculatedNoRecapture
                  ⟨st, annCap, currCeil, some ded, some (booked - ded), some taxableRecapture,
                    some eligibleExemptUse, some (balAfterReduction + ded), []⟩
      | _, _ =>
          let missing : List FactKey :=
            (if f.exceptionCoveredLossAmountLei.isNone then [.inputFact "f_exception_covered_loss_amount_lei" []] else []) ++
            (if f.utilityReserveUsedForShareLossLei.isNone then [.inputFact "f_utility_reserve_used_for_share_loss_lei" []] else [])
          ⟨.needsEvidence, annCap, currCeil, none, none, none, none, none, missing⟩
    if hasCapCutExcess then
      if priorCeil < openBal then
        match f.priorExcessFromLawfulReorganization with
        | none =>
            ⟨.needsEvidence, annCap, currCeil, none, none, none, none, none,
              [.inputFact "f_prior_excess_from_lawful_reorganization" []]⟩
        | some false =>
            ⟨.requiresPriorExcessReconciliation, annCap, currCeil, none, none, none, none, none, []⟩
        | some true =>
            let attrExcess := RatUtil.clampNonneg (priorCeil - currCeil)
            if attrExcess == 0 then
              if f.reductionException == .utilitySupplierDebtConversionShareLoss then
                applyUtilityConsumption 0 false
              else
                ⟨.calculatedNoRecapture, annCap, currCeil, some 0, some booked, some 0, some 0, some openBal, []⟩
            else
              match f.reductionException with
              | .unknown =>
                  ⟨.needsEvidence, annCap, currCeil, none, none, none, none, none,
                    [.inputFact "f_reduction_exception" []]⟩
              | .none =>
                  ⟨.calculatedWithCapitalReductionRecapture, annCap, currCeil,
                    some 0, some booked, some attrExcess, some 0, some (openBal - attrExcess), []⟩
              | .statutoryReorganizationExcessOverOneFifth =>
                  ⟨.calculatedRecaptureExemptByException, annCap, currCeil,
                    some 0, some booked, some 0, some 0, some openBal, []⟩
              | .utilitySupplierDebtConversionShareLoss =>
                  applyUtilityConsumption attrExcess true
      else
        let attrExcess := totalExcessOverNewCeil
        match f.reductionException with
        | .unknown =>
            ⟨.needsEvidence, annCap, currCeil, none, none, none, none, none,
              [.inputFact "f_reduction_exception" []]⟩
        | .none =>
            ⟨.calculatedWithCapitalReductionRecapture, annCap, currCeil,
              some 0, some booked, some attrExcess, some 0, some (openBal - attrExcess), []⟩
        | .statutoryReorganizationExcessOverOneFifth =>
            ⟨.calculatedRecaptureExemptByException, annCap, currCeil,
              some 0, some booked, some 0, some 0, some openBal, []⟩
        | .utilitySupplierDebtConversionShareLoss =>
            applyUtilityConsumption attrExcess true
    else if f.reductionException == .utilitySupplierDebtConversionShareLoss then
      applyUtilityConsumption 0 false
    else if booked == 0 then
      ⟨.calculatedNoRecapture, annCap, currCeil, some 0, some 0, some 0, some 0, some openBal, []⟩
    else
      match f.openingTotalLegalReserveLei with
      | none =>
          ⟨.needsEvidence, annCap, currCeil, none, none, none, none, none,
            [.inputFact "f_opening_total_legal_reserve_lei" []]⟩
      | some totalOpen =>
          let remAnnCap := RatUtil.clampNonneg (annCap - priorYtd)
          let room := RatUtil.clampNonneg (currCeil - totalOpen)
          let ded := RatUtil.minRat booked (RatUtil.minRat remAnnCap room)
          ⟨.calculatedNoRecapture, annCap, currCeil,
            some ded, some (booked - ded), some 0, some 0, some (openBal + ded), []⟩

theorem legal_reserve_reorganization_exception_zero_recapture (f : LegalReserveAndReductionFacts)
    (hEx : f.reductionException = .statutoryReorganizationExcessOverOneFifth)
    (hTot : ∀ t, f.openingTotalLegalReserveLei = some t → RatUtil.clampNonneg f.openingDeductedReserveLei ≤ t)
    (hLayer : f.priorExcessFromLawfulReorganization = some true ∨
      RatUtil.clampNonneg f.openingDeductedReserveLei ≤ (20 / 100 : Rat) * RatUtil.clampNonneg f.priorCapitalOrPatrimonyLei)
    (hBookedOrTot : RatUtil.clampNonneg f.bookedAdditionOrIncreaseLei = 0 ∨ f.openingTotalLegalReserveLei ≠ none) :
    (evalArt26LegalReserveAndCapitalReduction f).recapturedRevenueLikeLei = some 0 := by
  unfold evalArt26LegalReserveAndCapitalReduction
  dsimp only
  have htv : (match f.openingTotalLegalReserveLei with
      | none => true
      | some tot => decide (RatUtil.clampNonneg f.openingDeductedReserveLei ≤ tot)) = true := by
    cases ht : f.openingTotalLegalReserveLei with
    | none => rfl
    | some t => simp [hTot t ht]
  simp only [htv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · rename_i hlt
      rcases hLayer with htrue | hle
      · simp [htrue, hEx]
        split <;> rfl
      · exact absurd hlt (Rat.not_lt.mpr hle)
    · simp [hEx]
  · simp only [hEx, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    split
    · rfl
    · rename_i hne0
      cases ht : f.openingTotalLegalReserveLei with
      | none =>
          rcases hBookedOrTot with hb0 | htn
          · simp [hb0] at hne0
          · exact absurd ht htn
      | some t => rfl

/-! ## 3. Performance Warranty Provisions (`Art. 26(1) lit. b)` & `HG pct. 19(2)`) -/

inductive WarrantyProvisionStatus where
  | calculated
  | nonDeductibleConditionsNotMet
  | invalidParticipationShare
  | needsEvidence
deriving DecidableEq, Repr

structure WarrantyProvisionFacts where
  deliveredOrPerformedInCurrentPeriod : Option Bool
  warrantyGrantedForSubsequentPeriods : Option Bool
  fullRevenueBookedAndConfirmed : Option Bool
  isConstructionOrWorksContract : Bool
  worksStatementsConfirmedByBeneficiary : Option Bool
  isComplexExport : Bool
  hasComplexExportDocumentation : Option Bool
  complexExportParticipationShare : Option Rate
  invoicedPeriodValueLei : Rat
  contractOrTariffRate : Rate
  bookedProvisionLei : Rat
deriving DecidableEq

structure WarrantyProvisionResult where
  decision : WarrantyProvisionStatus
  statutoryLimitLei : Option Rat
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 26(1) lit. b)` and `HG 1/2016 Titlul II pct. 19(2)`: quarterly/annual deduction of
    customer performance warranty provisions for goods delivered, works executed, or services
    rendered during the current period with warranty in subsequent periods. Beneficiary-confirmed
    work statements are required ONLY for construction/works contracts, and distinct complex-export
    documentation is required for complex exports. -/
def evalArt26PerformanceWarrantyProvision (f : WarrantyProvisionFacts) :
    WarrantyProvisionResult :=
  let booked := RatUtil.clampNonneg f.bookedProvisionLei
  let worksOk : Option Bool :=
    if f.isConstructionOrWorksContract then f.worksStatementsConfirmedByBeneficiary else some true
  let exportDocsOk : Option Bool :=
    if f.isComplexExport then f.hasComplexExportDocumentation else some true
  if f.deliveredOrPerformedInCurrentPeriod == some false ||
     f.warrantyGrantedForSubsequentPeriods == some false ||
     f.fullRevenueBookedAndConfirmed == some false ||
     worksOk == some false ||
     exportDocsOk == some false then
    ⟨.nonDeductibleConditionsNotMet, some 0, some 0, some booked, []⟩
  else if f.deliveredOrPerformedInCurrentPeriod == none ||
          f.warrantyGrantedForSubsequentPeriods == none ||
          f.fullRevenueBookedAndConfirmed == none ||
          worksOk == none ||
          exportDocsOk == none then
    let missing : List FactKey :=
      (if f.deliveredOrPerformedInCurrentPeriod.isNone then [.inputFact "f_delivered_or_performed_in_current_period" []] else []) ++
      (if f.warrantyGrantedForSubsequentPeriods.isNone then [.inputFact "f_warranty_granted_for_subsequent_periods" []] else []) ++
      (if f.fullRevenueBookedAndConfirmed.isNone then [.inputFact "f_full_revenue_booked_and_confirmed" []] else []) ++
      (if worksOk.isNone then [.inputFact "f_works_statements_confirmed_by_beneficiary" []] else []) ++
      (if exportDocsOk.isNone then [.inputFact "f_has_complex_export_documentation" []] else []) ++
      (if f.isComplexExport && f.complexExportParticipationShare.isNone then [.inputFact "f_complex_export_participation_share_pct" []] else [])
    ⟨.needsEvidence, none, none, none, missing⟩
  else
    let shareOpt : Option Rat :=
      if f.isComplexExport then
        match f.complexExportParticipationShare with
        | none => none
        | some r => some r.toRat
      else some 1
    match shareOpt with
    | none => ⟨.needsEvidence, none, none, none, [.inputFact "f_complex_export_participation_share_pct" []]⟩
    | some share =>
        if share < 0 ∨ 1 < share then
          ⟨.invalidParticipationShare, none, none, none, []⟩
        else
          let lim := RatUtil.clampNonneg f.invoicedPeriodValueLei * f.contractOrTariffRate.toRat * share
          let ded := RatUtil.minRat booked lim
          ⟨.calculated, some lim, some ded, some (booked - ded), []⟩

/-! ## 4. Receivable Impairment & Explicit `Art. 26(1)(c)` vs `Art. 26(11)` Statutory Conflict (`Art. 26(1)(c),(j),(11),(12)`) -/

inductive ReceivableImpairmentStatus where
  | deductible100PctLitJ
  | deductible30PctLitC
  | nonDeductibleDisqualified
  | nonDeductibleNotOver270Days
  | nonDeductiblePre2016NonClient
  | governedBySpecialSectorRule
  | pre2024HistoricalCohortRequired
  | statutoryConflictLitCvsPara11
  | statutoryConflictLitCvsPara11HistoricalCohort
  | needsEvidence
deriving DecidableEq, Repr

structure ReceivableImpairmentFullFacts where
  receivableGrossInclVatAndFxLei : Rat
  recordedAdjustmentLei : Rat
  coveredBySpecialLitDEFHI : Option Bool
  isClientTradeReceivable : Bool
  registeredDay : Day
  daysOverdue : Nat
  isGuaranteedByThirdParty : Option Bool
  isAffiliatedDebtor : Option Bool
  proceeding : DebtorProceeding
deriving DecidableEq, Repr

structure ReceivableImpairmentFullResult where
  status : ReceivableImpairmentStatus
  eligibleBaseLei : Rat
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  altNarrowLitCReadingLei : Option Rat
  altResidualPara11ReadingLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 26(1) lit. c), j)`, `Art. 26(11)`, `Art. 26(12)`, and `HG 1/2016 Titlul II pct. 19(3),(6)`:
    - Special-sector rules (`lit. d)-f), h), i)`) take precedence FIRST (a guaranteed IFRS bank ECL
      adjustment is referred to `lit. e)`, never disqualified under `lit. c)/(j)`!).
    - For non-sector `lit. c)/(j)` receivables, independent disqualifiers (`guaranteed` or `affiliated`)
      short-circuit to `0`.
    - Applies `100%` under `lit. j)` for bankruptcy/insolvency (`>= 2016-01-01` for non-clients).
    - Applies `30%` under `lit. c)` & `Art. 26(12)` for overdue (`> 270` days) client trade receivables
      registered `>= 2024-01-01`, and flags pre-2024 client receivables for historical cohort rules.
    - For ordinary overdue (`> 270` days) non-client receivables registered `>= 2016-01-01`:
      * `>= 2024-01-01`: `.statutoryConflictLitCvsPara11` exposing BOTH `0` and `30% * base`.
      * `2016-01-01 .. 2023-12-31`: `.statutoryConflictLitCvsPara11HistoricalCohort` (exposing `0`
        and marking historical cohort rate authority required for the residual reading). -/
def evalArt26ReceivableImpairmentFull (f : ReceivableImpairmentFullFacts) :
    ReceivableImpairmentFullResult :=
  let booked := RatUtil.clampNonneg f.recordedAdjustmentLei
  let gross := RatUtil.clampNonneg f.receivableGrossInclVatAndFxLei
  let base := RatUtil.minRat booked gross
  match f.coveredBySpecialLitDEFHI with
  | none =>
      ⟨.needsEvidence, base, none, none, none, none, [.inputFact "f_covered_by_special_lit_defhi" []]⟩
  | some true =>
      ⟨.governedBySpecialSectorRule, base, none, none, none, none, []⟩
  | some false =>
      if f.isGuaranteedByThirdParty == some true || f.isAffiliatedDebtor == some true then
        ⟨.nonDeductibleDisqualified, base, some 0, some booked, none, none, []⟩
      else if f.isGuaranteedByThirdParty == none ||
              f.isAffiliatedDebtor == none then
        let missing : List FactKey :=
          (if f.isGuaranteedByThirdParty.isNone then [.inputFact "f_is_guaranteed_by_third_party" []] else []) ++
          (if f.isAffiliatedDebtor.isNone then [.inputFact "f_is_affiliated_debtor" []] else [])
        ⟨.needsEvidence, base, none, none, none, none, missing⟩
      else if f.proceeding != .ordinary then
        if !f.isClientTradeReceivable && f.registeredDay < ymd 2016 1 1 then
          ⟨.nonDeductiblePre2016NonClient, base, some 0, some booked, none, none, []⟩
        else
          ⟨.deductible100PctLitJ, base, some base, some (booked - base), none, none, []⟩
      else if f.daysOverdue ≤ 270 then
        ⟨.nonDeductibleNotOver270Days, base, some 0, some booked, none, none, []⟩
      else if f.isClientTradeReceivable then
        if f.registeredDay < ymd 2024 1 1 then
          ⟨.pre2024HistoricalCohortRequired, base, none, none, none, none, []⟩
        else
          let ded := (30 / 100 : Rat) * base
          ⟨.deductible30PctLitC, base, some ded, some (booked - ded), none, none, []⟩
      else
        if f.registeredDay < ymd 2016 1 1 then
          ⟨.nonDeductiblePre2016NonClient, base, some 0, some booked, none, none, []⟩
        else if f.registeredDay < ymd 2024 1 1 then
          ⟨.statutoryConflictLitCvsPara11HistoricalCohort, base, none, none, some 0, none, []⟩
        else
          ⟨.statutoryConflictLitCvsPara11, base, none, none, some 0, some ((30 / 100 : Rat) * base), []⟩

theorem receivable_full_disqualifier_beats_statutory_conflict (f : ReceivableImpairmentFullFacts)
    (hNotSector : f.coveredBySpecialLitDEFHI = some false)
    (h : f.isGuaranteedByThirdParty = some true ∨ f.isAffiliatedDebtor = some true) :
    (evalArt26ReceivableImpairmentFull f).status = .nonDeductibleDisqualified ∧
    (evalArt26ReceivableImpairmentFull f).deductibleLei = some 0 := by
  unfold evalArt26ReceivableImpairmentFull
  rcases h with h1 | h2
  · simp [hNotSector, h1]
  · simp [hNotSector, h2]

theorem receivable_full_nonclient_ordinary_post2016_is_conflict :
    let res := evalArt26ReceivableImpairmentFull {
      receivableGrossInclVatAndFxLei := 100000
      recordedAdjustmentLei := 100000
      coveredBySpecialLitDEFHI := some false
      isClientTradeReceivable := false
      registeredDay := ymd 2025 3 1
      daysOverdue := 271
      isGuaranteedByThirdParty := some false
      isAffiliatedDebtor := some false
      proceeding := .ordinary
    }
    res.status = .statutoryConflictLitCvsPara11 ∧
    res.deductibleLei = none ∧
    res.altNarrowLitCReadingLei = some 0 ∧
    res.altResidualPara11ReadingLei = some 30000 := by
  decide +kernel

/-! ## 5. Sectoral Reserves, Provisions & Fixed-Asset Impairment (`Art. 26(1) lit. d)–i), k)–n)`) -/

inductive NbfiAssetCategory where
  | loansToNonCreditInstWithRecourse
  | loansNonRecourseExcluded
  | recoverableFromNonCreditInst
  | reverseRepoNonCreditInst
  | financialLeasingNonCreditInst
  | counterpartyIsCreditInstitutionExcluded
deriving DecidableEq, Repr

inductive FixedAssetImpairmentGround where
  | pct1CalamityOrForceMajeurePost2015
  | pct2InsuredFixedAsset
  | none
  | unknown
deriving DecidableEq, Repr

inductive SectoralProvisionCase where
  | litD_paymentOrEmoneyOrStatutorySpecific
      (isEligibleEntityUnderLaw : Option Bool)
      (bookedProvisionLei : Rat)
  | litE_creditInstitutionIfrsEcl
      (isCreditInstOrRoBranch : Option Bool)
      (appliesIfrs : Option Bool)
      (isQualifyingClientInterbankOrLeasingAsset : Option Bool)
      (bookedAdjustmentLei : Rat)
  | litF_nbfiGeneralRegisterIfrsEcl
      (registeredInGeneralRegister : Option Bool)
      (appliesIfrs : Option Bool)
      (assetCategory : NbfiAssetCategory)
      (bookedAdjustmentLei : Rat)
  | litG_insurerTechnicalReserves
      (isInsurerOrReinsurer : Option Bool)
      (isEqualizationReserve : Option Bool)
      (grossTechnicalReserveLei : Rat)
      (cededReinsuranceShareLei : Rat)
  | litH_pensionAdministratorTechnicalProvisions
      (isPensionFundAdministrator : Option Bool)
      (constitutedUnderLaw : Option Bool)
      (bookedProvisionLei : Rat)
  | litI_asfFinancialMarketRiskProvisions
      (constitutedUnderAsfRegulations : Option Bool)
      (bookedProvisionLei : Rat)
  | litK_landfillClosurePostClosure
      (isLandfillOperator : Option Bool)
      (bookedProvisionLei : Rat)
      (projectApprovedTariffShareLimitLei : Option Rat)
  | litL_romanianAirlineAircraftMaintenance
      (isRomanianAirline : Option Bool)
      (aacrApprovedMaintenanceProgram : Option Bool)
      (bookedProvisionLei : Rat)
      (aacrProgramApprovedLimitLei : Option Rat)
  | litM_oilGasGeologicalDevelopmentReserves
      (authorizedByNormativeAct : Option Bool)
      (bookedReserveLei : Rat)
  | litN_depreciableFixedAssetImpairment
      (ground : FixedAssetImpairmentGround)
      (bookedImpairmentLei : Rat)
deriving DecidableEq, Repr

inductive SectoralProvisionStatus where
  | deductible
  | deductibleWithFutureIncomeRecaptureLitM
  | nonDeductibleOrExcluded
  | needsEvidence
deriving DecidableEq, Repr

structure SectoralProvisionResult where
  decision : SectoralProvisionStatus
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 26(1) lit. d)–i), k)–n)` and `HG 1/2016 Titlul II pct. 19(4),(5),(7),(8)`:
    evaluates sectoral reserves and provisions (payment/e-money, credit institution IFRS ECL,
    NBFI General Register IFRS ECL with credit-institution and non-recourse exclusions,
    insurer technical reserves net of reinsurance excluding equalization reserve, pension
    administrators, ASF risk provisions, landfill closure, airline AACR maintenance,
    oil/gas/geological development reserves, and depreciable fixed asset impairment). -/
def evalArt26SectoralAndAssetImpairment (c : SectoralProvisionCase) : SectoralProvisionResult :=
  match c with
  | .litD_paymentOrEmoneyOrStatutorySpecific eligOpt booked =>
      let raw := RatUtil.clampNonneg booked
      match eligOpt with
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_d_payment_or_emoney_or_statutory_specific_is_eligible_entity_under_law" []]⟩
      | some false => ⟨.nonDeductibleOrExcluded, some 0, some raw, []⟩
      | some true => ⟨.deductible, some raw, some 0, []⟩
  | .litE_creditInstitutionIfrsEcl instOpt ifrsOpt assetOpt booked =>
      let raw := RatUtil.clampNonneg booked
      if instOpt == some false || ifrsOpt == some false || assetOpt == some false then
        ⟨.nonDeductibleOrExcluded, some 0, some raw, []⟩
      else if instOpt == some true && ifrsOpt == some true && assetOpt == some true then
        ⟨.deductible, some raw, some 0, []⟩
      else
        let missing : List FactKey :=
          (if instOpt.isNone then [.inputFact "c_lit_e_credit_institution_ifrs_ecl_is_credit_inst_or_ro_branch" []] else []) ++
          (if ifrsOpt.isNone then [.inputFact "c_lit_e_credit_institution_ifrs_ecl_applies_ifrs" []] else []) ++
          (if assetOpt.isNone then [.inputFact "c_lit_e_credit_institution_ifrs_ecl_is_qualifying_client_interbank_or_leasing_asset" []] else [])
        ⟨.needsEvidence, none, none, missing⟩
  | .litF_nbfiGeneralRegisterIfrsEcl regOpt ifrsOpt cat booked =>
      let raw := RatUtil.clampNonneg booked
      let catOk := match cat with
        | .loansToNonCreditInstWithRecourse
        | .recoverableFromNonCreditInst
        | .reverseRepoNonCreditInst
        | .financialLeasingNonCreditInst => true
        | .loansNonRecourseExcluded
        | .counterpartyIsCreditInstitutionExcluded => false
      if !catOk || regOpt == some false || ifrsOpt == some false then
        ⟨.nonDeductibleOrExcluded, some 0, some raw, []⟩
      else if regOpt == some true && ifrsOpt == some true then
        ⟨.deductible, some raw, some 0, []⟩
      else
        let missing : List FactKey :=
          (if regOpt.isNone then [.inputFact "c_lit_f_nbfi_general_register_ifrs_ecl_registered_in_general_register" []] else []) ++
          (if ifrsOpt.isNone then [.inputFact "c_lit_f_nbfi_general_register_ifrs_ecl_applies_ifrs" []] else [])
        ⟨.needsEvidence, none, none, missing⟩
  | .litG_insurerTechnicalReserves insOpt eqOpt gross ceded =>
      let g := RatUtil.clampNonneg gross
      if insOpt == some false || eqOpt == some true then
        ⟨.nonDeductibleOrExcluded, some 0, some g, []⟩
      else if insOpt == some true && eqOpt == some false then
        let netDed := RatUtil.clampNonneg (g - RatUtil.clampNonneg ceded)
        ⟨.deductible, some netDed, some (g - netDed), []⟩
      else
        let missing : List FactKey :=
          (if insOpt.isNone then [.inputFact "c_lit_g_insurer_technical_reserves_is_insurer_or_reinsurer" []] else []) ++
          (if eqOpt.isNone then [.inputFact "c_lit_g_insurer_technical_reserves_is_equalization_reserve" []] else [])
        ⟨.needsEvidence, none, none, missing⟩
  | .litH_pensionAdministratorTechnicalProvisions admOpt lawOpt booked =>
      let raw := RatUtil.clampNonneg booked
      if admOpt == some false || lawOpt == some false then
        ⟨.nonDeductibleOrExcluded, some 0, some raw, []⟩
      else if admOpt == some true && lawOpt == some true then
        ⟨.deductible, some raw, some 0, []⟩
      else
        let missing : List FactKey :=
          (if admOpt.isNone then [.inputFact "c_lit_h_pension_administrator_technical_provisions_is_pension_fund_administrator" []] else []) ++
          (if lawOpt.isNone then [.inputFact "c_lit_h_pension_administrator_technical_provisions_constituted_under_law" []] else [])
        ⟨.needsEvidence, none, none, missing⟩
  | .litI_asfFinancialMarketRiskProvisions asfOpt booked =>
      let raw := RatUtil.clampNonneg booked
      match asfOpt with
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_i_asf_financial_market_risk_provisions_constituted_under_asf_regulations" []]⟩
      | some false => ⟨.nonDeductibleOrExcluded, some 0, some raw, []⟩
      | some true => ⟨.deductible, some raw, some 0, []⟩
  | .litK_landfillClosurePostClosure opOpt booked limOpt =>
      let raw := RatUtil.clampNonneg booked
      if opOpt == some false then
        ⟨.nonDeductibleOrExcluded, some 0, some raw, []⟩
      else match opOpt, limOpt with
        | some true, some lim =>
            let ded := RatUtil.minRat raw (RatUtil.clampNonneg lim)
            ⟨.deductible, some ded, some (raw - ded), []⟩
        | _, _ =>
            let missing : List FactKey :=
              (if opOpt.isNone then [.inputFact "c_lit_k_landfill_closure_post_closure_is_landfill_operator" []] else []) ++
              (if limOpt.isNone then [.inputFact "c_lit_k_landfill_closure_post_closure_project_approved_tariff_share_limit_lei" []] else [])
            ⟨.needsEvidence, none, none, missing⟩
  | .litL_romanianAirlineAircraftMaintenance airOpt aacrOpt booked limOpt =>
      let raw := RatUtil.clampNonneg booked
      if airOpt == some false || aacrOpt == some false then
        ⟨.nonDeductibleOrExcluded, some 0, some raw, []⟩
      else match airOpt, aacrOpt, limOpt with
        | some true, some true, some lim =>
            let ded := RatUtil.minRat raw (RatUtil.clampNonneg lim)
            ⟨.deductible, some ded, some (raw - ded), []⟩
        | _, _, _ =>
            let missing : List FactKey :=
              (if airOpt.isNone then [.inputFact "c_lit_l_romanian_airline_aircraft_maintenance_is_romanian_airline" []] else []) ++
              (if aacrOpt.isNone then [.inputFact "c_lit_l_romanian_airline_aircraft_maintenance_aacr_approved_maintenance_program" []] else []) ++
              (if limOpt.isNone then [.inputFact "c_lit_l_romanian_airline_aircraft_maintenance_aacr_program_approved_limit_lei" []] else [])
            ⟨.needsEvidence, none, none, missing⟩
  | .litM_oilGasGeologicalDevelopmentReserves authOpt booked =>
      let raw := RatUtil.clampNonneg booked
      match authOpt with
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_m_oil_gas_geological_development_reserves_authorized_by_normative_act" []]⟩
      | some false => ⟨.nonDeductibleOrExcluded, some 0, some raw, []⟩
      | some true => ⟨.deductibleWithFutureIncomeRecaptureLitM, some raw, some 0, []⟩
  | .litN_depreciableFixedAssetImpairment ground booked =>
      let raw := RatUtil.clampNonneg booked
      match ground with
      | .unknown =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_n_depreciable_fixed_asset_impairment_ground" []]⟩
      | .none => ⟨.nonDeductibleOrExcluded, some 0, some raw, []⟩
      | .pct1CalamityOrForceMajeurePost2015 | .pct2InsuredFixedAsset =>
          ⟨.deductible, some raw, some 0, []⟩

/-! ## 6. Natural Resource Rehabilitation (`Art. 26(2)` 1%) & Deep-Water Offshore Petroleum (`Art. 26(3)` 10%) -/

inductive ExtractiveProvisionRegime where
  | para2_generalNaturalResources1Pct
  | para3_deepOffshoreOver100mPetroleum10Pct
  | outsideArt26Para2Or3
  | needsEvidence
deriving DecidableEq, Repr

structure ExtractiveProvisionFacts where
  authorizedInMineralOrPetroleumExploitation : Option Bool
  isPetroleumAgreementHolder : Bool
  inOffshorePerimeter : Bool
  maxWaterDepthMeters : Rat
  performsPetroleumOpsInDeepPerimeter : Option Bool
  duringExploitationPeriod : Option Bool
  eligibleSegmentOperatingProfitLei : Rat
  otherSegmentsOperatingProfitLei : Rat
  bookedProvisionLei : Rat
deriving DecidableEq, Repr

structure ExtractiveProvisionResult where
  regime : ExtractiveProvisionRegime
  applicableRatePct : Option Rat
  statutoryCapLei : Option Rat
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  unbookedMandatoryShortfallLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 26(2)` (1% on exploitation/production), `Art. 26(3)` (10% offshore > 100 m exploration/production),
    and `HG 1/2016 Titlul II pct. 20`: accepts exact fractional water depth (`100.5 m` > `100 m`)
    and signed operating results (losses yield 0 base, excluded segment losses ignored), verifies
    petroleum operations in the deep perimeter, and surfaces both the mandatory provision (`statutoryCapLei`)
    and any unbooked mandatory shortfall (`unbookedMandatoryShortfallLei`) distinct from actual booking. -/
def evalArt26NaturalResourceAndOffshoreProvision (f : ExtractiveProvisionFacts) :
    ExtractiveProvisionResult :=
  let booked := RatUtil.clampNonneg f.bookedProvisionLei
  let needsDeepCheck := f.inOffshorePerimeter && f.isPetroleumAgreementHolder && decide (100 < f.maxWaterDepthMeters)
  if f.authorizedInMineralOrPetroleumExploitation == some false ||
     f.duringExploitationPeriod == some false then
    ⟨.outsideArt26Para2Or3, some 0, some 0, some 0, some booked, some 0, []⟩
  else if f.authorizedInMineralOrPetroleumExploitation == none ||
          f.duringExploitationPeriod == none then
    let missing : List FactKey :=
      (if f.authorizedInMineralOrPetroleumExploitation.isNone then [.inputFact "f_authorized_in_mineral_or_petroleum_exploitation" []] else []) ++
      (if needsDeepCheck && f.performsPetroleumOpsInDeepPerimeter.isNone then [.inputFact "f_performs_petroleum_ops_in_deep_perimeter" []] else []) ++
      (if f.duringExploitationPeriod.isNone then [.inputFact "f_during_exploitation_period" []] else [])
    ⟨.needsEvidence, none, none, none, none, none, missing⟩
  else
    let base := RatUtil.clampNonneg f.eligibleSegmentOperatingProfitLei
    if f.inOffshorePerimeter && decide (100 < f.maxWaterDepthMeters) then
      if !f.isPetroleumAgreementHolder then
        ⟨.outsideArt26Para2Or3, some 0, some 0, some 0, some booked, some 0, []⟩
      else
        match f.performsPetroleumOpsInDeepPerimeter with
        | none =>
            ⟨.needsEvidence, none, none, none, none, none,
              [.inputFact "f_performs_petroleum_ops_in_deep_perimeter" []]⟩
        | some false => ⟨.outsideArt26Para2Or3, some 0, some 0, some 0, some booked, some 0, []⟩
        | some true =>
            let mandatory := (10 / 100 : Rat) * base
            let ded := RatUtil.minRat booked mandatory
            let shortfall := RatUtil.clampNonneg (mandatory - booked)
            ⟨.para3_deepOffshoreOver100mPetroleum10Pct, some 10, some mandatory,
              some ded, some (booked - ded), some shortfall, []⟩
    else
      let mandatory := (1 / 100 : Rat) * base
      let ded := RatUtil.minRat booked mandatory
      let shortfall := RatUtil.clampNonneg (mandatory - booked)
      ⟨.para2_generalNaturalResources1Pct, some 1, some mandatory,
        some ded, some (booked - ded), some shortfall, []⟩

theorem extractive_ignores_other_segments (f : ExtractiveProvisionFacts) (other : Rat) :
    evalArt26NaturalResourceAndOffshoreProvision { f with otherSegmentsOperatingProfitLei := other } =
      evalArt26NaturalResourceAndOffshoreProvision f := by
  rfl

/-! ## 7. ROMATSA Quarterly Air-Route Provision (`Art. 26(4)`) -/

inductive RomatsaProvisionStatus where
  | calculated
  | outsideArt26Para4NotRomatsa
  | needsEvidence
deriving DecidableEq, Repr

structure RomatsaProvisionFacts where
  isRomatsa : Option Bool
  quarterActualAirRouteRevenueLei : Rat
  quarterActualAirRouteCostLei : Rat
  bookedQuarterProvisionLei : Rat
  openingProvisionBalanceLei : Rat
  periodOperatingCostLei : Rat
  eurocontrolAnnualTariffCoverageLei : Rat
  requestedUtilizationLei : Rat
deriving DecidableEq, Repr

structure RomatsaProvisionResult where
  decision : RomatsaProvisionStatus
  maxQuarterlyProvisionLei : Option Rat
  deductibleQuarterProvisionLei : Option Rat
  permittedUtilizationLei : Option Rat
  excessUnpermittedUtilizationLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 26(4)`: computes ROMATSA's quarterly deductible air-route provision (`max(0, revenue - cost)`)
    and enforces that utilization is restricted strictly to operating costs exceeding the annual
    EUROCONTROL tariff level. -/
def evalArt26RomatsaProvision (f : RomatsaProvisionFacts) : RomatsaProvisionResult :=
  match f.isRomatsa with
  | none => ⟨.needsEvidence, none, none, none, none, [.inputFact "f_is_romatsa" []]⟩
  | some false => ⟨.outsideArt26Para4NotRomatsa, some 0, some 0, some 0, some 0, []⟩
  | some true =>
      let maxProv := RatUtil.clampNonneg (RatUtil.clampNonneg f.quarterActualAirRouteRevenueLei - RatUtil.clampNonneg f.quarterActualAirRouteCostLei)
      let dedProv := RatUtil.minRat (RatUtil.clampNonneg f.bookedQuarterProvisionLei) maxProv
      let availBal := RatUtil.clampNonneg f.openingProvisionBalanceLei + dedProv
      let costAboveEurocontrol :=
        RatUtil.clampNonneg (RatUtil.clampNonneg f.periodOperatingCostLei - RatUtil.clampNonneg f.eurocontrolAnnualTariffCoverageLei)
      let maxPermittedUse := RatUtil.minRat availBal costAboveEurocontrol
      let reqUse := RatUtil.clampNonneg f.requestedUtilizationLei
      let permittedUse := RatUtil.minRat reqUse maxPermittedUse
      ⟨.calculated, some maxProv, some dedProv, some permittedUse, some (reqUse - permittedUse), []⟩

/-! ## 8. Provision & Reserve Reduction, Cancellation & Reorganization Continuity (`Art. 26(5)` & `HG pct. 21`) -/

inductive ReversalEventReason where
  | changeOfDestination
  | distributionToParticipants
  | liquidation
  | mergerDivisionOrQualifyingBranchTransfer
  | otherReductionOrCancellation
deriving DecidableEq, Repr

inductive ReversalTaxStatus where
  | taxableInclusionRequired
  | exemptReorganizationContinuity
  | partialReorganizationContinuity
  | nonTaxableNeverDeducted
  | invalidAssumedAmount
  | invalidReorganizationEvidence
  | needsEvidence
deriving DecidableEq, Repr

structure ProvisionReversalFacts where
  reducedOrCancelledAmountLei : Rat
  previouslyDeductedPortionLei : Rat
  reason : ReversalEventReason
  transfereeAssumesUnderArt26 : Option Bool
  assumedDeductedPortionLei : Option Rat
deriving DecidableEq, Repr

structure ProvisionReversalResult where
  decision : ReversalTaxStatus
  taxableInclusionLei : Option Rat
  carriedOverExemptLayerLei : Option Rat
  nonTaxablePortionLei : Option Rat
  requiresHgPct21TransferStatement : Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 26(5)`, `Arts. 32–33`, and `HG 1/2016 Titlul II pct. 21`: single non-contradictory
    event model covering mergers, divisions, and qualifying domestic/EU business-branch transfers
    under `Art. 32(1)(d),(6)(f)`. Rejects inconsistent reorganization evidence (such as `assumed > 0`
    when `transfereeAssumesUnderArt26 = some false`, or reorganization assumption on a non-reorg
    event), supports partial assumption, and tracks HG pct. 21 transfer statement duty. -/
def evalArt26ProvisionReversalAndReorganization (f : ProvisionReversalFacts) : ProvisionReversalResult :=
  let red := RatUtil.clampNonneg f.reducedOrCancelledAmountLei
  let dedPortion := RatUtil.minRat red (RatUtil.clampNonneg f.previouslyDeductedPortionLei)
  let nonDedPortion := red - dedPortion
  let hasNonZeroAssumed : Bool :=
    match f.assumedDeductedPortionLei with
    | some x => decide (x ≠ 0)
    | none => false
  let hasOutOfRangeAssumed : Bool :=
    match f.assumedDeductedPortionLei with
    | some x => decide (x < 0 ∨ dedPortion < x)
    | none => false
  match f.reason with
  | .mergerDivisionOrQualifyingBranchTransfer =>
      if f.transfereeAssumesUnderArt26 == some false && hasNonZeroAssumed then
        ⟨.invalidAssumedAmount, none, none, none, false, []⟩
      else if hasOutOfRangeAssumed then
        ⟨.invalidAssumedAmount, none, none, none, true, []⟩
      else if dedPortion == 0 then
        ⟨.nonTaxableNeverDeducted, some 0, some 0, some red, false, []⟩
      else
        match f.transfereeAssumesUnderArt26 with
        | none =>
            ⟨.needsEvidence, none, none, none, true, [.inputFact "f_transferee_assumes_under_art26" []]⟩
        | some false =>
            ⟨.taxableInclusionRequired, some dedPortion, some 0, some nonDedPortion, false, []⟩
        | some true =>
            match f.assumedDeductedPortionLei with
            | none =>
                ⟨.needsEvidence, none, none, none, true, [.inputFact "f_assumed_deducted_portion_lei" []]⟩
            | some assumedRaw =>
                let unassumedTaxable := dedPortion - assumedRaw
                let st :=
                  if unassumedTaxable == 0 then .exemptReorganizationContinuity
                  else if assumedRaw == 0 then .taxableInclusionRequired
                  else .partialReorganizationContinuity
                ⟨st, some unassumedTaxable, some assumedRaw,
                  some (nonDedPortion + assumedRaw), decide (0 < assumedRaw), []⟩
  | .changeOfDestination
  | .distributionToParticipants
  | .liquidation
  | .otherReductionOrCancellation =>
      if f.transfereeAssumesUnderArt26 == some true || hasNonZeroAssumed then
        ⟨.invalidReorganizationEvidence, none, none, none, false, []⟩
      else if dedPortion == 0 then
        ⟨.nonTaxableNeverDeducted, some 0, some 0, some red, false, []⟩
      else
        ⟨.taxableInclusionRequired, some dedPortion, some 0, some nonDedPortion, false, []⟩

/-! ## 9. Revaluation Reserves of Fixed Assets (`Art. 26(6)`) & IFRS Intangibles (`Art. 26(7)`) -/

inductive RevaluationAssetCategory where
  | para6_tangibleFixedAssetOrLand
  | para7_ifrsIntangibleAsset
deriving DecidableEq, Repr

inductive RevaluationReserveStatus where
  | taxableConcurrently
  | nonTaxableBookOnlyRelease
  | outsideArt26Para6PreOrOn2004Jan1
  | outsideArt26Para7NotIfrs
  | exemptReorganizationArt33Or34Neutrality
  | invalidDisposalComponent
  | needsEvidence
deriving DecidableEq, Repr

structure RevaluationReserveFacts where
  assetCategory : RevaluationAssetCategory
  revaluationDay : Day
  appliesIfrs : Option Bool
  deductedViaFiscalDepreciationLei : Rat
  derecognizedOrDisposedReserveLei : Rat
  disposalEventHasDeductibleExpense : Option Bool
  deductibleUntaxedDisposalComponentLei : Option Rat
  reorganizationGlobalValueMethod : Bool
  qualifiesArt33Or34Neutrality : Option Bool
deriving DecidableEq, Repr

structure RevaluationReserveResult where
  decision : RevaluationReserveStatus
  taxableDepreciationComponentLei : Option Rat
  taxableDisposalComponentLei : Option Rat
  taxableConcurrentInclusionLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 26(6)`, `Art. 26(7)`, `Arts. 33–34`, and `HG 1/2016 Titlul II pct. 22`:
    - Separates the fiscal-depreciation component from the disposal/transfer component so
      `Art. 33/34` global-value reorganization neutrality (`HG pct. 22`) exempts ONLY the
      transferred component and NEVER erases prior taxable depreciation.
    - For BOTH `Art. 26(6)` (ordinary sale/scrap removal of fixed assets/land outside HG pct. 22
      global-value transfer) AND `Art. 26(7)` (IFRS intangibles), ties disposal inclusion strictly
      to `disposalEventHasDeductibleExpense` and the remaining untaxed deductible component
      (`deductibleUntaxedDisposalComponentLei ≤ derecognizedOrDisposedReserveLei`), so a pure
      accounting release without a deductible disposal/scrap expense NEVER triggers taxation. -/
def evalArt26RevaluationReserveTaxation (f : RevaluationReserveFacts) :
    RevaluationReserveResult :=
  let depAmt := RatUtil.clampNonneg f.deductedViaFiscalDepreciationLei
  let dispAmt := RatUtil.clampNonneg f.derecognizedOrDisposedReserveLei
  let evalOrdinaryDisposal : RevaluationReserveResult :=
    match f.deductibleUntaxedDisposalComponentLei with
    | some comp =>
        if comp < 0 ∨ dispAmt < comp then
          ⟨.invalidDisposalComponent, none, none, none, []⟩
        else if f.disposalEventHasDeductibleExpense == some false && comp ≠ 0 then
          ⟨.invalidDisposalComponent, none, none, none, []⟩
        else if dispAmt == 0 then
          let dec :=
            if f.disposalEventHasDeductibleExpense == some false && depAmt == 0 then
              .nonTaxableBookOnlyRelease
            else .taxableConcurrently
          ⟨dec, some depAmt, some 0, some depAmt, []⟩
        else
          match f.disposalEventHasDeductibleExpense with
          | none =>
              ⟨.needsEvidence, none, none, none, [.inputFact "f_disposal_event_has_deductible_expense" []]⟩
          | some false =>
              let dec := if depAmt == 0 then .nonTaxableBookOnlyRelease else .taxableConcurrently
              ⟨dec, some depAmt, some 0, some depAmt, []⟩
          | some true =>
              ⟨.taxableConcurrently, some depAmt, some comp, some (depAmt + comp), []⟩
    | none =>
        if dispAmt == 0 then
          let dec :=
            if f.disposalEventHasDeductibleExpense == some false && depAmt == 0 then
              .nonTaxableBookOnlyRelease
            else .taxableConcurrently
          ⟨dec, some depAmt, some 0, some depAmt, []⟩
        else
          match f.disposalEventHasDeductibleExpense with
          | none =>
              ⟨.needsEvidence, none, none, none, [.inputFact "f_disposal_event_has_deductible_expense" []]⟩
          | some false =>
              let dec := if depAmt == 0 then .nonTaxableBookOnlyRelease else .taxableConcurrently
              ⟨dec, some depAmt, some 0, some depAmt, []⟩
          | some true =>
              ⟨.needsEvidence, none, none, none, [.inputFact "f_deductible_untaxed_disposal_component_lei" []]⟩
  match f.assetCategory with
  | .para6_tangibleFixedAssetOrLand =>
      if f.revaluationDay ≤ ymd 2004 1 1 then
        ⟨.outsideArt26Para6PreOrOn2004Jan1, some 0, some 0, some 0, []⟩
      else if f.reorganizationGlobalValueMethod then
        match f.qualifiesArt33Or34Neutrality with
        | none =>
            ⟨.needsEvidence, none, none, none, [.inputFact "f_qualifies_art33_or34_neutrality" []]⟩
        | some true =>
            -- Neutrality exempts ONLY the transferred disposal component; prior depreciation remains taxable!
            let dec := if depAmt == 0 then .exemptReorganizationArt33Or34Neutrality else .taxableConcurrently
            ⟨dec, some depAmt, some 0, some depAmt, []⟩
        | some false =>
            match f.deductibleUntaxedDisposalComponentLei with
            | none =>
                ⟨.taxableConcurrently, some depAmt, some dispAmt, some (depAmt + dispAmt), []⟩
            | some comp =>
                if comp < 0 ∨ dispAmt < comp then
                  ⟨.invalidDisposalComponent, none, none, none, []⟩
                else
                  ⟨.taxableConcurrently, some depAmt, some comp, some (depAmt + comp), []⟩
      else
        evalOrdinaryDisposal
  | .para7_ifrsIntangibleAsset =>
      match f.appliesIfrs with
      | none => ⟨.needsEvidence, none, none, none, [.inputFact "f_applies_ifrs" []]⟩
      | some false => ⟨.outsideArt26Para7NotIfrs, some 0, some 0, some 0, []⟩
      | some true => evalOrdinaryDisposal

/-! ## 10. General Fiscal-Incentive Reserves & Banking FX Exemption (`Art. 26(9)` & `HG pct. 23`) -/

inductive GeneralIncentiveReserveAction where
  | maintainedUntilLiquidation
  | capitalIncrease
  | distribution
  | lossCoverage
  | maintainedUnchanged
deriving DecidableEq, Repr

inductive GeneralIncentiveReserveStatus where
  | taxableMisuseRevenueLike
  | exemptMaintainedUntilLiquidation
  | exemptCreditInstitutionFxReserve
  | noTaxEventMaintained
  | needsEvidence
deriving DecidableEq, Repr

structure GeneralIncentiveReserveFacts where
  reserveAmountLei : Rat
  action : GeneralIncentiveReserveAction
  isRoCreditInstOrRoBranchOfForeignBank : Option Bool
  isLawfullyConstitutedCurrencyHoldingsFxReserve : Option Bool
deriving DecidableEq, Repr

structure GeneralIncentiveReserveResult where
  decision : GeneralIncentiveReserveStatus
  taxableRevenueLikeLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 26(9)` and `HG 1/2016 Titlul II pct. 23`: taxes the used/distributed portion on prohibited
    uses (`capitalIncrease`, `distribution`, `lossCoverage`). The banking FX exemption applies ONLY
    when BOTH cumulative facts hold: (1) Romanian credit institution or Romanian branch of a foreign
    bank, AND (2) reserve lawfully constituted specifically from FX appreciation of currency holdings
    (overseas branches or FX gains on other assets do not qualify). -/
def evalArt26FiscalIncentiveReserve (f : GeneralIncentiveReserveFacts) :
    GeneralIncentiveReserveResult :=
  let amt := RatUtil.clampNonneg f.reserveAmountLei
  match f.action with
  | .maintainedUntilLiquidation => ⟨.exemptMaintainedUntilLiquidation, some 0, []⟩
  | .maintainedUnchanged => ⟨.noTaxEventMaintained, some 0, []⟩
  | .capitalIncrease | .distribution | .lossCoverage =>
      if f.isRoCreditInstOrRoBranchOfForeignBank == some false ||
         f.isLawfullyConstitutedCurrencyHoldingsFxReserve == some false then
        ⟨.taxableMisuseRevenueLike, some amt, []⟩
      else if f.isRoCreditInstOrRoBranchOfForeignBank == some true &&
              f.isLawfullyConstitutedCurrencyHoldingsFxReserve == some true then
        ⟨.exemptCreditInstitutionFxReserve, some 0, []⟩
      else
        let missing : List FactKey :=
          (if f.isRoCreditInstOrRoBranchOfForeignBank.isNone then [.inputFact "f_is_ro_credit_inst_or_ro_branch_of_foreign_bank" []] else []) ++
          (if f.isLawfullyConstitutedCurrencyHoldingsFxReserve.isNone then [.inputFact "f_is_lawfully_constituted_currency_holdings_fx_reserve" []] else [])
        ⟨.needsEvidence, none, missing⟩

/-! ## 11. Full `Art. 26(9^1)` 5-Year Lockup with Separate Registration Order & Vintage Maturity (`OUG 8/2026`) -/

inductive FiscalYearKind where
  | calendarYear
  | modifiedFiscalYear
deriving DecidableEq, Repr

structure Art26s9s1ReserveTranche where
  constitutionFiscalYearEndYear : Nat          -- Actual vintage fiscal year-end for 5-year maturity clock
  registrationDay : Day                -- Actual accounting registration date (drives transition & FIFO order!)
  registrationOrderOnDay : Option Nat  -- Optional strictly ordered sequence when multiple post-cutoff lots share a day
  balanceLei : Rat
deriving DecidableEq, Repr

inductive Art26s9s1FifoStatus where
  | calculatedFifo
  | outsideOug8CommencementPre2026
  | needsFiscalYearPeriodHistoryForArt16Change
  | ambiguousFifoTieNeedsOrderingEvidence
  | invalidTrancheDateOrFlag
  | invalidInsufficientReserveBalance
  | invalidUseBeforeConstitution
  | invalidUseBeforeRegistration
  | needsEvidence
deriving DecidableEq, Repr

structure Art26s9s1FifoFacts where
  fiscalYearType : FiscalYearKind
  modifiedFiscalYear2026CutoffDay : Option Day
  useFiscalYearEndYear : Nat
  useDay : Option Day
  useKind : FacilityReserveUse
  hasArt16IrregularFiscalYearChangeInWindow : Option Bool
  amountUsedLei : Rat
  tranches : List Art26s9s1ReserveTranche
deriving DecidableEq, Repr

structure Art26s9s1FifoResult where
  status : Art26s9s1FifoStatus
  totalAvailableBalanceLei : Rat
  consumedWithin5YearLockupLei : Option Rat
  consumedAfter5YearLockupLei : Option Rat
  taxableRevenueLikeLei : Option Rat
  nonTaxableUsedLei : Option Rat
  minPossibleTaxableLei : Option Rat
  maxPossibleTaxableLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def transitionCutoffYear (fiscalYearType : FiscalYearKind) : Nat :=
  match fiscalYearType with
  | .calendarYear => 2025
  | .modifiedFiscalYear => 2026

private def credibleYear (y : Nat) : Bool :=
  decide (2000 ≤ y ∧ y ≤ 2100)

private def credibleDay (d : Day) : Bool :=
  decide (ymd 2000 1 1 ≤ d ∧ d ≤ ymd 2100 12 31)

private def regularModFiscalYearEndDay (cutoff : Day) (fiscalYearEndYear : Nat) : Day :=
  let (cy, cm, cd) := Core.dayToYmd cutoff
  let isMonthEnd := cd == daysInMonth cy cm
  let targetDim := daysInMonth (fiscalYearEndYear : Int) cm
  let targetDay := if isMonthEnd then targetDim else min cd targetDim
  ymd (fiscalYearEndYear : Int) cm targetDay

private def regularModFiscalYearStartDay (cutoff : Day) (fiscalYearEndYear : Nat) : Day :=
  regularModFiscalYearEndDay cutoff (fiscalYearEndYear - 1) + 1

private def earliestFiscalYearStartDay (fiscalYearType : FiscalYearKind) (fiscalYearEndYear : Nat) : Day :=
  match fiscalYearType with
  | .calendarYear => ymd fiscalYearEndYear 1 1
  | .modifiedFiscalYear => ymd (fiscalYearEndYear - 1) 1 2

private def trancheStructurallyValid (fiscalYearType : FiscalYearKind) (t : Art26s9s1ReserveTranche) : Bool :=
  credibleYear t.constitutionFiscalYearEndYear &&
  credibleDay t.registrationDay &&
  decide (0 ≤ t.balanceLei) &&
  decide (earliestFiscalYearStartDay fiscalYearType t.constitutionFiscalYearEndYear ≤ t.registrationDay)

private def useDayValidForFiscalYear (fiscalYearType : FiscalYearKind) (useFiscalYearEndYear : Nat) (uDay : Day) : Bool :=
  credibleDay uDay &&
  decide (earliestFiscalYearStartDay fiscalYearType useFiscalYearEndYear ≤ uDay ∧ uDay ≤ ymd useFiscalYearEndYear 12 31)

private structure EffectiveLot where
  effDay : Day
  effSeq : Option Nat
  isTransitional : Bool
  withinLockup : Bool
  balanceLei : Rat
deriving DecidableEq, Repr

private def insertDay (d : Day) : List Day → List Day
  | [] => [d]
  | h :: rest =>
      if d == h then h :: rest
      else if d < h then d :: h :: rest
      else h :: insertDay d rest

private def uniqueSortedDays : List EffectiveLot → List Day
  | [] => []
  | l :: rest => insertDay l.effDay (uniqueSortedDays rest)

private def insertNat (n : Nat) : List Nat → List Nat
  | [] => [n]
  | h :: rest =>
      if n == h then h :: rest
      else if n < h then n :: h :: rest
      else h :: insertNat n rest

private def uniqueSortedSeqs : List EffectiveLot → List Nat
  | [] => []
  | l :: rest =>
      match l.effSeq with
      | none => uniqueSortedSeqs rest
      | some s => insertNat s (uniqueSortedSeqs rest)

private def sliceTaxFor (useKind : FacilityReserveUse) (locked unlocked : Rat) : Rat :=
  match useKind with
  | .retainedUntilLiquidation => 0
  | .capitalIncreaseOrLossCoverage => locked
  | .distributionToShareholders => locked + (50 / 100 : Rat) * unlocked

private inductive BucketConsumeStatus where
  | exact (within5 after5 tax : Rat)
  | tie (minTax maxTax : Rat)
deriving DecidableEq, Repr

/-- Exact min and max locked balance consumed by taking prefix `q` from sequenced groups `[(gL, gU), ...]`. -/
private def seqPrefixLockedBounds (q : Rat) : List (Rat × Rat) → Rat × Rat
  | [] => (0, 0)
  | (gL, gU) :: rest =>
      if q ≤ 0 then (0, 0)
      else
        let gTot := gL + gU
        if gTot ≤ q then
          let (rMinL, rMaxL) := seqPrefixLockedBounds (q - gTot) rest
          (gL + rMinL, gL + rMaxL)
        else
          (RatUtil.clampNonneg (q - gU), RatUtil.minRat q gL)

/-- Collect all piecewise-linear breakpoints of `seqPrefixLockedBounds` along sequenced groups. -/
private def seqBreakpoints (cum : Rat) : List (Rat × Rat) → List Rat
  | [] => [cum]
  | (gL, gU) :: rest =>
      cum :: (cum + gL) :: (cum + gU) :: seqBreakpoints (cum + gL + gU) rest

private def clampRat (lo hi x : Rat) : Rat :=
  if x < lo then lo else if hi < x then hi else x

/-- Exact feasible `(minLocked, maxLocked)` across ALL valid linear extensions of a single day's
    partial order `(G_1 < G_2 < ... < G_k) || U`, preserving known sequence precedence while
    keeping transitional deemed-date ties (where all `effSeq = none`) completely separate. -/
private def dayPartialOrderLockedBounds (rem : Rat) (dayLots : List EffectiveLot) : Rat × Rat :=
  let seqLots := dayLots.filter (fun l => !l.isTransitional && l.effSeq.isSome)
  let unseqLots := dayLots.filter (fun l => l.isTransitional || l.effSeq.isNone)
  let seqs := uniqueSortedSeqs seqLots
  let groups : List (Rat × Rat) :=
    seqs.map (fun s =>
      let gl := seqLots.filter (fun l => l.effSeq == some s)
      let gL := (gl.filter (fun l => l.withinLockup)).foldl (fun a l => a + l.balanceLei) 0
      let gU := (gl.filter (fun l => !l.withinLockup)).foldl (fun a l => a + l.balanceLei) 0
      (gL, gU))
  let seqTot := groups.foldl (fun a p => a + p.1 + p.2) 0
  let uL := (unseqLots.filter (fun l => l.withinLockup)).foldl (fun a l => a + l.balanceLei) 0
  let uU := (unseqLots.filter (fun l => !l.withinLockup)).foldl (fun a l => a + l.balanceLei) 0
  let uTot := uL + uU
  let qLo := RatUtil.clampNonneg (rem - uTot)
  let qHi := RatUtil.minRat rem seqTot
  let rawQs : List Rat :=
    qLo :: qHi :: (rem - uU) :: (rem - uL) :: seqBreakpoints 0 groups
  let evalQ (q : Rat) : Rat × Rat :=
    let qc := clampRat qLo qHi q
    let (sMin, sMax) := seqPrefixLockedBounds qc groups
    let remU := rem - qc
    let uMin := RatUtil.clampNonneg (remU - uU)
    let uMax := RatUtil.minRat remU uL
    (sMin + uMin, sMax + uMax)
  let init := evalQ qLo
  rawQs.foldl (fun (bestMin, bestMax) q =>
    let (lo, hi) := evalQ q
    (RatUtil.minRat bestMin lo, RatUtil.maxRat bestMax hi)) init

private def consumeDayGroups (useKind : FacilityReserveUse)
    (accW accA accT : Rat) : Rat → List (List EffectiveLot) → BucketConsumeStatus
  | rem, [] =>
      let _ := rem
      .exact accW accA accT
  | rem, dayLots :: rest =>
      if rem ≤ 0 then
        .exact accW accA accT
      else
        let dLocked := (dayLots.filter (fun l => l.withinLockup)).foldl (fun s l => s + l.balanceLei) 0
        let dUnlocked := (dayLots.filter (fun l => !l.withinLockup)).foldl (fun s l => s + l.balanceLei) 0
        let dTotal := dLocked + dUnlocked
        if dTotal ≤ rem then
          let t := sliceTaxFor useKind dLocked dUnlocked
          consumeDayGroups useKind (accW + dLocked) (accA + dUnlocked) (accT + t) (rem - dTotal) rest
        else
          let (minL, maxL) := dayPartialOrderLockedBounds rem dayLots
          if minL == maxL then
            let uAmt := rem - minL
            let t := sliceTaxFor useKind minL uAmt
            .exact (accW + minL) (accA + uAmt) (accT + t)
          else
            let minTax := accT + sliceTaxFor useKind minL (rem - minL)
            let maxTax := accT + sliceTaxFor useKind maxL (rem - maxL)
            .tie minTax maxTax

/-- Full `Art. 26(9^1)` evaluator (`OUG 8/2026 Art. 6 pct. 6 & Art. 10(2)`):
    - Separates `constitutionFiscalYearEndYear` (5-year maturity clock) from `registrationDay` and optional
      `registrationOrderOnDay` (FIFO consumption order and transition cutoff existence).
    - Validates regular modified fiscal periods (`useDay`, tranche `registrationDay`, and OUG 8/2026
      commencement) against the supplied `modifiedFiscalYear2026CutoffDay` BEFORE aggregation while retaining
      irregular `Art. 16(5^1)` history deferral.
    - Computes exact feasible bounds preserving known partial-order precedence among sequenced lots
      (collapsing to `.calculatedFifo` whenever all valid completions yield the same tax) while
      keeping statutory deemed-date transitional ties separate. -/
def evalArt26s9s1ReserveFifo (f : Art26s9s1FifoFacts) : Art26s9s1FifoResult :=
  let minCommencementYear := transitionCutoffYear f.fiscalYearType + 1
  if !credibleYear f.useFiscalYearEndYear || !f.tranches.all (trancheStructurallyValid f.fiscalYearType) then
    ⟨.invalidTrancheDateOrFlag, 0, none, none, none, none, none, none, []⟩
  else if f.useFiscalYearEndYear < minCommencementYear then
    ⟨.outsideOug8CommencementPre2026, 0, none, none, none, none, none, none, []⟩
  else
    let modCutoffInvalid : Bool :=
      match f.fiscalYearType, f.modifiedFiscalYear2026CutoffDay with
      | .modifiedFiscalYear, some d => !decide (ymd 2026 1 1 ≤ d ∧ d ≤ ymd 2026 12 31)
      | _, _ => false
    let useDayInvalid : Bool :=
      match f.useDay with
      | none => false
      | some uDay => !useDayValidForFiscalYear f.fiscalYearType f.useFiscalYearEndYear uDay
    if modCutoffInvalid || useDayInvalid || f.amountUsedLei < 0 then
      ⟨.invalidTrancheDateOrFlag, 0, none, none, none, none, none, none, []⟩
    else if !f.tranches.all (fun t => decide (t.constitutionFiscalYearEndYear ≤ f.useFiscalYearEndYear)) then
      ⟨.invalidUseBeforeConstitution, 0, none, none, none, none, none, none, []⟩
    else
      let regAfterUseCoarse : Bool :=
        match f.useDay with
        | some uDay => f.tranches.any (fun t => decide (uDay < t.registrationDay))
        | none => f.tranches.any (fun t => decide (ymd f.useFiscalYearEndYear 12 31 < t.registrationDay))
      if regAfterUseCoarse then
        ⟨.invalidUseBeforeRegistration, 0, none, none, none, none, none, none, []⟩
      else
        let regModInvalid : Bool :=
          match f.fiscalYearType, f.hasArt16IrregularFiscalYearChangeInWindow, f.modifiedFiscalYear2026CutoffDay with
          | .modifiedFiscalYear, some false, some cutoff =>
              let badUse := match f.useDay with
                | none => false
                | some uDay =>
                    !decide (regularModFiscalYearStartDay cutoff f.useFiscalYearEndYear ≤ uDay ∧
                             uDay ≤ regularModFiscalYearEndDay cutoff f.useFiscalYearEndYear)
              let badTrancheStart := f.tranches.any (fun t =>
                !decide (regularModFiscalYearStartDay cutoff t.constitutionFiscalYearEndYear ≤ t.registrationDay))
              badUse || badTrancheStart
          | _, _, _ => false
        let regAfterModUseEnd : Bool :=
          match f.fiscalYearType, f.hasArt16IrregularFiscalYearChangeInWindow, f.modifiedFiscalYear2026CutoffDay, f.useDay with
          | .modifiedFiscalYear, some false, some cutoff, none =>
              f.tranches.any (fun t => decide (regularModFiscalYearEndDay cutoff f.useFiscalYearEndYear < t.registrationDay))
          | _, _, _, _ => false
        if regModInvalid then
          ⟨.invalidTrancheDateOrFlag, 0, none, none, none, none, none, none, []⟩
        else if regAfterModUseEnd then
          ⟨.invalidUseBeforeRegistration, 0, none, none, none, none, none, none, []⟩
        else
          let totalAvail := (f.tranches.map (fun t => t.balanceLei)).sum
          let used := f.amountUsedLei
          if f.useKind == .retainedUntilLiquidation then
            ⟨.calculatedFifo, totalAvail, some 0, some 0, some 0, some 0, none, none, []⟩
          else
            let needsModCutoff : Bool :=
              f.fiscalYearType == .modifiedFiscalYear &&
              f.modifiedFiscalYear2026CutoffDay == none &&
              f.hasArt16IrregularFiscalYearChangeInWindow != some true &&
              (f.useDay.isSome ||
               f.tranches.any (fun t =>
                 let (ry, _, _) := Core.dayToYmd t.registrationDay
                 decide (ymd 2026 1 1 ≤ t.registrationDay ∧ t.registrationDay ≤ ymd 2026 12 31) ||
                 decide (ry == (t.constitutionFiscalYearEndYear - 1 : Int)) ||
                 (f.useDay == none && decide (ry == (f.useFiscalYearEndYear : Int)))))
            let useWindowStart : Day :=
              match f.fiscalYearType, f.hasArt16IrregularFiscalYearChangeInWindow, f.modifiedFiscalYear2026CutoffDay with
              | .modifiedFiscalYear, some false, some cutoff =>
                  regularModFiscalYearStartDay cutoff f.useFiscalYearEndYear
              | _, _, _ => earliestFiscalYearStartDay f.fiscalYearType f.useFiscalYearEndYear
            let needsUseDay : Bool :=
              f.useDay == none &&
              f.tranches.any (fun t => decide (useWindowStart ≤ t.registrationDay))
            if needsModCutoff || needsUseDay then
              let askUseDay : Bool :=
                needsUseDay &&
                !(f.fiscalYearType == .modifiedFiscalYear &&
                  (needsModCutoff || f.hasArt16IrregularFiscalYearChangeInWindow.isNone))
              let missing : List FactKey :=
                (if needsModCutoff then [.inputFact "f_modified_fiscal_year2026_cutoff_date" []] else []) ++
                (if askUseDay then [.inputFact "f_use_date" []] else []) ++
                (if f.hasArt16IrregularFiscalYearChangeInWindow.isNone then [.inputFact "f_has_art16_irregular_fiscal_year_change_in_window" []] else [])
              ⟨.needsEvidence, totalAvail, none, none, none, none, none, none, missing⟩
            else
              match f.hasArt16IrregularFiscalYearChangeInWindow with
              | none =>
                  ⟨.needsEvidence, totalAvail, none, none, none, none, none, none,
                    [.inputFact "f_has_art16_irregular_fiscal_year_change_in_window" []]⟩
              | some true => ⟨.needsFiscalYearPeriodHistoryForArt16Change, totalAvail, none, none, none, none, none, none, []⟩
              | some false =>
                  if totalAvail < used then
                    ⟨.invalidInsufficientReserveBalance, totalAvail, none, none, none, none, none, none, []⟩
                  else
                    let effCutoffDay : Day :=
                      match f.fiscalYearType with
                      | .calendarYear => ymd 2025 12 31
                      | .modifiedFiscalYear => f.modifiedFiscalYear2026CutoffDay.getD (ymd 2026 12 31)
                    let activeLots : List EffectiveLot :=
                      (f.tranches.filter (fun t => decide (0 < t.balanceLei))).map (fun t =>
                        let isTrans := decide (t.registrationDay ≤ effCutoffDay)
                        { effDay := if isTrans then effCutoffDay else t.registrationDay
                          effSeq := if isTrans then none else t.registrationOrderOnDay
                          isTransitional := isTrans
                          withinLockup := decide (f.useFiscalYearEndYear ≤ t.constitutionFiscalYearEndYear + 5)
                          balanceLei := t.balanceLei })
                    let days := uniqueSortedDays activeLots
                    let dayGroups := days.map (fun d => activeLots.filter (fun l => l.effDay == d))
                    match consumeDayGroups f.useKind 0 0 0 used dayGroups with
                    | .exact within5 after5 tax =>
                        ⟨.calculatedFifo, totalAvail, some within5, some after5, some tax, some (used - tax), none, none, []⟩
                    | .tie minTax maxTax =>
                        ⟨.ambiguousFifoTieNeedsOrderingEvidence, totalAvail, none, none, none, none, some minTax, some maxTax, []⟩

/-! ## 12. Increase of Existing Provision or Reserve Treated as Constitution (`Art. 26(10)`) -/

inductive ProvisionChangeClassification where
  | treatedAsConstitutionUnderArt26Para10
  | noChangeZeroAddition
  | reductionOrCancellationSubjectToPara5
deriving DecidableEq, Repr

structure ProvisionIncreaseFacts where
  openingBalanceLei : Rat
  closingBalanceLei : Rat
  applicableArt26DeductibleCapLei : Rat
deriving DecidableEq, Repr

structure ProvisionIncreaseResult where
  classification : ProvisionChangeClassification
  incrementalConstitutionLei : Rat
  deductibleIncreaseLei : Rat
  nonDeductibleIncreaseLei : Rat
deriving DecidableEq, Repr

/-- `Art. 26(10)`: increasing an existing provision or reserve is treated identically to
    constituting a provision or reserve under Article 26, capping the deductible increment by
    the applicable Art. 26 ceiling; a decrease is classified as a reduction under `Art. 26(5)`. -/
def evalArt26IncreaseEquivalence (f : ProvisionIncreaseFacts) : ProvisionIncreaseResult :=
  let openBal := RatUtil.clampNonneg f.openingBalanceLei
  let closeBal := RatUtil.clampNonneg f.closingBalanceLei
  if closeBal < openBal then
    ⟨.reductionOrCancellationSubjectToPara5, 0, 0, 0⟩
  else if closeBal == openBal then
    ⟨.noChangeZeroAddition, 0, 0, 0⟩
  else
    let inc := closeBal - openBal
    let ded := RatUtil.minRat inc (RatUtil.clampNonneg f.applicableArt26DeductibleCapLei)
    ⟨.treatedAsConstitutionUnderArt26Para10, inc, ded, inc - ded⟩

theorem increase_equivalence_conservation (f : ProvisionIncreaseFacts) :
    let r := evalArt26IncreaseEquivalence f
    r.deductibleIncreaseLei + r.nonDeductibleIncreaseLei = r.incrementalConstitutionLei := by
  unfold evalArt26IncreaseEquivalence
  dsimp only
  split
  · decide +kernel
  · split
    · decide +kernel
    · grind

/-! ## 13. Kernel-Verified Boundary & Worked-Example Theorems -/

theorem art26_worked_examples :
    -- Art. 26(8): XUOne (20k, 100k -> 80k, 1k actually used for 1k utility share loss) -> 3,000 taxed, 16,000 closing!
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 0
      citExpenseLei := 0
      bookedAdditionOrIncreaseLei := 0
      openingDeductedReserveLei := 20000
      openingTotalLegalReserveLei := none
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 80000
      priorExcessFromLawfulReorganization := none
      reductionException := .utilitySupplierDebtConversionShareLoss
      exceptionCoveredLossAmountLei := some 1000
      utilityReserveUsedForShareLossLei := some 1000
    }) = ⟨.calculatedWithCapitalReductionRecapture, 0, 16000, some 0, some 0, some 3000, some 1000, some 16000, []⟩ ∧
    -- Art. 26(8): XUNextUsed (16k carried into 80k -> 79k ordinary cut) -> ONLY 200 taxed!
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 0
      citExpenseLei := 0
      bookedAdditionOrIncreaseLei := 0
      openingDeductedReserveLei := 16000
      openingTotalLegalReserveLei := none
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 80000
      currentCapitalOrPatrimonyLei := 79000
      priorExcessFromLawfulReorganization := none
      reductionException := .none
      exceptionCoveredLossAmountLei := none
      utilityReserveUsedForShareLossLei := none
    }) = ⟨.calculatedWithCapitalReductionRecapture, 0, 15800, some 0, some 0, some 200, some 0, some 15800, []⟩ ∧
    -- Art. 26(8): unsupported prior excess (30k on 100k -> 99k, priorExcessFromLawfulReorganization = false) -> reconciliation!
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 0
      citExpenseLei := 0
      bookedAdditionOrIncreaseLei := 0
      openingDeductedReserveLei := 30000
      openingTotalLegalReserveLei := none
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 99000
      priorExcessFromLawfulReorganization := some false
      reductionException := .none
      exceptionCoveredLossAmountLei := none
      utilityReserveUsedForShareLossLei := none
    }).status = .requiresPriorExcessReconciliation ∧
    -- Art. 26(1)(a): XTotal (100k cap, 60k profit + 10k CIT, 4k booked, 16k deducted, 20k total opening) -> 0 deductible!
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 60000
      citExpenseLei := 10000
      bookedAdditionOrIncreaseLei := 4000
      openingDeductedReserveLei := 16000
      openingTotalLegalReserveLei := some 20000
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 100000
      priorExcessFromLawfulReorganization := none
      reductionException := .none
      exceptionCoveredLossAmountLei := none
      utilityReserveUsedForShareLossLei := none
    }) = ⟨.calculatedNoRecapture, 3500, 20000, some 0, some 4000, some 0, some 0, some 16000, []⟩ ∧
    -- Art. 26(1)(c),(j): XRecordNone (guaranteed=true, sector=none) -> needsEvidence with exact sector key!
    (evalArt26ReceivableImpairmentFull {
      receivableGrossInclVatAndFxLei := 12000
      recordedAdjustmentLei := 8000
      coveredBySpecialLitDEFHI := none
      isClientTradeReceivable := true
      registeredDay := ymd 2024 1 1
      daysOverdue := 271
      isGuaranteedByThirdParty := some true
      isAffiliatedDebtor := some false
      proceeding := .ordinary
    }).missingFacts = [.inputFact "f_covered_by_special_lit_defhi" []] ∧
    -- Art. 26(5): XDenied (assumption=false with assumed=2000) & XOtherYes rejected!
    (evalArt26ProvisionReversalAndReorganization ⟨10000, 3000, .mergerDivisionOrQualifyingBranchTransfer, some false, some 2000⟩).decision =
      .invalidAssumedAmount ∧
    (evalArt26ProvisionReversalAndReorganization ⟨10000, 3000, .otherReductionOrCancellation, some true, some 2000⟩).decision =
      .invalidReorganizationEvidence ∧
    -- Art. 26(6): BookOnly / XTangibleNoDed (2004-01-02, dep 0, disp 900, no deductible expense) -> 0!
    (evalArt26RevaluationReserveTaxation ⟨.para6_tangibleFixedAssetOrLand, ymd 2004 1 2, none, 0, 900, some false, none, false, none⟩) =
      ⟨.nonTaxableBookOnlyRelease, some 0, some 0, some 0, []⟩ ∧
    -- Art. 26(6): global-value neutral reorg exempts 900 disposal ONLY; prior 100 depreciation REMAINS taxable!
    (evalArt26RevaluationReserveTaxation ⟨.para6_tangibleFixedAssetOrLand, ymd 2004 1 2, none, 100, 900, none, none, true, some true⟩) =
      ⟨.taxableConcurrently, some 100, some 0, some 100, []⟩ ∧
    -- Art. 26(7): partial remaining untaxed deductible disposal component (400 of 900) + 100 dep -> 500!
    (evalArt26RevaluationReserveTaxation ⟨.para7_ifrsIntangibleAsset, ymd 2003 5 1, some true, 100, 900, some true, some 400, false, none⟩) =
      ⟨.taxableConcurrently, some 100, some 400, some 500, []⟩ ∧
    -- Art. 26(9^1): XLatePosted (2025 vintage booked 2026-03-15 per Art. 22(5)) accepted as non-transitional!
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .calendarYear
      modifiedFiscalYear2026CutoffDay := none
      useFiscalYearEndYear := 2031
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨2025, ymd 2026 3 15, none, 100⟩]
    }) = ⟨.calculatedFifo, 100, some 0, some 100, some 50, some 50, none, none, []⟩ ∧
    -- Art. 26(9^1): XSameBook (2026 & 2027 booked together on 2027-12-31, no order, 100 dist in 2032) -> tie [50..100]!
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .calendarYear
      modifiedFiscalYear2026CutoffDay := none
      useFiscalYearEndYear := 2032
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨2026, ymd 2027 12 31, none, 100⟩, ⟨2027, ymd 2027 12 31, none, 100⟩]
    }) = ⟨.ambiguousFifoTieNeedsOrderingEvidence, 200, none, none, none, none, some 50, some 100, []⟩ ∧
    -- Art. 26(9^1): XReversedMature (2027 booked FIRST seq 1, 2026 seq 2, 100 dist in 2032) -> 100!
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .calendarYear
      modifiedFiscalYear2026CutoffDay := none
      useFiscalYearEndYear := 2032
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨2026, ymd 2027 12 31, some 2, 100⟩, ⟨2027, ymd 2027 12 31, some 1, 100⟩]
    }) = ⟨.calculatedFifo, 200, some 100, some 0, some 100, some 0, none, none, []⟩ ∧
    -- Art. 26(9^1): XYearZero rejected!
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .calendarYear
      modifiedFiscalYear2026CutoffDay := none
      useFiscalYearEndYear := 2026
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨0, ymd 2025 12 31, none, 100⟩]
    }).status = .invalidTrancheDateOrFlag ∧
    -- Art. 26(8): UseAt (16k at new 20% ceiling, 1k loss, 1k consumed) -> 0 recaptured, 1,000 exempt, 15,000 closing!
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 0
      citExpenseLei := 0
      bookedAdditionOrIncreaseLei := 0
      openingDeductedReserveLei := 16000
      openingTotalLegalReserveLei := some 16000
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 80000
      priorExcessFromLawfulReorganization := none
      reductionException := .utilitySupplierDebtConversionShareLoss
      exceptionCoveredLossAmountLei := some 1000
      utilityReserveUsedForShareLossLei := some 1000
    }) = ⟨.calculatedRecaptureExemptByException, 0, 16000, some 0, some 0, some 0, some 1000, some 15000, []⟩ ∧
    -- Art. 26(8): OneBanOverdraw (16,000.01 consumed from 16,000) rejected!
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 0
      citExpenseLei := 0
      bookedAdditionOrIncreaseLei := 0
      openingDeductedReserveLei := 16000
      openingTotalLegalReserveLei := some 16000
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 80000
      priorExcessFromLawfulReorganization := none
      reductionException := .utilitySupplierDebtConversionShareLoss
      exceptionCoveredLossAmountLei := some 1000
      utilityReserveUsedForShareLossLei := some (1600001 / 100)
    }).status = .invalidReserveOrUseAmount ∧
    -- Art. 26(8): UseOverLoss (5,000 used from 20,000 with 1,000 verified loss) -> 1,000 exempt, 4,000 taxed, 15,000 closing!
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 0
      citExpenseLei := 0
      bookedAdditionOrIncreaseLei := 0
      openingDeductedReserveLei := 20000
      openingTotalLegalReserveLei := none
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 80000
      priorExcessFromLawfulReorganization := none
      reductionException := .utilitySupplierDebtConversionShareLoss
      exceptionCoveredLossAmountLei := some 1000
      utilityReserveUsedForShareLossLei := some 5000
    }) = ⟨.calculatedWithCapitalReductionRecapture, 0, 16000, some 0, some 0, some 4000, some 1000, some 15000, []⟩ ∧
    -- Art. 26(6)-(7): TZero & IZero (disposed=0 with remaining component 400) rejected!
    (evalArt26RevaluationReserveTaxation ⟨.para6_tangibleFixedAssetOrLand, ymd 2004 1 2, none, 100, 0, some true, some 400, false, none⟩).decision =
      .invalidDisposalComponent ∧
    (evalArt26RevaluationReserveTaxation ⟨.para7_ifrsIntangibleAsset, ymd 2003 5 1, some true, 100, 0, some true, some 400, false, none⟩).decision =
      .invalidDisposalComponent ∧
    -- Art. 26(9^1): ModJulyWrong, StartBefore, ModBadPosting rejected BEFORE aggregation!
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .modifiedFiscalYear
      modifiedFiscalYear2026CutoffDay := some (ymd 2026 6 30)
      useFiscalYearEndYear := 2032
      useDay := some (ymd 2032 7 1)
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 1000
      tranches := [⟨2027, ymd 2027 6 30, none, 1000⟩]
    }).status = .invalidTrancheDateOrFlag ∧
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .modifiedFiscalYear
      modifiedFiscalYear2026CutoffDay := some (ymd 2026 6 30)
      useFiscalYearEndYear := 2027
      useDay := some (ymd 2026 3 15)
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 600
      tranches := [⟨2019, ymd 2019 6 30, none, 600⟩]
    }).status = .invalidTrancheDateOrFlag ∧
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .modifiedFiscalYear
      modifiedFiscalYear2026CutoffDay := some (ymd 2026 6 30)
      useFiscalYearEndYear := 2032
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 1000
      tranches := [⟨2027, ymd 2026 2 1, none, 1000⟩]
    }).status = .invalidTrancheDateOrFlag ∧
    -- Art. 26(9^1): OrderSome & OtherSome preserve known partial order -> exact 50 and 100!
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .calendarYear
      modifiedFiscalYear2026CutoffDay := none
      useFiscalYearEndYear := 2032
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨2026, ymd 2027 12 31, some 1, 100⟩, ⟨2027, ymd 2027 12 31, some 2, 100⟩, ⟨2026, ymd 2027 12 31, none, 100⟩]
    }) = ⟨.calculatedFifo, 300, some 0, some 100, some 50, some 50, none, none, []⟩ ∧
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .calendarYear
      modifiedFiscalYear2026CutoffDay := none
      useFiscalYearEndYear := 2032
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨2027, ymd 2027 12 31, some 1, 100⟩, ⟨2026, ymd 2027 12 31, some 2, 100⟩, ⟨2027, ymd 2027 12 31, none, 100⟩]
    }) = ⟨.calculatedFifo, 300, some 100, some 0, some 100, some 0, none, none, []⟩ ∧
    -- Art. 26(1)(a) & (8): utility replenishment after use on BOTH sides of ceiling (1-ban pair RechargeAt / RechargeOver / RechargePrior / RechargeNoTotal / RechargeNoRoom)
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 60000
      citExpenseLei := 10000
      bookedAdditionOrIncreaseLei := 500
      openingDeductedReserveLei := 16000
      openingTotalLegalReserveLei := some (1600001 / 100)
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 80000
      priorExcessFromLawfulReorganization := none
      reductionException := .utilitySupplierDebtConversionShareLoss
      exceptionCoveredLossAmountLei := some 1000
      utilityReserveUsedForShareLossLei := some 1000
    }) = ⟨.calculatedRecaptureExemptByException, 3500, 16000, some 500, some 0, some 0, some 1000, some 15500, []⟩ ∧
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 60000
      citExpenseLei := 10000
      bookedAdditionOrIncreaseLei := 500
      openingDeductedReserveLei := 1600001 / 100
      openingTotalLegalReserveLei := some (1600001 / 100)
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 80000
      priorExcessFromLawfulReorganization := none
      reductionException := .utilitySupplierDebtConversionShareLoss
      exceptionCoveredLossAmountLei := some 1000
      utilityReserveUsedForShareLossLei := some 1000
    }) = ⟨.calculatedRecaptureExemptByException, 3500, 16000, some 500, some 0, some 0, some 1000, some (1550001 / 100), []⟩ ∧
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 60000
      citExpenseLei := 10000
      bookedAdditionOrIncreaseLei := 500
      openingDeductedReserveLei := 1600001 / 100
      openingTotalLegalReserveLei := some (1600001 / 100)
      priorYtdDeductedAdditionLei := 3300
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 80000
      priorExcessFromLawfulReorganization := none
      reductionException := .utilitySupplierDebtConversionShareLoss
      exceptionCoveredLossAmountLei := some 1000
      utilityReserveUsedForShareLossLei := some 1000
    }) = ⟨.calculatedRecaptureExemptByException, 3500, 16000, some 200, some 300, some 0, some 1000, some (1520001 / 100), []⟩ ∧
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 60000
      citExpenseLei := 10000
      bookedAdditionOrIncreaseLei := 500
      openingDeductedReserveLei := 1600001 / 100
      openingTotalLegalReserveLei := none
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 80000
      priorExcessFromLawfulReorganization := none
      reductionException := .utilitySupplierDebtConversionShareLoss
      exceptionCoveredLossAmountLei := some 1000
      utilityReserveUsedForShareLossLei := some 1000
    }).missingFacts = [.inputFact "f_opening_total_legal_reserve_lei" []] ∧
    (evalArt26LegalReserveAndCapitalReduction {
      baseKind := .subscribedPaidInCapital
      accountingProfitLei := 60000
      citExpenseLei := 10000
      bookedAdditionOrIncreaseLei := 500
      openingDeductedReserveLei := 17000
      openingTotalLegalReserveLei := none
      priorYtdDeductedAdditionLei := 0
      priorCapitalOrPatrimonyLei := 100000
      currentCapitalOrPatrimonyLei := 80000
      priorExcessFromLawfulReorganization := none
      reductionException := .utilitySupplierDebtConversionShareLoss
      exceptionCoveredLossAmountLei := some 1000
      utilityReserveUsedForShareLossLei := some 1000
    }) = ⟨.calculatedRecaptureExemptByException, 3500, 16000, some 0, some 500, some 0, some 1000, some 16000, []⟩ ∧
    -- Art. 26 missing-fact reporting: unknown enum sentinels and conditional FIFO cutoff/use-day
    (evalArt26SectoralAndAssetImpairment (.litN_depreciableFixedAssetImpairment .unknown 1000)).missingFacts =
      [.inputFact "c_lit_n_depreciable_fixed_asset_impairment_ground" []] ∧
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .modifiedFiscalYear
      modifiedFiscalYear2026CutoffDay := none
      useFiscalYearEndYear := 2032
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨2026, ymd 2026 3 15, none, 100⟩]
    }).missingFacts = [.inputFact "f_modified_fiscal_year2026_cutoff_date" []] ∧
    -- FY 2027 with 2026-03-15 registration: do not ask prematurely for use_date before cutoff settles the FY window
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .modifiedFiscalYear
      modifiedFiscalYear2026CutoffDay := none
      useFiscalYearEndYear := 2027
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨2026, ymd 2026 3 15, none, 100⟩]
    }).missingFacts = [.inputFact "f_modified_fiscal_year2026_cutoff_date" []] ∧
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .modifiedFiscalYear
      modifiedFiscalYear2026CutoffDay := some (ymd 2026 6 30)
      useFiscalYearEndYear := 2027
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨2026, ymd 2026 3 15, none, 100⟩]
    }) = ⟨.calculatedFifo, 100, some 100, some 0, some 100, some 0, none, none, []⟩ ∧
    (evalArt26s9s1ReserveFifo {
      fiscalYearType := .modifiedFiscalYear
      modifiedFiscalYear2026CutoffDay := some (ymd 2026 2 28)
      useFiscalYearEndYear := 2027
      useDay := none
      useKind := .distributionToShareholders
      hasArt16IrregularFiscalYearChangeInWindow := some false
      amountUsedLei := 100
      tranches := [⟨2026, ymd 2026 3 15, none, 100⟩]
    }).missingFacts = [.inputFact "f_use_date" []] ∧
    -- Art. 26(10): increasing reserve from 10k to 14k = 4k constitution, capped at 3k
    (evalArt26IncreaseEquivalence ⟨10000, 14000, 3000⟩) =
      ⟨.treatedAsConstitutionUnderArt26Para10, 4000, 3000, 1000⟩ := by
  decide +kernel

end RoFiscal.Articles.Art26
