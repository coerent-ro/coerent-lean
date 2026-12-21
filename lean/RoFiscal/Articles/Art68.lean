-- ABOUTME: Formalizes Romanian Fiscal Code Art. 68(1)-(8) deterministic rules for real-system independent activities.
-- ABOUTME: Covers regime & fiscal register checks, gross income (2)-(3), expense categories (4)-(5), exclusions (7) and form changes (7^1).

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.CF
import RoFiscal.Resolve.Resolve

namespace RoFiscal.Articles.Art68

open RoFiscal.Core

/-!
## Statutory constants & helpers
-/

/-- `Art. 133(5)`: `Art. 68(4)(e)` medical cabinet fixed-asset election applies to assets acquired from 1 Jan 2012. -/
private def art133_5_medicalCabinetStartDay : Day := ymd 2012 1 1

/-- `Art. 133(4)`: `Art. 68(4)(k)` non-depreciable asset disposal deduction applies to assets acquired from 1 Jan 2016. -/
private def art133_4_nonDepreciableStartDay : Day := ymd 2016 1 1

/-- `OUG 181/2020 Art. 20` (MO 988 / 26 Oct 2020): effective date of `Art. 68(4^2)` COVID-19 test deduction. -/
private def oug181_2020_covidTestStartDay : Day := ymd 2020 10 26

/-- `Art. 133(15^2)`: `Art. 68(7^1)` form transformation rules apply to operations carried out from 1 Jan 2021. -/
private def art133_15s2_transformationStartDay : Day := ymd 2021 1 1

/-- Exact half-rate `1 / 2` for `Art. 68(7)(k)` 50% vehicle deductibility limit. -/
private def halfRate : Rate := { num := 1, den := 2, den_pos := by decide }

/-- Exact RON bani equivalent of EUR 25,000 (`Art. 69(9)` ceiling):
    `25000 * (ron4 / 10000) * 100 = 250 * ron4` bani without rounding. -/
private def eur25kInBani (r : BnrRate) : Nat := 250 * r.ron4

/-!
## 1. `Art. 68(1)` & `Art. 68(8)` — Real-system regime eligibility and Fiscal Record Register
-/

/-- Nature of the independent activity for `Art. 68(1)` vs `Arts. 68^1, 68^3, 69` regime routing. -/
inductive Art68ActivityKind where
  | sportsContractArt68_1
  | touristAccommodationArt68_3
  | liberalProfession
  | normNomenclatureActivity
  | otherIndependentActivity
deriving DecidableEq, Repr

/-- Applicable Title IV Chapter II taxation regime under `Art. 68(1)`. -/
inductive Art68ApplicableRegime where
  | art68RealSystem
  | art68_1SportsFinalTax
  | art68_3AccommodationFlat
  | art69IncomeNorm
deriving DecidableEq, Repr

/-- Statutory reason determining why the regime applies under `Arts. 68(1), 68^1, 68^3, 69`. -/
inductive Art68RegimeReason where
  | defaultRealSystem
  | liberalProfessionArt69_1
  | mixedNormAndNonNormArt69_7
  | priorYearOver25kEurArt69_9
  | taxpayerRealSystemOption
  | sportsContractExceptionArt68_1
  | touristAccommodationExceptionArt68_3
  | eligibleIncomeNormArt69
deriving DecidableEq, Repr

/-- Statutory obligation regarding the Fiscal Record Register (`Registrul de evidenta fiscala`) and accounting. -/
inductive Art68RegisterObligation where
  | fullRegisterAndAccountingArt68_8
  | incomeSectionOnlyNoAccounting
  | noRegisterAndNoAccountingArt68_1_6
deriving DecidableEq, Repr

/-- Compliance status against `Art. 68(8)` (or `Art. 68^3(7)` / `Art. 69(8)` / `Art. 68^1(6)`). -/
inductive Art68RegisterCompliance where
  | compliant
  | missingAccountingRecords
  | missingFiscalRegister
  | incompleteRegisterSections
  | needsEvidence
  | notApplicableNoRegister
deriving DecidableEq, Repr

/-- Input facts for `Art. 68(1)` regime applicability and `Art. 68(8)` Fiscal Record Register verification.
    Distinguishes another ordinary independent activity outside the `Art. 69(2)` norm nomenclature
    (which mandates the real system under `Art. 69(7)`) from concurrent `Art. 68^3` tourist accommodation
    (which preserves the `Art. 69` regime of the norm-listed stream under `Art. 68^3(11)`). -/
structure Art68RegimeRegisterFacts where
  activityKind : Art68ActivityKind
  hasOtherOrdinaryNonNormActivity : Bool
  hasConcurrentArt68_3Accommodation : Bool
  optedIntoRealSystem : Bool
  priorYearGrossBani : Nat
  bnrAnnualAvgPriorYear : Option BnrRate
  hasAccountingRecords : Option Bool
  hasCompletedFiscalRegister : Option Bool
  registerIncludesIncome : Option Bool
  registerIncludesExpenses : Option Bool
  currentGrossIncomeBani : Option Nat
  currentDeductibleExpensesBani : Option Nat
deriving Repr

/-- Result of `Art. 68(1)` & `Art. 68(8)` regime and Fiscal Record Register evaluation. -/
structure Art68RegimeRegisterResult where
  applicableRegime : Art68ApplicableRegime
  regimeReason : Art68RegimeReason
  registerObligation : Art68RegisterObligation
  complianceStatus : Art68RegisterCompliance
  threshold25kEurBani : Option Nat
  computedNetIncomeBani : Option Int
deriving DecidableEq, Repr

private def evalRegisterCompliance
    (oblig : Art68RegisterObligation)
    (hasAcc hasReg hasInc hasExp : Option Bool) : Art68RegisterCompliance :=
  match oblig with
  | .noRegisterAndNoAccountingArt68_1_6 => .notApplicableNoRegister
  | .incomeSectionOnlyNoAccounting =>
      if hasReg == some false then .missingFiscalRegister
      else if hasInc == some false then .incompleteRegisterSections
      else if hasReg == some true && hasInc == some true then .compliant
      else .needsEvidence
  | .fullRegisterAndAccountingArt68_8 =>
      if hasAcc == some false then .missingAccountingRecords
      else if hasReg == some false then .missingFiscalRegister
      else if hasInc == some false || hasExp == some false then .incompleteRegisterSections
      else if hasAcc == some true && hasReg == some true &&
              hasInc == some true && hasExp == some true then .compliant
      else .needsEvidence

private def evalComputedNet
    (regime : Art68ApplicableRegime)
    (grossOpt deductionOpt : Option Nat) : Option Int :=
  match regime, grossOpt, deductionOpt with
  | .art68RealSystem, some g, some d => some ((g : Int) - (d : Int))
  | _, _, _ => none

/-- `Art. 68(1)` & `Art. 68(8)` (with exceptions in `Arts. 68^1, 68^3(11), 69`):
    Determines whether an independent activity falls under the Art. 68 real system (including the
    `Art. 69(1)` liberal-profession rule, `Art. 69(7)` mixed ordinary non-norm activity rule while
    preserving `Art. 68^3(11)` concurrent tourist accommodation separation, `Art. 69(9)` EUR 25,000
    prior-year gross ceiling at BNR annual average rate, and taxpayer opt-in), identifies the
    resulting Fiscal Record Register and accounting obligation, reports known breaches before
    missing evidence, and computes `gross - deductible` from supplied totals. -/
def evalArt68RegimeAndRegister (f : Art68RegimeRegisterFacts) : Verdict Art68RegimeRegisterResult :=
  let mkResult (regime : Art68ApplicableRegime) (reason : Art68RegimeReason)
      (oblig : Art68RegisterObligation) (thr : Option Nat) : Verdict Art68RegimeRegisterResult :=
    .value {
      applicableRegime := regime
      regimeReason := reason
      registerObligation := oblig
      complianceStatus := evalRegisterCompliance oblig f.hasAccountingRecords
        f.hasCompletedFiscalRegister f.registerIncludesIncome f.registerIncludesExpenses
      threshold25kEurBani := thr
      computedNetIncomeBani := evalComputedNet regime f.currentGrossIncomeBani f.currentDeductibleExpensesBani
    }
  match f.activityKind with
  | .sportsContractArt68_1 =>
      mkResult .art68_1SportsFinalTax .sportsContractExceptionArt68_1 .noRegisterAndNoAccountingArt68_1_6 none
  | .touristAccommodationArt68_3 =>
      mkResult .art68_3AccommodationFlat .touristAccommodationExceptionArt68_3 .incomeSectionOnlyNoAccounting none
  | .liberalProfession =>
      mkResult .art68RealSystem .liberalProfessionArt69_1 .fullRegisterAndAccountingArt68_8 none
  | .otherIndependentActivity =>
      mkResult .art68RealSystem .defaultRealSystem .fullRegisterAndAccountingArt68_8 none
  | .normNomenclatureActivity =>
      -- Art. 69(7) triggers only for another ordinary non-norm activity; concurrent Art. 68^3 accommodation
      -- remains on its own regime per Art. 68^3(11) without forcing the norm stream into real accounting.
      if f.hasOtherOrdinaryNonNormActivity then
        mkResult .art68RealSystem .mixedNormAndNonNormArt69_7 .fullRegisterAndAccountingArt68_8 none
      else if f.optedIntoRealSystem then
        mkResult .art68RealSystem .taxpayerRealSystemOption .fullRegisterAndAccountingArt68_8 none
      else if f.priorYearGrossBani == 0 then
        mkResult .art69IncomeNorm .eligibleIncomeNormArt69 .incomeSectionOnlyNoAccounting none
      else
        match f.bnrAnnualAvgPriorYear with
        | none => .blocked (.missing [.inputFact "f_bnr_annual_avg_prior_year" []])
        | some r =>
            let thr := eur25kInBani r
            if thr < f.priorYearGrossBani then
              mkResult .art68RealSystem .priorYearOver25kEurArt69_9 .fullRegisterAndAccountingArt68_8 (some thr)
            else
              mkResult .art69IncomeNorm .eligibleIncomeNormArt69 .incomeSectionOnlyNoAccounting (some thr)

/-!
## 2. `Art. 68(2)` & `Art. 68(3)` — Gross income inclusions (a)-(f) and exclusions (a)-(d)
-/

/-- Statutory classification of a receipt or gain under `Art. 68(2)(a)-(f)` and `Art. 68(3)(a)-(d)`. -/
inductive Art68ReceiptKind where
  | activityCashOrInKind              -- Art. 68(2)(a)
  | commercialReceivableInterest      -- Art. 68(2)(b)
  | businessAssetTransferGain         -- Art. 68(2)(c) taxable gain
  | personalAssetRemainingAtCessation -- Art. 68(2)(c) statutory exclusion
  | nonCompeteOrAbstention            -- Art. 68(2)(d)
  | businessDebtCancellation          -- Art. 68(2)(e)
  | taxiFiscalRegisterReceipt         -- Art. 68(2)(f)
  | capitalContribution               -- Art. 68(3)(a) excluded
  | bankCreditOrLoan                  -- Art. 68(3)(b) excluded
  | compensationOrDamages             -- Art. 68(3)(c) excluded
  | sponsorshipOrPatronage            -- Art. 68(3)(d) excluded if compliant with law
  | donationReceived                  -- Art. 68(3)(d) excluded
deriving DecidableEq, Repr

/-- Individual receipt or gain item evaluated under `Art. 68(2)-(3)`. -/
structure Art68ReceiptItem where
  kind : Art68ReceiptKind
  amountBani : Nat
  receivedInFiscalYear : Option Bool
  linkedToIndependentActivity : Option Bool
  compliantWithLaw : Option Bool
deriving DecidableEq, Repr

/-- Overall status of the `Art. 68(2)-(3)` gross income determination. -/
inductive Art68GrossStatus where
  | determined
  | needsEvidence
deriving DecidableEq, Repr

/-- Input list of receipt items for `Art. 68(2)` and `Art. 68(3)`. -/
structure Art68GrossIncomeFacts where
  items : List Art68ReceiptItem
deriving DecidableEq, Repr

/-- Aggregated result of `Art. 68(2)-(3)` gross income classification. -/
structure Art68GrossIncomeResult where
  status : Art68GrossStatus
  includedGrossIncomeBani : Nat
  excludedNonGrossBani : Nat
  outsideFiscalYearBani : Nat
  unresolvedItemsCount : Nat
deriving DecidableEq, Repr

private inductive ReceiptStatus where
  | included
  | excluded
  | outsideYear
  | unresolved
deriving DecidableEq

private def classifyReceipt (item : Art68ReceiptItem) : ReceiptStatus :=
  let checkYear : ReceiptStatus :=
    match item.receivedInFiscalYear with
    | some true => .included
    | some false => .outsideYear
    | none => .unresolved
  let checkActivityAndYear : ReceiptStatus :=
    match item.linkedToIndependentActivity with
    | some false => .excluded
    | none => .unresolved
    | some true => checkYear
  match item.kind with
  | .personalAssetRemainingAtCessation
  | .capitalContribution
  | .bankCreditOrLoan
  | .compensationOrDamages
  | .donationReceived => .excluded
  | .sponsorshipOrPatronage =>
      -- Lawful sponsorship/patronage is excluded under Art. 68(3)(d). Loss of the (3)(d) exclusion
      -- does not by itself establish an Art. 68(2) business receipt: require activity link & collection.
      match item.compliantWithLaw with
      | some true => .excluded
      | none => .unresolved
      | some false => checkActivityAndYear
  | .activityCashOrInKind
  | .commercialReceivableInterest
  | .businessAssetTransferGain
  | .businessDebtCancellation => checkActivityAndYear
  | .nonCompeteOrAbstention
  | .taxiFiscalRegisterReceipt => checkYear

private def foldGrossItems (acc : Nat × Nat × Nat × Nat) (item : Art68ReceiptItem) :
    Nat × Nat × Nat × Nat :=
  let (inc, exc, outYr, unres) := acc
  match classifyReceipt item with
  | .included => (inc + item.amountBani, exc, outYr, unres)
  | .excluded => (inc, exc + item.amountBani, outYr, unres)
  | .outsideYear => (inc, exc, outYr + item.amountBani, unres)
  | .unresolved => (inc, exc, outYr, unres + 1)

/-- `Art. 68(2)(a)-(f)` & `Art. 68(3)(a)-(d)`:
    Classifies each receipt or gain into taxable gross income, statutory exclusion (including
    `Art. 68(2)(c)` personal assets remaining at cessation and `Art. 68(3)(a)-(d)`), outside
    fiscal year (cash basis), or unresolved when required evidence is absent. -/
def evalArt68GrossIncome (f : Art68GrossIncomeFacts) : Art68GrossIncomeResult :=
  let (inc, exc, outYr, unres) := f.items.foldl foldGrossItems (0, 0, 0, 0)
  {
    status := if unres == 0 then .determined else .needsEvidence
    includedGrossIncomeBani := inc
    excludedNonGrossBani := exc
    outsideFiscalYearBani := outYr
    unresolvedItemsCount := unres
  }

/-!
## 3. `Art. 68(4)(c)-(k)`, `(4^1)`, `(4^2)` & `Art. 68(5)(d)-(f), (k), (m), (o)` — Category expenses
-/

/-- Qualifying insurance coverage grounds under `Art. 68(4)(f)(1)-(4)`. -/
inductive Art68InsuranceCoverage where
  | businessPatrimonyAsset    -- Art. 68(4)(f)(1)
  | bankLoanCollateralAsset   -- Art. 68(4)(f)(2)
  | rentedOrLeasedAsset       -- Art. 68(4)(f)(3)
  | professionalRiskLiability -- Art. 68(4)(f)(4)
deriving DecidableEq, Repr

/-- Component of a leasing contract under `Art. 68(5)(o)` (with `Art. 68(7)(k)` interaction). -/
inductive Art68LeasingComponent where
  | operationalLeaseRent
  | financialLeaseInterest
  | financialLeaseDepreciation
  | financialLeasePrincipal
deriving DecidableEq, Repr

/-- Category-specific facts for `Art. 68(4)(c)-(k)`, `(4^1)`, `(4^2)`, and `Art. 68(5)(d),(e),(f),(k),(m),(o)`. -/
inductive Art68CategorySpec where
  | salariesArt68_4c
  | depreciableAssetArt68_4d
  | medicalCabinetAssetArt68_4e
      (acquisitionDay : Option Day)
      (commissionedInYear : Option Bool)
      (electImmediateDeduction : Option Bool)
  | insuranceArt68_4f
      (coverage : Art68InsuranceCoverage)
      (creditUsedForAuthorizedActivity : Option Bool)
      (isMixedUseLimitedVehicle : Option Bool)
  | employeeDelegationArt68_4g (inServiceInterest : Option Bool)
  | taxpayerTravelArt68_4h (isArt68_7kVehicleCost : Option Bool)
  | ownSocialInsuranceArt68_4i
  | regulatedBusinessExpenseArt68_4j
      (forActivity : Option Bool)
      (regulatedByNormativeAct : Option Bool)
  | nonDepreciableAssetArt68_4k
      (acquisitionDay : Option Day)
      (disposedInYear : Option Bool)
  | vocationalDualEducationArt68_4s1
      (compliesWithEducationLaw : Option Bool)
      (isDepreciationExpense : Option Bool)
  | covidTestArt68_4s2
      (testDay : Option Day)
      (forTaxpayerActivity : Option Bool)
      (inEmergencyOrAlertPeriod : Option Bool)
  | shrinkagePerishablesArt68_5d (statutoryLimitBani : Option Nat)
  | mealVouchersArt68_5e
      (grantedPerLaw : Option Bool)
      (statutoryLimitBani : Option Nat)
  | holidayVouchersArt68_5f
      (grantedPerLaw : Option Bool)
      (statutoryLimitBani : Option Nat)
  | employerSocialContribArt68_5k
  | occupationalSafetyArt68_5m (compliesWithOshLaw : Option Bool)
  | leasingArt68_5o
      (component : Art68LeasingComponent)
      (isMixedUseLimitedVehicle : Option Bool)
deriving DecidableEq, Repr

/-- Outcome status for an `Art. 68(4)` / `(4^1)` / `(4^2)` / `(5)` category expense check. -/
inductive Art68ExpenseStatus where
  | fullyDeductible
  | partiallyDeductibleCapped
  | deductibleViaDepreciationArt28
  | notCommissionedInYearArt68_4e
  | deferredUntilDisposalArt68_4k
  | routeToVehicleRuleArt68_7k
  | notDeductible
  | undocumentedArt68_4a
  | wrongPaymentYearArt68_4b
  | needsEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt68CategoryExpense`. -/
structure Art68CategoryExpenseFacts where
  spec : Art68CategorySpec
  amountBani : Nat
  documented : Option Bool
  paidInYear : Option Bool
deriving DecidableEq, Repr

/-- Result of `evalArt68CategoryExpense`. -/
structure Art68CategoryExpenseResult where
  status : Art68ExpenseStatus
  deductibleBani : Option Rat
  nonDeductibleBani : Option Rat
deriving DecidableEq, Repr

private def fullResult (amt : Nat) : Art68CategoryExpenseResult :=
  { status := .fullyDeductible, deductibleBani := some (amt : Rat), nonDeductibleBani := some 0 }

private def zeroResult (st : Art68ExpenseStatus) (amt : Nat) : Art68CategoryExpenseResult :=
  { status := st, deductibleBani := some 0, nonDeductibleBani := some (amt : Rat) }

private def openResult (st : Art68ExpenseStatus) : Art68CategoryExpenseResult :=
  { status := st, deductibleBani := none, nonDeductibleBani := none }

private def cappedNatResult (amt cap : Nat) : Art68CategoryExpenseResult :=
  if amt ≤ cap then
    fullResult amt
  else
    { status := .partiallyDeductibleCapped
      deductibleBani := some (cap : Rat)
      nonDeductibleBani := some ((amt - cap : Nat) : Rat) }

private def halfVehicleResult (amt : Nat) : Art68CategoryExpenseResult :=
  let half := halfRate.exactBani (amt : Int)
  { status := .partiallyDeductibleCapped
    deductibleBani := some half
    nonDeductibleBani := some ((amt : Rat) - half) }

/-- Checks cash-basis `Art. 68(4)(b)` payment year before returning a computed result. -/
private def requirePaidInYear (paidOpt : Option Bool) (amt : Nat) (next : Art68CategoryExpenseResult) :
    Art68CategoryExpenseResult :=
  match paidOpt with
  | some false => zeroResult .wrongPaymentYearArt68_4b amt
  | none => openResult .needsEvidence
  | some true => next

/-- `Art. 68(4)(c)-(k)`, `Art. 68(4^1)`, `Art. 68(4^2)` & `Art. 68(5)(d),(e),(f),(k),(m),(o)`:
    Evaluates category-specific deductibility rules, statutory date gates (`Art. 133(4)` 2016-01-01,
    `Art. 133(5)` 2012-01-01, `OUG 181/2020 Art. 20` 2020-10-26), HG IV.7(7) mixed-vehicle insurance
    and collateral credit-purpose checks, depreciation carve-outs (`Art. 28`), statutory caps, and the
    `Art. 68(5)(o)` / `Art. 68(7)(k)` leasing interaction. -/
def evalArt68CategoryExpense (f : Art68CategoryExpenseFacts) : Art68CategoryExpenseResult :=
  match f.documented with
  | some false => zeroResult .undocumentedArt68_4a f.amountBani
  | none => openResult .needsEvidence
  | some true =>
      match f.spec with
      | .salariesArt68_4c
      | .ownSocialInsuranceArt68_4i
      | .employerSocialContribArt68_5k =>
          requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
      | .insuranceArt68_4f cov creditAuthOpt mixedVehOpt =>
          match cov with
          | .professionalRiskLiability =>
              requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
          | .bankLoanCollateralAsset =>
              -- Art. 68(4)(f)2 requires credit used for authorized activity; HG IV.7(7) caps mixed-use motor insurance at 50%.
              match creditAuthOpt with
              | some false => zeroResult .notDeductible f.amountBani
              | none => openResult .needsEvidence
              | some true =>
                  match mixedVehOpt with
                  | none => openResult .needsEvidence
                  | some false => requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
                  | some true => requirePaidInYear f.paidInYear f.amountBani (halfVehicleResult f.amountBani)
          | .businessPatrimonyAsset | .rentedOrLeasedAsset =>
              -- HG IV.7(7) expressly subjects directly attributable motor insurance (e.g. RCA/CASCO) to the 50% limit.
              match mixedVehOpt with
              | none => openResult .needsEvidence
              | some false => requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
              | some true => requirePaidInYear f.paidInYear f.amountBani (halfVehicleResult f.amountBani)
      | .depreciableAssetArt68_4d =>
          openResult .deductibleViaDepreciationArt28
      | .medicalCabinetAssetArt68_4e acqDayOpt commOpt electOpt =>
          match acqDayOpt with
          | none => openResult .needsEvidence
          | some acqDay =>
              if acqDay < art133_5_medicalCabinetStartDay then
                openResult .deductibleViaDepreciationArt28
              else
                match electOpt with
                | none => openResult .needsEvidence
                | some false => openResult .deductibleViaDepreciationArt28
                | some true =>
                    match commOpt with
                    | none => openResult .needsEvidence
                    | some false => zeroResult .notCommissionedInYearArt68_4e f.amountBani
                    | some true => fullResult f.amountBani
      | .employeeDelegationArt68_4g inServOpt =>
          match inServOpt with
          | none => openResult .needsEvidence
          | some false => zeroResult .notDeductible f.amountBani
          | some true => requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
      | .taxpayerTravelArt68_4h isVehOpt =>
          match isVehOpt with
          | none => openResult .needsEvidence
          | some true => openResult .routeToVehicleRuleArt68_7k
          | some false => requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
      | .regulatedBusinessExpenseArt68_4j forActOpt regOpt =>
          match forActOpt, regOpt with
          | some false, _ | _, some false => zeroResult .notDeductible f.amountBani
          | some true, some true => requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
          | _, _ => openResult .needsEvidence
      | .nonDepreciableAssetArt68_4k acqDayOpt dispOpt =>
          match acqDayOpt with
          | none => openResult .needsEvidence
          | some acqDay =>
              if acqDay < art133_4_nonDepreciableStartDay then
                zeroResult .notDeductible f.amountBani
              else
                match dispOpt with
                | none => openResult .needsEvidence
                | some false => zeroResult .deferredUntilDisposalArt68_4k f.amountBani
                | some true => fullResult f.amountBani
      | .vocationalDualEducationArt68_4s1 lawOpt depOpt =>
          match lawOpt, depOpt with
          | some false, _ => zeroResult .notDeductible f.amountBani
          | some true, some true => openResult .deductibleViaDepreciationArt28
          | some true, some false => requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
          | _, _ => openResult .needsEvidence
      | .covidTestArt68_4s2 testDayOpt forTpOpt emergOpt =>
          match forTpOpt, emergOpt with
          | some false, _ | _, some false => zeroResult .notDeductible f.amountBani
          | _, _ =>
              match testDayOpt with
              | none => openResult .needsEvidence
              | some td =>
                  if td < oug181_2020_covidTestStartDay then
                    zeroResult .notDeductible f.amountBani
                  else
                    match forTpOpt, emergOpt with
                    | some true, some true => requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
                    | _, _ => openResult .needsEvidence
      | .shrinkagePerishablesArt68_5d limitOpt =>
          match limitOpt with
          | none => openResult .needsEvidence
          | some lim => requirePaidInYear f.paidInYear f.amountBani (cappedNatResult f.amountBani lim)
      | .mealVouchersArt68_5e lawOpt limitOpt
      | .holidayVouchersArt68_5f lawOpt limitOpt =>
          match lawOpt with
          | some false => zeroResult .notDeductible f.amountBani
          | none => openResult .needsEvidence
          | some true =>
              match limitOpt with
              | none => openResult .needsEvidence
              | some lim => requirePaidInYear f.paidInYear f.amountBani (cappedNatResult f.amountBani lim)
      | .occupationalSafetyArt68_5m lawOpt =>
          match lawOpt with
          | some false => zeroResult .notDeductible f.amountBani
          | none => openResult .needsEvidence
          | some true => requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
      | .leasingArt68_5o comp mixedVehOpt =>
          match comp with
          | .financialLeasePrincipal =>
              zeroResult .notDeductible f.amountBani
          | .financialLeaseDepreciation =>
              openResult .deductibleViaDepreciationArt28
          | .operationalLeaseRent
          | .financialLeaseInterest =>
              match mixedVehOpt with
              | none => openResult .needsEvidence
              | some false => requirePaidInYear f.paidInYear f.amountBani (fullResult f.amountBani)
              | some true => requirePaidInYear f.paidInYear f.amountBani (halfVehicleResult f.amountBani)

/-!
## 4. `Art. 68(7)(a)-(k^4)` — Non-deductible expenses & raw vehicle 50%/100% classification
-/

/-- Statutory exemption categories for motorized road vehicles under `Art. 68(7)(k) pct. 1-5`.
    Point 1 requires EXCLUSIVE use for emergency, security, protection or courier services. -/
inductive Art68VehicleExemption where
  | none
  | emergencySecurityOrCourier      -- pct. 1: requires EXCLUSIVE qualifying use + evidence
  | salesOrPurchasingAgents         -- pct. 2
  | paidPassengerTransportOrTaxi    -- pct. 3
  | paidServicesRentalOrDriving     -- pct. 4
  | commercialMerchandise           -- pct. 5
deriving DecidableEq, Repr

/-- Category-specific facts for `Art. 68(7)(a)-(k^4)` exclusion checks. -/
inductive Art68ExclusionSpec where
  | personalOrFamilyUseArt68_7a
  | nonTaxableIncomeExpenseArt68_7b
  | incomeTaxDueArt68_7c
  | insuranceOrMedicalSubArt68_7d (coveredByArt68_4fOr5hOrCh3 : Option Bool)
  | donationArt68_7e
  | authorityFinePenaltyOrConfiscationArt68_7f (underCommercialContractWithAuthority : Option Bool)
  | loanPrincipalInstalmentArt68_7g
  | depreciableAssetAcquisitionArt68_7h
  | missingOrDegradedInventoryArt68_7i (inventoryCoveredByInsurance : Option Bool)
  | incomeTaxBorneForBeneficiariesArt68_7j
  | motorizedVehicleArt68_7k
      (massMaxAuthorizedKg : Nat)
      (passengerSeatsInclDriver : Nat)
      (exemptionCategory : Art68VehicleExemption)
      (isDepreciationExpense : Bool)
      (exclusiveBusinessUse : Option Bool)
      (hasLogbookFoaieDeParcurs : Option Bool)
  | personalPatrimonyDepreciationArt68_7k1
  | sponsorshipOrPatronageArt68_7k3
  | corruptionLinkedExpenseArt68_7k4 (provenLinkedToCorruption : Option Bool)
deriving DecidableEq, Repr

/-- Decision status under `Art. 68(7)`. -/
inductive Art68ExclusionStatus where
  | excludedFullyArt68_7
  | limited50PercentArt68_7k
  | excludedDirectRouteToArt28Depreciation
  | notExcludedByArt68_7
  | needsEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt68Exclusion`. -/
structure Art68ExclusionFacts where
  spec : Art68ExclusionSpec
  amountBani : Nat
deriving DecidableEq, Repr

/-- Result of `evalArt68Exclusion`. -/
structure Art68ExclusionResult where
  status : Art68ExclusionStatus
  excludedNonDeductibleBani : Option Rat
  remainingPotentiallyDeductibleBani : Option Rat
deriving DecidableEq, Repr

private def excludedAll (st : Art68ExclusionStatus) (amt : Nat) : Art68ExclusionResult :=
  { status := st
    excludedNonDeductibleBani := some (amt : Rat)
    remainingPotentiallyDeductibleBani := some 0 }

private def notExcluded (amt : Nat) : Art68ExclusionResult :=
  { status := .notExcludedByArt68_7
    excludedNonDeductibleBani := some 0
    remainingPotentiallyDeductibleBani := some (amt : Rat) }

private def excludedHalf (amt : Nat) : Art68ExclusionResult :=
  let half := halfRate.exactBani (amt : Int)
  { status := .limited50PercentArt68_7k
    excludedNonDeductibleBani := some half
    remainingPotentiallyDeductibleBani := some ((amt : Rat) - half) }

private def exclNeedsEvidence : Art68ExclusionResult :=
  { status := .needsEvidence
    excludedNonDeductibleBani := none
    remainingPotentiallyDeductibleBani := none }

/-- `Art. 68(7)(a)-(k^4)` & HG 1/2016 `Titlul IV | pct. 7(7)` / `Titlul VII | pct. 68`:
    Evaluates every statutory non-deductibility rule and statutory exception in Art. 68(7),
    including the raw `3,500 kg` and `9 seats` limits, depreciation carve-out, `pct. 2-5`
    exemptions, `pct. 1` exclusive emergency/security/courier requirement, and logbook
    (`foaie de parcurs`) substantiation. -/
def evalArt68Exclusion (f : Art68ExclusionFacts) : Art68ExclusionResult :=
  match f.spec with
  | .personalOrFamilyUseArt68_7a
  | .nonTaxableIncomeExpenseArt68_7b
  | .incomeTaxDueArt68_7c
  | .donationArt68_7e
  | .loanPrincipalInstalmentArt68_7g
  | .incomeTaxBorneForBeneficiariesArt68_7j
  | .personalPatrimonyDepreciationArt68_7k1
  | .sponsorshipOrPatronageArt68_7k3 =>
      excludedAll .excludedFullyArt68_7 f.amountBani
  | .depreciableAssetAcquisitionArt68_7h =>
      excludedAll .excludedDirectRouteToArt28Depreciation f.amountBani
  | .insuranceOrMedicalSubArt68_7d coveredOpt =>
      match coveredOpt with
      | some true => notExcluded f.amountBani
      | some false => excludedAll .excludedFullyArt68_7 f.amountBani
      | none => exclNeedsEvidence
  | .authorityFinePenaltyOrConfiscationArt68_7f commContractOpt =>
      match commContractOpt with
      | some true => notExcluded f.amountBani
      | some false => excludedAll .excludedFullyArt68_7 f.amountBani
      | none => exclNeedsEvidence
  | .missingOrDegradedInventoryArt68_7i insuredOpt =>
      match insuredOpt with
      | some true => notExcluded f.amountBani
      | some false => excludedAll .excludedFullyArt68_7 f.amountBani
      | none => exclNeedsEvidence
  | .corruptionLinkedExpenseArt68_7k4 provenOpt =>
      match provenOpt with
      | some true => excludedAll .excludedFullyArt68_7 f.amountBani
      | some false => notExcluded f.amountBani
      | none => exclNeedsEvidence
  | .motorizedVehicleArt68_7k massKg seats exempt isDep exclOpt logbookOpt =>
      if isDep then
        notExcluded f.amountBani
      else if 3500 < massKg || 9 < seats then
        notExcluded f.amountBani
      else
        match exempt with
        | .salesOrPurchasingAgents
        | .paidPassengerTransportOrTaxi
        | .paidServicesRentalOrDriving
        | .commercialMerchandise =>
            notExcluded f.amountBani
        | .none | .emergencySecurityOrCourier =>
            -- Art. 68(7)(k) pct. 1 explicitly requires EXCLUSIVE use for emergency/security/courier
            -- services, substantiated under HG IV.7(7) and VII.68. Mixed use drops to the 50% limit.
            match exclOpt with
            | none => exclNeedsEvidence
            | some false => excludedHalf f.amountBani
            | some true =>
                match logbookOpt with
                | some true => notExcluded f.amountBani
                | some false => excludedHalf f.amountBani
                | none => exclNeedsEvidence

/-!
## 5. `Art. 68(7^1)` & `Art. 133(15^2)` — Transformation / change of legal form
-/

/-- Valuation basis for business assets/rights passing to personal patrimony under `Art. 68(7^1)(c)`. -/
inductive Art68ValuationBasis where
  | marketPrice
  | technicalAppraisal
  | noneOrUnspecified
deriving DecidableEq, Repr

/-- Applicability status of `Art. 68(7^1)` for a legal-form transformation. -/
inductive Art68TransformationStatus where
  | applicableArt68_7s1
  | notApplicablePre2021OrInProgress
  | notApplicableConditionsNotMet
  | needsEvidence
deriving DecidableEq, Repr

/-- Input facts for `Art. 68(7^1)` transformation/change of form of exercising an independent activity. -/
structure Art68TransformationFacts where
  operationDay : Day
  wasInProgressOn2021Jan1 : Option Bool
  compliesWithFormLegislation : Option Bool
  activityContinues : Option Bool
  transferredAssetsAndReceivablesBani : Nat
  unpaidLiabilitiesAtTransformationBani : Nat
  hasPersonalPatrimonyWithdrawals : Bool
  personalWithdrawalValuationBasis : Art68ValuationBasis
  personalWithdrawalValueBani : Option Nat
deriving DecidableEq, Repr

/-- Result of `Art. 68(7^1)` transformation analysis. -/
structure Art68TransformationResult where
  status : Art68TransformationStatus
  excludedFromOldGrossIncomeBani : Option Nat
  includedInOldGrossIncomeBani : Option Nat
  liabilitiesCarriedToNewEntityForGeneralRulesBani : Option Nat
  oldEntityDeemedDisposalTriggered : Bool
deriving DecidableEq, Repr

private def noTransResult (st : Art68TransformationStatus) : Art68TransformationResult :=
  { status := st
    excludedFromOldGrossIncomeBani := none
    includedInOldGrossIncomeBani := none
    liabilitiesCarriedToNewEntityForGeneralRulesBani := none
    oldEntityDeemedDisposalTriggered := false }

/-- `Art. 68(7^1)(a)-(c)` & `Art. 133(15^2)`:
    Applies the transformation/change-of-form rules for operations from 1 Jan 2021 onward:
    (a) excludes continuing-business asset/receivable transfers from the old entity's gross income,
    (b) carries unpaid liabilities to the new entity for assessment under the general Art. 68 deductibility
        rules (without granting an unconditional deduction), and
    (c) treats any confirmed withdrawal of business assets/rights to personal patrimony as a deemed
        disposal (separate from its market-price or technical-appraisal valuation). -/
def evalArt68FormTransformation (f : Art68TransformationFacts) : Art68TransformationResult :=
  if f.operationDay < art133_15s2_transformationStartDay then
    noTransResult .notApplicablePre2021OrInProgress
  else
    match f.wasInProgressOn2021Jan1 with
    | some true => noTransResult .notApplicablePre2021OrInProgress
    | none => noTransResult .needsEvidence
    | some false =>
        match f.compliesWithFormLegislation, f.activityContinues with
        | some false, _ | _, some false => noTransResult .notApplicableConditionsNotMet
        | some true, some true =>
            if !f.hasPersonalPatrimonyWithdrawals then
              { status := .applicableArt68_7s1
                excludedFromOldGrossIncomeBani := some f.transferredAssetsAndReceivablesBani
                includedInOldGrossIncomeBani := some 0
                liabilitiesCarriedToNewEntityForGeneralRulesBani := some f.unpaidLiabilitiesAtTransformationBani
                oldEntityDeemedDisposalTriggered := false }
            else
              match f.personalWithdrawalValuationBasis, f.personalWithdrawalValueBani with
              | .noneOrUnspecified, _ | _, none =>
                  -- Deemed disposal event occurred, but valuation is missing -> needsEvidence with triggered = true.
                  { status := .needsEvidence
                    excludedFromOldGrossIncomeBani := some f.transferredAssetsAndReceivablesBani
                    includedInOldGrossIncomeBani := none
                    liabilitiesCarriedToNewEntityForGeneralRulesBani := some f.unpaidLiabilitiesAtTransformationBani
                    oldEntityDeemedDisposalTriggered := true }
              | .marketPrice, some v | .technicalAppraisal, some v =>
                  { status := .applicableArt68_7s1
                    excludedFromOldGrossIncomeBani := some f.transferredAssetsAndReceivablesBani
                    includedInOldGrossIncomeBani := some v
                    liabilitiesCarriedToNewEntityForGeneralRulesBani := some f.unpaidLiabilitiesAtTransformationBani
                    oldEntityDeemedDisposalTriggered := true }
        | _, _ => noTransResult .needsEvidence

/-!
## 6. Kernel-verified theorems & boundary proofs
-/

/-- `Art. 68(1)`, `Art. 68^3(11)`, `Art. 68(8)` & `Art. 69(9)`: exact EUR 25,000 boundary,
    concurrent `Art. 68^3` accommodation preserving norm regime, and breach precedence when register is missing. -/
theorem art68_regime_25k_threshold_boundary :
    let rate : BnrRate := { ron4 := 50100, pos := by decide }
    let base : Art68RegimeRegisterFacts := {
      activityKind := .normNomenclatureActivity
      hasOtherOrdinaryNonNormActivity := false
      hasConcurrentArt68_3Accommodation := true
      optedIntoRealSystem := false
      priorYearGrossBani := 12525000
      bnrAnnualAvgPriorYear := some rate
      hasAccountingRecords := some true
      hasCompletedFiscalRegister := some true
      registerIncludesIncome := some true
      registerIncludesExpenses := some true
      currentGrossIncomeBani := some 15000000
      currentDeductibleExpensesBani := some 4000000
    }
    -- Concurrent Art. 68^3 accommodation does NOT force norm stream into real system (Art. 68^3(11))
    evalArt68RegimeAndRegister base = .value {
      applicableRegime := .art69IncomeNorm
      regimeReason := .eligibleIncomeNormArt69
      registerObligation := .incomeSectionOnlyNoAccounting
      complianceStatus := .compliant
      threshold25kEurBani := some 12525000
      computedNetIncomeBani := none
    } ∧
    evalArt68RegimeAndRegister { base with priorYearGrossBani := 12525001 } = .value {
      applicableRegime := .art68RealSystem
      regimeReason := .priorYearOver25kEurArt69_9
      registerObligation := .fullRegisterAndAccountingArt68_8
      complianceStatus := .compliant
      threshold25kEurBani := some 12525000
      computedNetIncomeBani := some 11000000
    } ∧
    -- Known missing register reported even when accounting status is unknown (none)
    evalRegisterCompliance .fullRegisterAndAccountingArt68_8 none (some false) none none =
      .missingFiscalRegister ∧
    evalArt68RegimeAndRegister { base with bnrAnnualAvgPriorYear := none } =
      .blocked (.missing [.inputFact "f_bnr_annual_avg_prior_year" []]) := by
  decide +kernel

/-- `Art. 68(8)`: real-system compliance requires accounting records, fiscal register, income, and expense sections. -/
theorem art68_register_full_compliance_iff (hasAcc hasReg hasInc hasExp : Option Bool) :
    evalRegisterCompliance .fullRegisterAndAccountingArt68_8 hasAcc hasReg hasInc hasExp = .compliant ↔
      hasAcc = some true ∧ hasReg = some true ∧ hasInc = some true ∧ hasExp = some true := by
  rcases hasAcc with _ | (_ | _) <;> rcases hasReg with _ | (_ | _) <;>
    rcases hasInc with _ | (_ | _) <;> rcases hasExp with _ | (_ | _) <;> decide +kernel

/-- `Art. 68(3)(a)-(c)`, `Art. 68(2)(c)` cessation exception, and failed unrelated sponsorship never add to gross income. -/
theorem art68_gross_statutory_exclusions_zero (amt : Nat) (y a c : Option Bool) :
    (evalArt68GrossIncome { items := [{ kind := .capitalContribution, amountBani := amt, receivedInFiscalYear := y, linkedToIndependentActivity := a, compliantWithLaw := c }] }).includedGrossIncomeBani = 0 ∧
    (evalArt68GrossIncome { items := [{ kind := .bankCreditOrLoan, amountBani := amt, receivedInFiscalYear := y, linkedToIndependentActivity := a, compliantWithLaw := c }] }).includedGrossIncomeBani = 0 ∧
    (evalArt68GrossIncome { items := [{ kind := .compensationOrDamages, amountBani := amt, receivedInFiscalYear := y, linkedToIndependentActivity := a, compliantWithLaw := c }] }).includedGrossIncomeBani = 0 ∧
    (evalArt68GrossIncome { items := [{ kind := .donationReceived, amountBani := amt, receivedInFiscalYear := y, linkedToIndependentActivity := a, compliantWithLaw := c }] }).includedGrossIncomeBani = 0 ∧
    (evalArt68GrossIncome { items := [{ kind := .personalAssetRemainingAtCessation, amountBani := amt, receivedInFiscalYear := y, linkedToIndependentActivity := a, compliantWithLaw := c }] }).includedGrossIncomeBani = 0 ∧
    -- Failed sponsorship with linkedToIndependentActivity = false or none NEVER enters gross income!
    (evalArt68GrossIncome { items := [{ kind := .sponsorshipOrPatronage, amountBani := amt, receivedInFiscalYear := some true, linkedToIndependentActivity := some false, compliantWithLaw := some false }] }).includedGrossIncomeBani = 0 ∧
    (evalArt68GrossIncome { items := [{ kind := .sponsorshipOrPatronage, amountBani := amt, receivedInFiscalYear := some true, linkedToIndependentActivity := none, compliantWithLaw := some false }] }).status = .needsEvidence := by
  simp [evalArt68GrossIncome, foldGrossItems, classifyReceipt]

private def totalReceiptAmount (items : List Art68ReceiptItem) : Nat :=
  items.foldl (fun acc it => acc + it.amountBani) 0

private theorem foldGrossItems_unres_mono :
    ∀ (ys : List Art68ReceiptItem) (a b c u : Nat),
      0 < u → 0 < (ys.foldl foldGrossItems (a, b, c, u)).2.2.2 := by
  intro ys
  induction ys with
  | nil => intro a b c u hu; exact hu
  | cons y ys' ih =>
      intro a b c u hu
      simp only [List.foldl_cons, foldGrossItems]
      cases classifyReceipt y <;> apply ih <;> omega

private theorem foldGrossItems_conservation :
    ∀ (items : List Art68ReceiptItem) (inc exc outYr sum0 : Nat),
      inc + exc + outYr = sum0 →
      (items.foldl foldGrossItems (inc, exc, outYr, 0)).2.2.2 = 0 →
      (items.foldl foldGrossItems (inc, exc, outYr, 0)).1 +
      (items.foldl foldGrossItems (inc, exc, outYr, 0)).2.1 +
      (items.foldl foldGrossItems (inc, exc, outYr, 0)).2.2.1 =
        items.foldl (fun acc it => acc + it.amountBani) sum0 := by
  intro items
  induction items with
  | nil =>
      intro inc exc outYr sum0 h _
      exact h
  | cons x xs ih =>
      intro inc exc outYr sum0 h h0
      simp only [List.foldl_cons, foldGrossItems] at h0 ⊢
      cases hc : classifyReceipt x with
      | included =>
          simp only [hc] at h0 ⊢
          exact ih (inc + x.amountBani) exc outYr (sum0 + x.amountBani) (by omega) h0
      | excluded =>
          simp only [hc] at h0 ⊢
          exact ih inc (exc + x.amountBani) outYr (sum0 + x.amountBani) (by omega) h0
      | outsideYear =>
          simp only [hc] at h0 ⊢
          exact ih inc exc (outYr + x.amountBani) (sum0 + x.amountBani) (by omega) h0
      | unresolved =>
          simp [hc] at h0
          have hgt := foldGrossItems_unres_mono xs inc exc outYr 1 (by omega)
          omega

/-- Universal conservation theorem for `Art. 68(2)-(3)`: whenever every receipt is resolved,
    `included + excluded + outsideYear = total receipt amount` with zero leakage. -/
theorem art68_gross_conservation (f : Art68GrossIncomeFacts)
    (h : (evalArt68GrossIncome f).status = .determined) :
    (evalArt68GrossIncome f).includedGrossIncomeBani +
    (evalArt68GrossIncome f).excludedNonGrossBani +
    (evalArt68GrossIncome f).outsideFiscalYearBani = totalReceiptAmount f.items := by
  unfold evalArt68GrossIncome at h ⊢
  unfold totalReceiptAmount
  dsimp only at h ⊢
  have hunres : (f.items.foldl foldGrossItems (0, 0, 0, 0)).2.2.2 = 0 := by
    cases hz : (f.items.foldl foldGrossItems (0, 0, 0, 0)).2.2.2 with
    | zero => rfl
    | succ k => simp [hz] at h
  exact foldGrossItems_conservation f.items 0 0 0 0 rfl hunres

/-- `Art. 68(4)(a)`: no category expense can produce a positive deduction without supporting documents. -/
theorem art68_category_no_positive_without_docs (f : Art68CategoryExpenseFacts) (v : Rat)
    (h : (evalArt68CategoryExpense f).deductibleBani = some v) (hv : v ≠ 0) :
    f.documented = some true := by
  unfold evalArt68CategoryExpense at h
  cases hd : f.documented with
  | none =>
      simp [hd, openResult] at h
  | some b =>
      cases b with
      | false =>
          simp [hd, zeroResult] at h
          exact False.elim (hv h.symm)
      | true =>
          rfl

/-- Boundary verification for `Art. 68(4)(e)` (`2012-01-01` & uncommissioned status), `Art. 68(4)(f)`
    (mixed-car insurance 50% cap & collateral credit purpose), `Art. 68(4)(k)` (`2016-01-01` & disposal),
    `Art. 68(4^2)` (`OUG 181/2020` `2020-10-26` & emergency/alert), and `Art. 68(5)(o)` leasing. -/
theorem art68_category_boundaries :
    (evalArt68CategoryExpense {
      spec := .medicalCabinetAssetArt68_4e (some (ymd 2011 12 31)) (some true) (some true)
      amountBani := 1000000, documented := some true, paidInYear := some true
    }).status = .deductibleViaDepreciationArt28 ∧
    (evalArt68CategoryExpense {
      spec := .medicalCabinetAssetArt68_4e (some (ymd 2012 1 1)) (some false) (some true)
      amountBani := 1000000, documented := some true, paidInYear := some true
    }).status = .notCommissionedInYearArt68_4e ∧
    (evalArt68CategoryExpense {
      spec := .medicalCabinetAssetArt68_4e (some (ymd 2012 1 1)) (some true) (some true)
      amountBani := 1000000, documented := some true, paidInYear := some false
    }) = fullResult 1000000 ∧
    -- Mixed-use car insurance (2,200 lei) -> 1,100 lei deductible under HG IV.7(7)
    (evalArt68CategoryExpense {
      spec := .insuranceArt68_4f .businessPatrimonyAsset none (some true)
      amountBani := 220000, documented := some true, paidInYear := some true
    }).deductibleBani = some 110000 ∧
    -- Bank loan collateral insurance without authorized-activity credit -> notDeductible (Art. 68(4)(f)2)
    (evalArt68CategoryExpense {
      spec := .insuranceArt68_4f .bankLoanCollateralAsset (some false) (some false)
      amountBani := 15000, documented := some true, paidInYear := some true
    }).status = .notDeductible ∧
    (evalArt68CategoryExpense {
      spec := .nonDepreciableAssetArt68_4k (some (ymd 2015 12 31)) (some true)
      amountBani := 5000000, documented := some true, paidInYear := some false
    }).status = .notDeductible ∧
    (evalArt68CategoryExpense {
      spec := .nonDepreciableAssetArt68_4k (some (ymd 2016 1 1)) (some false)
      amountBani := 5000000, documented := some true, paidInYear := some true
    }).status = .deferredUntilDisposalArt68_4k ∧
    (evalArt68CategoryExpense {
      spec := .nonDepreciableAssetArt68_4k (some (ymd 2016 1 1)) (some true)
      amountBani := 5000000, documented := some true, paidInYear := some false
    }) = fullResult 5000000 ∧
    -- COVID-19 test before OUG 181/2020 (2020-10-25) -> notDeductible; 2022-03-08 -> deductible
    (evalArt68CategoryExpense {
      spec := .covidTestArt68_4s2 (some (ymd 2020 10 25)) (some true) (some true)
      amountBani := 18000, documented := some true, paidInYear := some true
    }).status = .notDeductible ∧
    (evalArt68CategoryExpense {
      spec := .covidTestArt68_4s2 (some (ymd 2022 3 8)) (some true) (some true)
      amountBani := 18000, documented := some true, paidInYear := some true
    }) = fullResult 18000 ∧
    (evalArt68CategoryExpense {
      spec := .covidTestArt68_4s2 (some (ymd 2022 3 9)) (some true) (some false)
      amountBani := 18000, documented := some true, paidInYear := some true
    }).status = .notDeductible ∧
    (evalArt68CategoryExpense {
      spec := .leasingArt68_5o .operationalLeaseRent (some true)
      amountBani := 100001, documented := some true, paidInYear := some true
    }).deductibleBani = some (100001 / 2) ∧
    (evalArt68CategoryExpense {
      spec := .leasingArt68_5o .financialLeaseDepreciation (some true)
      amountBani := 200000, documented := some true, paidInYear := some false
    }).status = .deductibleViaDepreciationArt28 ∧
    (evalArt68CategoryExpense {
      spec := .leasingArt68_5o .financialLeasePrincipal (some false)
      amountBani := 300000, documented := some true, paidInYear := some true
    }).deductibleBani = some 0 := by
  decide +kernel

/-- Boundary verification for `Art. 68(7)(f)`, `(7)(i)`, and `(7)(k)` (`3,500 kg`, `9 seats`,
    `pct. 1` EXCLUSIVE courier requirement vs `pct. 2-5`, depreciation carve-out, and logbook). -/
theorem art68_exclusion_boundaries :
    (evalArt68Exclusion {
      spec := .authorityFinePenaltyOrConfiscationArt68_7f (some true)
      amountBani := 50000
    }).status = .notExcludedByArt68_7 ∧
    (evalArt68Exclusion {
      spec := .authorityFinePenaltyOrConfiscationArt68_7f (some false)
      amountBani := 50000
    }).status = .excludedFullyArt68_7 ∧
    (evalArt68Exclusion {
      spec := .missingOrDegradedInventoryArt68_7i (some true)
      amountBani := 80000
    }).status = .notExcludedByArt68_7 ∧
    (evalArt68Exclusion {
      spec := .missingOrDegradedInventoryArt68_7i (some false)
      amountBani := 80000
    }).status = .excludedFullyArt68_7 ∧
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 3500 9 .none false (some false) none
      amountBani := 100001
    }).excludedNonDeductibleBani = some (100001 / 2) ∧
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 3501 5 .none false (some false) none
      amountBani := 100001
    }).status = .notExcludedByArt68_7 ∧
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 2500 10 .none false (some false) none
      amountBani := 100001
    }).status = .notExcludedByArt68_7 ∧
    -- pct. 1 mixed courier (exclusive = false, logbook = true, 2,200 lei) -> 1,100 excluded / 1,100 remaining!
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 3500 9 .emergencySecurityOrCourier false (some false) (some true)
      amountBani := 220000
    }) = { status := .limited50PercentArt68_7k, excludedNonDeductibleBani := some 110000, remainingPotentiallyDeductibleBani := some 110000 } ∧
    -- pct. 1 missing exclusivity/logbook -> needsEvidence (never grants full exception)
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 3500 9 .emergencySecurityOrCourier false none none
      amountBani := 220000
    }).status = .needsEvidence ∧
    -- pct. 1 exclusive courier WITH logbook -> full exception
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 3500 9 .emergencySecurityOrCourier false (some true) (some true)
      amountBani := 220000
    }).status = .notExcludedByArt68_7 ∧
    -- pct. 3 taxi preserved without exclusive-only gate
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 2000 5 .paidPassengerTransportOrTaxi false (some false) none
      amountBani := 220000
    }).status = .notExcludedByArt68_7 ∧
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 2000 5 .none true (some false) none
      amountBani := 100001
    }).status = .notExcludedByArt68_7 ∧
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 2000 5 .none false (some true) (some true)
      amountBani := 100001
    }).status = .notExcludedByArt68_7 ∧
    (evalArt68Exclusion {
      spec := .motorizedVehicleArt68_7k 2000 5 .none false (some true) (some false)
      amountBani := 100001
    }).status = .limited50PercentArt68_7k := by
  decide +kernel

/-- Boundary verification for `Art. 68(7^1)` & `Art. 133(15^2)` (`2021-01-01` date gate,
    in-progress exclusion, carried liabilities for general-rules assessment, and deemed disposal event
    separated from zero or missing valuation). -/
theorem art68_transformation_boundaries :
    let okInput : Art68TransformationFacts := {
      operationDay := ymd 2021 1 1
      wasInProgressOn2021Jan1 := some false
      compliesWithFormLegislation := some true
      activityContinues := some true
      transferredAssetsAndReceivablesBani := 4500000
      unpaidLiabilitiesAtTransformationBani := 800000
      hasPersonalPatrimonyWithdrawals := true
      personalWithdrawalValuationBasis := .marketPrice
      personalWithdrawalValueBani := some 1200000
    }
    evalArt68FormTransformation okInput = {
      status := .applicableArt68_7s1
      excludedFromOldGrossIncomeBani := some 4500000
      includedInOldGrossIncomeBani := some 1200000
      liabilitiesCarriedToNewEntityForGeneralRulesBani := some 800000
      oldEntityDeemedDisposalTriggered := true
    } ∧
    -- Confirmed withdrawal appraised at 0 still triggers deemed disposal!
    evalArt68FormTransformation { okInput with personalWithdrawalValueBani := some 0 } = {
      status := .applicableArt68_7s1
      excludedFromOldGrossIncomeBani := some 4500000
      includedInOldGrossIncomeBani := some 0
      liabilitiesCarriedToNewEntityForGeneralRulesBani := some 800000
      oldEntityDeemedDisposalTriggered := true
    } ∧
    -- Confirmed withdrawal with missing valuation reports needsEvidence AND deemedDisposal = true!
    evalArt68FormTransformation { okInput with personalWithdrawalValuationBasis := .noneOrUnspecified } = {
      status := .needsEvidence
      excludedFromOldGrossIncomeBani := some 4500000
      includedInOldGrossIncomeBani := none
      liabilitiesCarriedToNewEntityForGeneralRulesBani := some 800000
      oldEntityDeemedDisposalTriggered := true
    } ∧
    (evalArt68FormTransformation { okInput with operationDay := ymd 2020 12 31 }).status =
      .notApplicablePre2021OrInProgress ∧
    (evalArt68FormTransformation { okInput with wasInProgressOn2021Jan1 := some true }).status =
      .notApplicablePre2021OrInProgress := by
  decide +kernel

/-!
## 6. Art. 68(5)(n) Live Level 1 -> Level 2 Propagation (Foreign-Currency Loan Interest Cap)
-/

/-- Consumes the live Level 1 resolution of `ref_68_5_n` in `corpus`: if the repealed ancestor
    is ever repaired in the corpus, this evaluator flips from `.blocked` to `.value`. -/
def evalPfaFxLoanInterestCap (ctx : RoFiscal.Resolve.EvalCtx) (isForeignCurrency : Bool)
    (bnrRefRateBps : Nat) (fxStatutoryCapBps : Nat) : Verdict Nat :=
  if !isForeignCurrency then .value bnrRefRateBps
  else match RoFiscal.Resolve.evalVerdict RoFiscal.Generated.CF.corpus
      RoFiscal.Generated.CF.reviewedSavingClauses
      RoFiscal.Generated.CF.unreviewedTransitionalRepeals ctx RoFiscal.Generated.CF.ref_68_5_n with
    | .value .ok => .value fxStatutoryCapBps
    | _ => .blocked (.unresolvedRef RoFiscal.Generated.CF.ref_68_5_n.id)

end RoFiscal.Articles.Art68

namespace RoFiscal.Articles.PitSscResidual

/-- The actual use of the purchase is evidence. A job title alone cannot decide it. -/
inductive PurchaseUse where
  | personalOrFamily
  | businessOnly
  | mixed
  | unknown
deriving DecidableEq, Repr

structure PurchaseFacts where
  purpose : PurchaseUse
  specialTreatment : Option Bool
  documented : Option Bool
  paidInYear : Option Bool
  businessShareSubstantiated : Option Bool
deriving DecidableEq, Repr

inductive PurchaseStatus where
  | personalExcluded
  | separateRule
  | needsEvidence
  | undocumented
  | wrongPaymentYear
  | fullExpense
  | businessShareOnly
deriving DecidableEq, Repr

/-- Pure `Art. 68(4)(a)-(b), (5)(i), (7)(a)` classification status helper. -/
def evalArt68PurchaseStatus (f : PurchaseFacts) : PurchaseStatus :=
  match f.specialTreatment, f.purpose, f.documented, f.paidInYear, f.businessShareSubstantiated with
  | some true, _, _, _, _ => .separateRule
  | none, _, _, _, _ => .needsEvidence
  | _, .personalOrFamily, _, _, _ => .personalExcluded
  | _, .unknown, _, _, _ => .needsEvidence
  | _, _, some false, _, _ => .undocumented
  | _, _, none, _, _ => .needsEvidence
  | _, _, _, some false, _ => .wrongPaymentYear
  | some false, .businessOnly, some true, some true, _ => .fullExpense
  | some false, .mixed, some true, some true, some true => .businessShareOnly
  | _, _, _, _, _ => .needsEvidence

/-- Missing evidence paths for a purchase under `Art. 68` when status is `.needsEvidence`. -/
def purchaseMissingFacts (specialKey docKey paidKey shareKey : Core.FactKey) (f : PurchaseFacts) :
    List Core.FactKey :=
  match f.purpose with
  | .personalOrFamily =>
      if f.specialTreatment.isNone then [specialKey] else []
  | .unknown => []
  | .businessOnly =>
      (if f.specialTreatment.isNone then [specialKey] else []) ++
      (if f.documented.isNone then [docKey] else []) ++
      (if f.paidInYear.isNone then [paidKey] else [])
  | .mixed =>
      (if f.specialTreatment.isNone then [specialKey] else []) ++
      (if f.documented.isNone then [docKey] else []) ++
      (if f.paidInYear.isNone then [paidKey] else []) ++
      (if f.businessShareSubstantiated.isNone then [shareKey] else [])

/-- Art. 68(4)(a)-(b), (5)(i), (7)(a). A separate limit, exclusion or depreciation
    rule takes the item outside the general test for a current operating expense. -/
def evalArt68Purchase (f : PurchaseFacts) : Core.Verdict PurchaseStatus :=
  match evalArt68PurchaseStatus f with
  | .needsEvidence =>
      let missing := purchaseMissingFacts
        (Core.FactKey.inputFact "f_special_treatment" [])
        (Core.FactKey.inputFact "f_documented" [])
        (Core.FactKey.inputFact "f_paid_in_year" [])
        (Core.FactKey.inputFact "f_business_share_substantiated" []) f
      if missing.isEmpty then .value .needsEvidence
      else .blocked (.missing missing)
  | st => .value st

theorem art68_purchase_full_iff (f : PurchaseFacts) :
    evalArt68PurchaseStatus f = .fullExpense ↔
      f.purpose = .businessOnly ∧ f.specialTreatment = some false ∧
      f.documented = some true ∧ f.paidInYear = some true := by
  unfold evalArt68PurchaseStatus
  split <;> simp_all

theorem art68_purchase_share_iff (f : PurchaseFacts) :
    evalArt68PurchaseStatus f = .businessShareOnly ↔
      f.purpose = .mixed ∧ f.specialTreatment = some false ∧
      f.documented = some true ∧ f.paidInYear = some true ∧
      f.businessShareSubstantiated = some true := by
  unfold evalArt68PurchaseStatus
  split <;> simp_all

end RoFiscal.Articles.PitSscResidual
