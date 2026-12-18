-- ABOUTME: Formalization of Romanian Fiscal Code Art. 298(1)-(4) and HG 1/2016 Titlul VII pct. 68 vehicle VAT rules.
-- ABOUTME: Covers Art. 298(2) thresholds, multi-ground Art. 298(3) & HG 68(5)-(7) checks, Art. 298(4) cash-VAT history, Art. 282(6), and CPF 75 deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.L2.TitleVII_Gold
import RoFiscal.L2.VatResidual_Gold
import RoFiscal.L3.CPFBridge

namespace RoFiscal.L2.Art298_Gold

open RoFiscal.Core RoFiscal.L2.TitleVII_Gold RoFiscal.L2.VatResidual_Gold RoFiscal.L3.CPFBridge

/-- `Art. 298(2)` strict physical thresholds: mass must strictly exceed `3,500 kg` or seats strictly exceed `9`. -/
def art298MassLimitKg : Nat := 3500
def art298SeatLimitInclDriver : Nat := 9

/-- Activity exception categories under `Art. 298(3)(a)-(f)` and `HG 1/2016 Titlul VII pct. 68(6)`.
    Explicitly separates the three `HG 68(6)(a) pct. 1-3` definitions (emergency interventions, Law 333/2003
    security/protection, and parcel/letter courier services) and allows supplying multiple independent grounds. -/
inductive VehicleCategory298_3 where
  | none
  | emergencyInterventionHG68_6a1
  | securityProtectionLaw333HG68_6a2
  | courierParcelDeliveryHG68_6a3
  | salesAgent
  | purchasingAgent
  | paidPassengerOrTaxi
  | paidServiceOrDrivingSchool
  | rentalOrLeasingOut
  | goodsForResale
deriving DecidableEq, Repr

/-- Usage pattern for `Art. 298(3)(a)` emergency, security, and courier vehicles under `HG 1/2016 pct. 68(5)`:
    - `exclusivelyEmergencySecurityCourier`: strictly `Art. 298(3)(a)`;
    - `emergencyCourierPlusOtherEconomicOnly`: `HG 68(5)` final sentence — also used for other economic activities
      (including `Art. 298(3)(b)-(f)`), with zero personal use;
    - `includesPersonalUse`: any personal use disqualifies `Art. 298(3)(a)`. -/
inductive EmergencyCourierUse298_3a where
  | exclusivelyEmergencySecurityCourier
  | emergencyCourierPlusOtherEconomicOnly
  | includesPersonalUse
deriving DecidableEq, Repr

/-- Usage pattern for ordinary vehicles under `Art. 298(1)` and `HG 1/2016 Titlul VII pct. 68(2)-(4)`:
    - `exclusiveBusinessNoCommuting`: exclusively economic use (`HG 68(2)`);
    - `employeeCommutingWithPublicDiff`: employee transport to/from work with evident public transport
      difficulties (`HG 68(3)` -> counts as economic use);
    - `employeeCommutingWithoutDiff`: employee commuting without such difficulties (`HG 68(4)` -> personal use);
    - `mixedBusinessAndPersonal`: occasional or continuous personal use (`HG 68(4)` -> 50% cap, no logbook needed). -/
inductive VehicleUsagePattern298 where
  | exclusiveBusinessNoCommuting
  | employeeCommutingWithPublicDiff
  | employeeCommutingWithoutDiff
  | mixedBusinessAndPersonal
deriving DecidableEq, Repr

inductive VehicleCapStatus298 where
  | outsideCapNotVehicleAttributableHG68_1
  | outsideCapPhysicalThresholdArt298_2
  | exemptExclusiveBusinessUseArt298_1
  | exemptArt298_3aExclusive
  | exemptArt298_3aPlusOtherEconomicHG68_5
  | exemptArt298_3bAgentSingleVehicle
  | exemptArt298_3cToF
  | capped50PctArt298_1
  | capped50PctMissingLogbook
  | capped50PctAbusivePracticeHG68_5
  | conflictingUsageEvidence
  | missingUsageEvidence
  | missingEmergencyUseEvidence
  | missingLogbookEvidence
  | missingAgentEmployeePrimaryDutyEvidence
  | missingAgentSingleVehicleEvidence
  | missingPaidServiceEssentialityEvidence
deriving DecidableEq, Repr

structure VehicleCap298Facts where
  expenseDirectlyAttributableToVehicle : Bool := true
  maxAuthorizedMassKg : Nat
  seatCountInclDriver : Nat
  /-- Primary claimed `Art. 298(3)` exception ground (`.none` for ordinary vehicles). -/
  category : VehicleCategory298_3
  /-- Optional additional independent `Art. 298(3)` ground (e.g. a courier vehicle also operating as paid taxi)
      so independent grounds are evaluated together rather than depending on which single category was picked. -/
  secondaryCategory : Option VehicleCategory298_3 := none
  usagePattern : Option VehicleUsagePattern298 := none
  emergencyCourierUse : Option EmergencyCourierUse298_3a := none
  logbookCompleteHG68_2_7 : Option Bool := none
  /-- `HG 1/2016 pct. 68(6)(b)-(c)`: whether the vehicle is used by an employee whose primary duties are
      sales or purchasing (distinguishing eligible employees from external contractors or occasional buyers). -/
  agentIsEmployeeWithPrimaryDutyHG68_6bc : Option Bool := none
  agentAlreadyHasExemptVehicle : Option Bool := none
  essentialForDirectPaidServiceHG68_6d : Option Bool := none
  abusivePracticeProvenHG68_5 : Bool := false
deriving DecidableEq, Repr

structure VehicleCap298Result where
  /-- `some false` = exempt/outside 50% cap (general rules apply); `some true` = 50% cap applies;
      `none` = additional evidence required or conflicting usage evidence detected. -/
  capApplies : Option Bool
  status : VehicleCapStatus298
  logbookRequired : Bool
deriving DecidableEq, Repr

/-- Detects contradictions between `emergencyCourierUse` and `usagePattern` (e.g. claiming zero-personal-use
    `emergencyCourierPlusOtherEconomicOnly` alongside `mixedBusinessAndPersonal`, or exclusive courier use
    alongside `employeeCommutingWithoutDiff` which `HG 68(4)` classifies as personal use). -/
private def hasUsageContradiction (usage : Option VehicleUsagePattern298)
    (emerg : Option EmergencyCourierUse298_3a) : Bool :=
  match emerg, usage with
  | some .exclusivelyEmergencySecurityCourier, some .mixedBusinessAndPersonal => true
  | some .exclusivelyEmergencySecurityCourier, some .employeeCommutingWithoutDiff => true
  | some .emergencyCourierPlusOtherEconomicOnly, some .mixedBusinessAndPersonal => true
  | some .emergencyCourierPlusOtherEconomicOnly, some .employeeCommutingWithoutDiff => true
  | some .includesPersonalUse, some .exclusiveBusinessNoCommuting => true
  | some .includesPersonalUse, some .employeeCommutingWithPublicDiff => true
  | _, _ => false

private def evalOrdinaryArt298 (usage : Option VehicleUsagePattern298) (logbook : Option Bool)
    (abusiveFallback : Bool) : VehicleCap298Result :=
  match usage with
  | none => ⟨none, .missingUsageEvidence, false⟩
  | some .mixedBusinessAndPersonal | some .employeeCommutingWithoutDiff =>
      ⟨some true, if abusiveFallback then .capped50PctAbusivePracticeHG68_5 else .capped50PctArt298_1, false⟩
  | some .exclusiveBusinessNoCommuting | some .employeeCommutingWithPublicDiff =>
      match logbook with
      | some true => ⟨some false, .exemptExclusiveBusinessUseArt298_1, true⟩
      | some false => ⟨some true, .capped50PctMissingLogbook, true⟩
      | none => ⟨none, .missingLogbookEvidence, true⟩

private def evalSingleCategory298 (f : VehicleCap298Facts) (cat : VehicleCategory298_3) : VehicleCap298Result :=
  match cat with
  | .none =>
      evalOrdinaryArt298 f.usagePattern f.logbookCompleteHG68_2_7 false
  | .emergencyInterventionHG68_6a1 | .securityProtectionLaw333HG68_6a2 | .courierParcelDeliveryHG68_6a3 =>
      match f.emergencyCourierUse with
      | none => ⟨none, .missingEmergencyUseEvidence, true⟩
      | some .includesPersonalUse => ⟨some true, .capped50PctArt298_1, false⟩
      | some .exclusivelyEmergencySecurityCourier =>
          match f.logbookCompleteHG68_2_7 with
          | some true => ⟨some false, .exemptArt298_3aExclusive, true⟩
          | some false => ⟨some true, .capped50PctMissingLogbook, true⟩
          | none => ⟨none, .missingLogbookEvidence, true⟩
      | some .emergencyCourierPlusOtherEconomicOnly =>
          match f.logbookCompleteHG68_2_7 with
          | some true => ⟨some false, .exemptArt298_3aPlusOtherEconomicHG68_5, true⟩
          | some false => ⟨some true, .capped50PctMissingLogbook, true⟩
          | none => ⟨none, .missingLogbookEvidence, true⟩
  | .salesAgent | .purchasingAgent =>
      if f.abusivePracticeProvenHG68_5 then
        evalOrdinaryArt298 f.usagePattern f.logbookCompleteHG68_2_7 true
      else match f.agentIsEmployeeWithPrimaryDutyHG68_6bc with
        | some false => evalOrdinaryArt298 f.usagePattern f.logbookCompleteHG68_2_7 false
        | none => ⟨none, .missingAgentEmployeePrimaryDutyEvidence, false⟩
        | some true =>
            match f.agentAlreadyHasExemptVehicle with
            | some false => ⟨some false, .exemptArt298_3bAgentSingleVehicle, false⟩
            | some true => evalOrdinaryArt298 f.usagePattern f.logbookCompleteHG68_2_7 false
            | none => ⟨none, .missingAgentSingleVehicleEvidence, false⟩
  | .paidServiceOrDrivingSchool =>
      if f.abusivePracticeProvenHG68_5 then
        evalOrdinaryArt298 f.usagePattern f.logbookCompleteHG68_2_7 true
      else match f.essentialForDirectPaidServiceHG68_6d with
        | some true => ⟨some false, .exemptArt298_3cToF, false⟩
        | some false => evalOrdinaryArt298 f.usagePattern f.logbookCompleteHG68_2_7 false
        | none => ⟨none, .missingPaidServiceEssentialityEvidence, false⟩
  | .paidPassengerOrTaxi | .rentalOrLeasingOut | .goodsForResale =>
      if f.abusivePracticeProvenHG68_5 then
        evalOrdinaryArt298 f.usagePattern f.logbookCompleteHG68_2_7 true
      else
        ⟨some false, .exemptArt298_3cToF, false⟩

/-- Evaluates `Art. 298(1)-(3)` and `HG 1/2016 Titlul VII pct. 68(1)-(7)`:
    - Direct vehicle attributability (`HG 68(1)`) and strict `> 3,500 kg` or `> 9` seats (`Art. 298(2)`);
    - Rejects contradictions between `emergencyCourierUse` and `usagePattern` (`.conflictingUsageEvidence`);
    - Evaluates primary ground, optional secondary ground, and ordinary `Art. 298(1)` exclusive business use
      together so any qualifying independent ground exempts the vehicle regardless of selection order;
    - Enforces `HG 68(6)(b)-(c)` employee & primary-duty requirement for sales/purchasing agents. -/
def evalArt298ExceptionAndCap (f : VehicleCap298Facts) : VehicleCap298Result :=
  if !f.expenseDirectlyAttributableToVehicle then
    ⟨some false, .outsideCapNotVehicleAttributableHG68_1, false⟩
  else if decide (art298MassLimitKg < f.maxAuthorizedMassKg) ||
          decide (art298SeatLimitInclDriver < f.seatCountInclDriver) then
    ⟨some false, .outsideCapPhysicalThresholdArt298_2, false⟩
  else if hasUsageContradiction f.usagePattern f.emergencyCourierUse then
    ⟨none, .conflictingUsageEvidence, false⟩
  else
    let primaryRes := evalSingleCategory298 f f.category
    let secondaryResOpt : Option VehicleCap298Result :=
      match f.secondaryCategory with
      | none | some .none => none
      | some cat2 => some (evalSingleCategory298 f cat2)
    let ordinaryExclusiveOk : Bool :=
      (f.usagePattern == some .exclusiveBusinessNoCommuting ||
       f.usagePattern == some .employeeCommutingWithPublicDiff) &&
      f.logbookCompleteHG68_2_7 == some true
    -- If ANY independent ground cleanly exempts (`capApplies == some false`), the vehicle is exempt!
    if primaryRes.capApplies == some false then
      primaryRes
    else match secondaryResOpt with
      | some secRes =>
          if secRes.capApplies == some false then
            secRes
          else if ordinaryExclusiveOk then
            ⟨some false, .exemptExclusiveBusinessUseArt298_1, true⟩
          else if primaryRes.capApplies.isNone then
            primaryRes
          else if secRes.capApplies.isNone then
            secRes
          else
            primaryRes
      | none =>
          if ordinaryExclusiveOk then
            ⟨some false, .exemptExclusiveBusinessUseArt298_1, true⟩
          else
            primaryRes

/-!
## 2. `Art. 298(1)-(4)` + `Arts. 282(6), 297, 299-301, 324` + `CPF 75` Vehicle VAT Deduction & Timing
-/

/-- Import VAT justification route under `Art. 299(1)(c)` vs `Art. 299(1)(d)` (`Art. 326(4)-(5)`). -/
inductive ImportVatEvidence299 where
  | ordinaryImportCustomsAndPaymentProofArt299_1c
  | deferredImportCustomsAndReturnSelfChargeArt299_1d
  | incompleteImportEvidence
deriving DecidableEq, Repr

/-- Specific special VAT scheme referenced by `Art. 282(6)(c)` (`Arts. 311, 312, 313`):
    - `secondHandMarginArt312`: dealer margin scheme (`Art. 312(10),(12)` bars separate VAT and buyer deduction);
    - `travelAgencyMarginArt311`: travel agency margin scheme (`Art. 311(8)` bars separate VAT on invoices);
    - `investmentGoldTaxedByOptionArt313`: investment gold taxed by option under `Art. 313(4)-(5)` (outside the
      margin-scheme deduction bar; unambiguously excluded from cash VAT under `Art. 282(6)(a)` when subject to
      `Art. 331(2)(h)` reverse charge, while `Art. 282(6)(c)` applicability to a normally taxed opted-out supply
      with an unregistered buyer is disputed and withheld via `.blocked (.disputed 28206)`). -/
inductive SpecialSchemeArt311To313 where
  | secondHandMarginArt312
  | travelAgencyMarginArt311
  | investmentGoldTaxedByOptionArt313
deriving DecidableEq, Repr

/-- One newly settled (not yet claimed in a prior VAT return) cash-VAT payment tranche (`Arts. 297(2)-(3), 301(3)`). -/
structure CashVatPaymentTranche298 where
  paymentDate : Date
  paidVatBani : Nat
deriving DecidableEq, Repr

private inductive ExerciseShareResolution298 where
  | missingPaymentEvidence
  | missingPaymentHistoryByYear
  | missingHg71_3Notification
  | resolved (deductibleNowBaseBani deniedLateBaseBani remainingUnpaidBani : Nat)
deriving DecidableEq, Repr

/-- Per-supply cash-VAT deferral applicability deriving `Art. 282(6)(a)-(d)`, `Art. 297(2)-(3)`,
    `Art. 324(13)`, and `HG 1/2016 pct. 67(6)` before applying buyer deferral. -/
def supplierCashVatAppliesToSupply (supplierInCashReg : Bool) (acqKind : AcquisitionKind)
    (affiliatedArt7_26 specialScheme311To313 errReg324_13 : Bool) : Bool :=
  match acqKind with
  | .standardDomestic =>
      supplierInCashReg && !affiliatedArt7_26 && !specialScheme311To313 && !errReg324_13
  | _ => false

def effectiveCashVatDeferral298 (supplierInCashReg buyerInCashReg : Bool) (acqKind : AcquisitionKind)
    (affiliatedArt7_26 specialScheme311To313 supErr324_13 buyErrGeneral324_13 : Bool) : Bool :=
  let supApplies := supplierCashVatAppliesToSupply supplierInCashReg acqKind
    affiliatedArt7_26 specialScheme311To313 supErr324_13
  let buyApplies := buyerInCashReg && !buyErrGeneral324_13
  buyerDeductionDeferredUntilPayment supApplies buyApplies acqKind

inductive VehicleDeductionStatus298 where
  | deductibleGeneralRulesArt298_4
  | deductibleMixedInvestmentArt300_5SubjectToArt305
  | deductibleCapped50PctArt298_1
  | deductibleViaArt324_9cPostCancellationHG67_12
  | alreadyFullyDeductedInPriorReturn
  | partiallyDeferredCashVatGeneralArt298_4
  | partiallyDeferredCashVatCapped50Pct
  | partiallyDeniedLateTrancheArt301_3
  | deferredNotYetExigibleArt297_1
  | deferredPendingDocumentArt299_301
  | deferredPendingPaymentArt297_2_3
  | deniedNotRegisteredArt316
  | deniedExcludedAllocationArt297
  | deniedZeroProRataArt300
  | deniedFraudRefusalArt297_8
  | deniedTravelAgencyMarginArt311_8
  | deniedMarginSchemeArt312_10
  | deniedTimeBarredArt301_2
  | deniedLateOver3YearsArt301_3
  | missingSpecialSchemeClassificationArt311To313
  | missingLateOver3YearsNotificationHG71_3
  | missingCashVatPaymentHistoryByYear
  | missingImportEvidenceArt299_1cd
  | needsArt298Evidence
  | conflictingUsageEvidence
  | conflictingSpecialSchemeVatArt311_312
  | conflictingInvestmentGoldReverseChargeArt331_2h
  | conflictingCashVatPaymentDates
  | missingProRataEvidence
  | missingCashVatPaymentEvidence
  | invalidDates
  | invalidProRataPct
  | conflictingPaidVatExceedsInvoice
  | conflictingPriorDeductionExceedsEligible
deriving DecidableEq, Repr

structure VehicleDeduction298Facts where
  inputVatBani : Nat
  capFacts : VehicleCap298Facts
  allocation : InputAllocation
  proRataPct : Option Nat := none
  /-- `Art. 300(5)`: taxpayer elects full deduction during a mixed-output investment in progress,
      subject to subsequent `Art. 305` adjustment upon first mixed use. -/
  isMixedInvestmentInProgressArt300_5 : Bool := false
  taxpayerRegisteredArt316 : Bool
  /-- `HG 1/2016 pct. 67(12)` & `Art. 324(9)(c)`: post-cancellation payment for a pre-cancellation
      cash-VAT purchase of goods not in stock at `Art. 316(11)(g)` deregistration. -/
  postCancellationArt316_11gNonStockPaymentHG67_12 : Bool := false
  /-- `Art. 297(8)`: tax authorities have established beyond doubt involvement in VAT fraud. -/
  fraudRefusalEstablishedArt297_8 : Bool := false
  acquisitionKind : AcquisitionKind := .standardDomestic
  importVatEvidenceArt299 : Option ImportVatEvidence299 := none
  supplierUsesCashVat : Bool := false
  supplierBuyerAffiliatedArt7_26 : Bool := false
  supplyUnderSpecialSchemeArt311To313 : Bool := false
  /-- Specific `Art. 311`, `Art. 312`, or `Art. 313` special scheme when `supplyUnderSpecialSchemeArt311To313 = true`. -/
  specialSchemeKindArt311To313 : Option SpecialSchemeArt311To313 := none
  supplierErroneouslyInCashVatRegisterArt324_13 : Bool := false
  buyerUsesCashVat : Bool := false
  buyerErroneouslyInCashVatRegisterGeneralRulesArt324_13 : Bool := false
  /-- Cumulative VAT settled to the supplier up to `returnFilingDate` (`Arts. 297(2)-(3)`, `HG 67(8)-(11)`). -/
  cumulativePaidVatBani : Option Nat := none
  /-- Invoice VAT base already exercised in earlier VAT returns (prevents double-counting across returns). -/
  previouslyClaimedVatBaseBani : Nat := 0
  /-- Date of the payment settling the newly claimed share (determines entitlement year for deferred cash VAT). -/
  latestPaymentDate : Option Date := none
  /-- Confirmation that ALL newly claimed cash-VAT was settled in `latestPaymentDate`'s calendar year
      (required when `vatExigibleDate.year + 3 < returnFilingDate.year` and `unclaimedPaymentTranches` is empty). -/
  allNewlyClaimedSettledInLatestPaymentYear : Option Bool := none
  /-- Optional per-payment breakdown of newly settled (not yet claimed) cash-VAT tranches by payment date,
      allowing multi-year settlement histories to deny `> 3`-year tranches while preserving timely tranches. -/
  unclaimedPaymentTranches : Option (List CashVatPaymentTranche298) := none
  vatExigibleDate : Date
  formalitiesMetDay : Option Day := none
  returnFilingDate : Date
  prescriptionEndDay : Day
  correctionInvoiceReceived : Option Date := none
  /-- `HG 1/2016 pct. 71(3)`: registered-mail notification sent to ANAF for > 3-year late deduction. -/
  hg71_3RegisteredMailNotificationSent : Option Bool := none
  /-- `HG 1/2016 pct. 71(3)`: copies of invoices/supporting documents attached to the notification. -/
  hg71_3SupportingCopiesAttached : Option Bool := none
deriving DecidableEq, Repr

structure VehicleDeduction298Result where
  status : VehicleDeductionStatus298
  capStatus : VehicleCapStatus298
  cashVatDeferralApplies : Bool
  deductibleNowBani : Option Rat
  deferredPendingPaymentBani : Option Rat
  nonDeductibleCap50Bani : Option Rat
deriving DecidableEq, Repr

/-- `Art. 298(1)-(4)` + `Arts. 282(6), 297, 299-301, 324, 501` + `HG 1/2016 pct. 67, 68, 71` + `CPF 75`
    vehicle input VAT evaluator:
    - Blocks pre-2016 dates (`< 2016-01-01`) for historical text under `Art. 501`;
    - Adjusts the `Art. 301(2)` 12-month correction-invoice cutoff to the first working day via
      `art301CorrectionExpiryVerdict` (`CPF 75` & `CPC 181(1) pct. 3, (2)`);
    - Derives per-supply cash-VAT deferral (`Art. 282(6)(c)-(d)`, `Art. 324(13)`, `HG 67(6),(8)`), tracks
      cumulative settlements minus prior-return claims, and uses payment year for deferred entitlement;
    - Distinguishes `Art. 299(1)(c)` vs `(d)` import evidence, `Art. 300(5)` mixed investments,
      `Art. 297(8)` fraud refusal, `HG 67(12)` / `Art. 324(9)(c)` post-cancellation payments, and `HG 71(3)`
      notification evidence. -/
def evalArt298VehicleDeduction (f : VehicleDeduction298Facts) : Verdict VehicleDeduction298Result :=
  let capRes := evalArt298ExceptionAndCap f.capFacts
  let cashDeferred := effectiveCashVatDeferral298
    f.supplierUsesCashVat f.buyerUsesCashVat f.acquisitionKind
    f.supplierBuyerAffiliatedArt7_26 f.supplyUnderSpecialSchemeArt311To313
    f.supplierErroneouslyInCashVatRegisterArt324_13 f.buyerErroneouslyInCashVatRegisterGeneralRulesArt324_13
  let corrInvalid :=
    match f.correctionInvoiceReceived with
    | none => false
    | some d => !d.valid
  let payDateInvalid :=
    match f.latestPaymentDate with
    | none => false
    | some d => !d.valid
  let tranches : List CashVatPaymentTranche298 := f.unclaimedPaymentTranches.getD []
  let trancheDateInvalid :=
    tranches.any (fun t => !t.paymentDate.valid)
  let totalAllTranches :=
    tranches.foldl (fun acc t => acc + t.paidVatBani) 0
  let tranchesByReturn :=
    tranches.filter (fun t => decide (t.paymentDate.serial ≤ f.returnFilingDate.serial))
  let totalTranchesByReturn :=
    tranchesByReturn.foldl (fun acc t => acc + t.paidVatBani) 0
  let trancheMismatchWithCumPaid : Bool :=
    !tranches.isEmpty &&
    match f.cumulativePaidVatBani with
    | none => false
    | some cp => cp != f.previouslyClaimedVatBaseBani + totalTranchesByReturn
  let posTranchesByReturn := tranchesByReturn.filter (fun t => 0 < t.paidVatBani)
  let posAllTranches := tranches.filter (fun t => 0 < t.paidVatBani)
  let trancheDateConflict : Bool :=
    !tranches.isEmpty &&
    (let latestDateMismatch : Bool :=
       match f.latestPaymentDate with
       | none => false
       | some lpd =>
           if !posTranchesByReturn.isEmpty then
             let maxInPeriodSerial := posTranchesByReturn.foldl (fun acc t => max acc t.paymentDate.serial) 0
             lpd.serial != maxInPeriodSerial
           else if !posAllTranches.isEmpty then
             let maxAllSerial := posAllTranches.foldl (fun acc t => max acc t.paymentDate.serial) 0
             lpd.serial != maxAllSerial
           else false
     let singleYearFlagMismatch : Bool :=
       match f.allNewlyClaimedSettledInLatestPaymentYear with
       | none => false
       | some flag =>
           if !posTranchesByReturn.isEmpty then
             let maxInPeriodYear := posTranchesByReturn.foldl (fun acc t => max acc t.paymentDate.year) 0
             let allSameMaxYear := posTranchesByReturn.all (fun t => t.paymentDate.year == maxInPeriodYear)
             flag != allSameMaxYear
           else false
     latestDateMismatch || singleYearFlagMismatch)
  -- `Art. 298` is tested on the day the tax becomes chargeable, before any other date or fact.
  if f.vatExigibleDate.valid && f.vatExigibleDate.serial < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else if !f.vatExigibleDate.valid || !f.returnFilingDate.valid || corrInvalid || payDateInvalid || trancheDateInvalid then
    .value ⟨.invalidDates, capRes.status, cashDeferred, none, none, none⟩
  else if f.allocation == .mixedUseProRata &&
          (match f.proRataPct with | some p => decide (100 < p) | none => false) then
    .value ⟨.invalidProRataPct, capRes.status, cashDeferred, none, none, none⟩
  else if cashDeferred && trancheDateConflict then
    .value ⟨.conflictingCashVatPaymentDates, capRes.status, cashDeferred, none, none, none⟩
  else if cashDeferred &&
          ((match f.cumulativePaidVatBani with | some p => decide (f.inputVatBani < p) | none => false) ||
           (!tranches.isEmpty &&
            decide (f.inputVatBani < f.previouslyClaimedVatBaseBani + totalAllTranches)) ||
           trancheMismatchWithCumPaid) then
    .value ⟨.conflictingPaidVatExceedsInvoice, capRes.status, cashDeferred, none, none, none⟩
  else if decide (f.inputVatBani < f.previouslyClaimedVatBaseBani) ||
          (cashDeferred &&
           (match f.cumulativePaidVatBani with
            | some p => decide (p < f.previouslyClaimedVatBaseBani)
            | none => false)) then
    .value ⟨.conflictingPriorDeductionExceedsEligible, capRes.status, cashDeferred, none, none, none⟩
  else if !f.supplyUnderSpecialSchemeArt311To313 && f.specialSchemeKindArt311To313.isSome then
    .value ⟨.conflictingSpecialSchemeVatArt311_312, capRes.status, false, none, none, none⟩
  else if f.supplyUnderSpecialSchemeArt311To313 && f.specialSchemeKindArt311To313.isNone then
    .value ⟨.missingSpecialSchemeClassificationArt311To313, capRes.status, false, none, none, none⟩
  else if f.supplyUnderSpecialSchemeArt311To313 &&
          f.specialSchemeKindArt311To313 == some .travelAgencyMarginArt311 then
    if 0 < f.inputVatBani then
      .value ⟨.conflictingSpecialSchemeVatArt311_312, capRes.status, false, none, none, none⟩
    else
      .value ⟨.deniedTravelAgencyMarginArt311_8, capRes.status, false, some 0, some 0, some 0⟩
  else if f.supplyUnderSpecialSchemeArt311To313 &&
          f.specialSchemeKindArt311To313 == some .secondHandMarginArt312 then
    if 0 < f.inputVatBani then
      .value ⟨.conflictingSpecialSchemeVatArt311_312, capRes.status, false, none, none, none⟩
    else
      .value ⟨.deniedMarginSchemeArt312_10, capRes.status, false, some 0, some 0, some 0⟩
  else if f.supplyUnderSpecialSchemeArt311To313 &&
          f.specialSchemeKindArt311To313 == some .investmentGoldTaxedByOptionArt313 &&
          f.acquisitionKind == .standardDomestic &&
          (f.taxpayerRegisteredArt316 || f.postCancellationArt316_11gNonStockPaymentHG67_12) then
    -- Arts. 282(3^1), 313(4)-(5), 331(1),(2)(h), 297(3): domestic opted investment gold between Art. 316
    -- registered parties is subject to mandatory reverse charge, incompatible with standardDomestic cash-VAT wait.
    .value ⟨.conflictingInvestmentGoldReverseChargeArt331_2h, capRes.status, false, none, none, none⟩
  else if f.fraudRefusalEstablishedArt297_8 then
    .value ⟨.deniedFraudRefusalArt297_8, capRes.status, false, some 0, some 0, some 0⟩
  else if f.supplyUnderSpecialSchemeArt311To313 &&
          f.specialSchemeKindArt311To313 == some .investmentGoldTaxedByOptionArt313 &&
          f.acquisitionKind == .standardDomestic &&
          f.supplierUsesCashVat && !f.supplierBuyerAffiliatedArt7_26 &&
          !f.supplierErroneouslyInCashVatRegisterArt324_13 &&
          !(f.buyerUsesCashVat && !f.buyerErroneouslyInCashVatRegisterGeneralRulesArt324_13) then
    -- Art. 282(6)(c) vs Art. 313(4)-(5),(7): whether supplier cash VAT applies to an opted-out normal-regime
    -- investment-gold supply where buyer is unregistered under Art. 316 is disputed -> withhold cashVatDeferralApplies!
    .blocked (.disputed 28206)
  else if !f.taxpayerRegisteredArt316 && !(cashDeferred && f.postCancellationArt316_11gNonStockPaymentHG67_12) then
    .value ⟨.deniedNotRegisteredArt316, capRes.status, cashDeferred, some 0, some 0, some 0⟩
  else if f.allocation == .exemptNoDeductArt292 ||
          f.allocation == .nonDeductAlcoholTobacco ||
          f.allocation == .passThroughDisbursement then
    .value ⟨.deniedExcludedAllocationArt297, capRes.status, false, some 0, some 0, some 0⟩
  else if decide (f.returnFilingDate.serial < f.vatExigibleDate.serial) then
    .value ⟨.deferredNotYetExigibleArt297_1, capRes.status, cashDeferred, some 0, some 0, some 0⟩
  else
    let generalPctOpt : Option Nat :=
      match f.allocation with
      | .taxableOrZeroRated => some 100
      | .mixedUseProRata =>
          if f.isMixedInvestmentInProgressArt300_5 then some 100 else f.proRataPct
      | _ => some 0
    match generalPctOpt with
    | none =>
        .value ⟨.missingProRataEvidence, capRes.status, cashDeferred, none, none, none⟩
    | some pct =>
        -- HG 1/2016 pct. 67(8): deferral applies ONLY to otherwise deductible VAT; at 0% pro rata, never defer or request payment!
        if pct == 0 then
          .value ⟨.deniedZeroProRataArt300, capRes.status, false, some 0, some 0, some 0⟩
        else
          let windowVerdict : Verdict Bool :=
            match f.correctionInvoiceReceived with
            | none => .value (decide (f.returnFilingDate.serial ≤ f.prescriptionEndDay))
            | some c =>
                match art301CorrectionExpiryVerdict c with
                | .blocked b => .blocked b
                | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                | .value cutoff =>
                    .value (decide (c.serial ≤ f.returnFilingDate.serial ∧ f.returnFilingDate.serial ≤ cutoff))
          match windowVerdict with
          | .blocked b => .blocked b
          | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
          | .value false =>
              .value ⟨.deniedTimeBarredArt301_2, capRes.status, cashDeferred, some 0, some 0, some 0⟩
          | .value true =>
              let importDocCheck : Option VehicleDeductionStatus298 :=
                if f.acquisitionKind != .importOfGoods then none
                else match f.importVatEvidenceArt299 with
                  | none => some .missingImportEvidenceArt299_1cd
                  | some .incompleteImportEvidence => some .deferredPendingDocumentArt299_301
                  | some .ordinaryImportCustomsAndPaymentProofArt299_1c
                  | some .deferredImportCustomsAndReturnSelfChargeArt299_1d => none
              match importDocCheck with
              | some .missingImportEvidenceArt299_1cd =>
                  .value ⟨.missingImportEvidenceArt299_1cd, capRes.status, cashDeferred, none, none, none⟩
              | some st =>
                  .value ⟨st, capRes.status, cashDeferred, some 0, some 0, some 0⟩
              | none =>
                  let formalitiesOk : Bool :=
                    f.formalitiesMetDay.any (fun d => decide (d ≤ f.returnFilingDate.serial))
                  if !formalitiesOk then
                    .value ⟨.deferredPendingDocumentArt299_301, capRes.status, cashDeferred, some 0, some 0, some 0⟩
                  else
                    -- Resolve newly exercised timely vs >3-year late shares and remaining unpaid VAT base.
                    -- HG 1/2016 pct. 71(3) applies STRICTLY to a newly exercised share (never to unpaid/already-claimed VAT).
                    let hg71NotifSatisfied : Bool :=
                      f.hg71_3RegisteredMailNotificationSent == some true &&
                      f.hg71_3SupportingCopiesAttached == some true
                    let hg71NotifFailed : Bool :=
                      f.hg71_3RegisteredMailNotificationSent == some false ||
                      f.hg71_3SupportingCopiesAttached == some false
                    let shareRes : ExerciseShareResolution298 :=
                      if cashDeferred then
                        if !tranches.isEmpty then
                          let remainingUnpaid :=
                            f.inputVatBani - (f.previouslyClaimedVatBaseBani + totalTranchesByReturn)
                          let (timelyBani, lateBani) :=
                            tranchesByReturn.foldl (fun (tim, lat) t =>
                              let effYr :=
                                if f.vatExigibleDate.year ≤ t.paymentDate.year then t.paymentDate.year
                                else f.vatExigibleDate.year
                              if decide (effYr + 3 < f.returnFilingDate.year) then
                                (tim, lat + t.paidVatBani)
                              else
                                (tim + t.paidVatBani, lat)) (0, 0)
                          if lateBani == 0 then
                            .resolved timelyBani 0 remainingUnpaid
                          else if hg71NotifSatisfied then
                            .resolved (timelyBani + lateBani) 0 remainingUnpaid
                          else if hg71NotifFailed then
                            .resolved timelyBani lateBani remainingUnpaid
                          else
                            .missingHg71_3Notification
                        else
                          match f.cumulativePaidVatBani with
                          | none => .missingPaymentEvidence
                          | some cumPaid =>
                              let paymentAfterReturn : Bool :=
                                match f.latestPaymentDate with
                                | some pd => decide (f.returnFilingDate.serial < pd.serial)
                                | none => false
                              let newlyEligibleBani :=
                                if paymentAfterReturn then 0
                                else cumPaid - f.previouslyClaimedVatBaseBani
                              let remainingUnpaidBani :=
                                if paymentAfterReturn then f.inputVatBani - f.previouslyClaimedVatBaseBani
                                else f.inputVatBani - cumPaid
                              if newlyEligibleBani == 0 then
                                .resolved 0 0 remainingUnpaidBani
                              else if !decide (f.vatExigibleDate.year + 3 < f.returnFilingDate.year) then
                                .resolved newlyEligibleBani 0 remainingUnpaidBani
                              else if hg71NotifSatisfied then
                                .resolved newlyEligibleBani 0 remainingUnpaidBani
                              else match f.latestPaymentDate with
                                | none => .missingPaymentEvidence
                                | some pd =>
                                    let effYr :=
                                      if f.vatExigibleDate.year ≤ pd.year then pd.year
                                      else f.vatExigibleDate.year
                                    if decide (effYr + 3 < f.returnFilingDate.year) then
                                      if hg71NotifFailed then
                                        .resolved 0 newlyEligibleBani remainingUnpaidBani
                                      else
                                        .missingHg71_3Notification
                                    else if f.allNewlyClaimedSettledInLatestPaymentYear == some true then
                                      .resolved newlyEligibleBani 0 remainingUnpaidBani
                                    else
                                      .missingPaymentHistoryByYear
                      else
                        let newlyEligibleBani := f.inputVatBani - f.previouslyClaimedVatBaseBani
                        if newlyEligibleBani == 0 then
                          .resolved 0 0 0
                        else if !decide (f.vatExigibleDate.year + 3 < f.returnFilingDate.year) then
                          .resolved newlyEligibleBani 0 0
                        else if hg71NotifSatisfied then
                          .resolved newlyEligibleBani 0 0
                        else if hg71NotifFailed then
                          .resolved 0 newlyEligibleBani 0
                        else
                          .missingHg71_3Notification
                    match shareRes with
                    | .missingPaymentEvidence =>
                        .value ⟨.missingCashVatPaymentEvidence, capRes.status, cashDeferred, none, none, none⟩
                    | .missingPaymentHistoryByYear =>
                        .value ⟨.missingCashVatPaymentHistoryByYear, capRes.status, cashDeferred, none, none, none⟩
                    | .missingHg71_3Notification =>
                        .value ⟨.missingLateOver3YearsNotificationHG71_3, capRes.status, cashDeferred, none, none, none⟩
                    | .resolved dedNowBaseBani deniedLateBaseBani remainingUnpaidBani =>
                        match capRes.capApplies with
                        | none =>
                            let st :=
                              if capRes.status == .conflictingUsageEvidence then .conflictingUsageEvidence
                              else .needsArt298Evidence
                            .value ⟨st, capRes.status, cashDeferred, none, none, none⟩
                        | some capped =>
                            let genNow : Rat := (dedNowBaseBani : Rat) * (pct : Rat) / 100
                            let genDef : Rat := (remainingUnpaidBani : Rat) * (pct : Rat) / 100
                            let isPostCancel : Bool :=
                              !f.taxpayerRegisteredArt316 && cashDeferred &&
                              f.postCancellationArt316_11gNonStockPaymentHG67_12
                            let isMixedInv : Bool :=
                              f.allocation == .mixedUseProRata && f.isMixedInvestmentInProgressArt300_5
                            let dedNow := if capped then genNow / 2 else genNow
                            let defPay := if capped then genDef / 2 else genDef
                            let capLost := if capped then (genNow + genDef) / 2 else 0
                            let st : VehicleDeductionStatus298 :=
                              if 0 < deniedLateBaseBani && dedNowBaseBani == 0 then
                                .deniedLateOver3YearsArt301_3
                              else if 0 < deniedLateBaseBani && 0 < dedNowBaseBani then
                                .partiallyDeniedLateTrancheArt301_3
                              else if dedNowBaseBani == 0 && remainingUnpaidBani == 0 then
                                .alreadyFullyDeductedInPriorReturn
                              else if dedNowBaseBani == 0 && 0 < remainingUnpaidBani then
                                .deferredPendingPaymentArt297_2_3
                              else if isPostCancel then
                                .deductibleViaArt324_9cPostCancellationHG67_12
                              else if 0 < remainingUnpaidBani then
                                if capped then .partiallyDeferredCashVatCapped50Pct
                                else .partiallyDeferredCashVatGeneralArt298_4
                              else if capped then
                                .deductibleCapped50PctArt298_1
                              else if isMixedInv then
                                .deductibleMixedInvestmentArt300_5SubjectToArt305
                              else
                                .deductibleGeneralRulesArt298_4
                            .value ⟨st, capRes.status, cashDeferred, some dedNow, some defPay, some capLost⟩

/-!
## 3. Kernel-Verified Theorems & Counterexample Proofs
-/

/-- **Universal `Art. 298(2)` Threshold Theorem**:
    Strictly exceeding `3,500 kg` OR strictly exceeding `9` seats (incl. driver) ALWAYS removes the 50% cap
    whenever the expense is vehicle-attributable. -/
theorem art298_2_strict_thresholds (f : VehicleCap298Facts)
    (hAttr : f.expenseDirectlyAttributableToVehicle = true)
    (hExceed : art298MassLimitKg < f.maxAuthorizedMassKg ∨ art298SeatLimitInclDriver < f.seatCountInclDriver) :
    (evalArt298ExceptionAndCap f).capApplies = some false ∧
    (evalArt298ExceptionAndCap f).status = .outsideCapPhysicalThresholdArt298_2 := by
  unfold evalArt298ExceptionAndCap
  have hBool : (decide (art298MassLimitKg < f.maxAuthorizedMassKg) ||
                decide (art298SeatLimitInclDriver < f.seatCountInclDriver)) = true := by
    rcases hExceed with hM | hS
    · simp [hM]
    · simp [hS]
  simp [hAttr, hBool]

/-- **Universal `HG 1/2016 pct. 68(5)` Non-Contradictory `Art. 298(3)(a)` Exemption Theorem**:
    Every covered `Art. 298(3)(a)` category (emergency intervention, Law 333/2003 security/protection, or
    parcel/letter courier) with `≤ 3,500 kg`, `≤ 9` seats, vehicle-attributable expense, any non-contradictory
    `usagePattern` (`none`, `exclusiveBusinessNoCommuting`, or `employeeCommutingWithPublicDiff`),
    `emergencyCourierPlusOtherEconomicOnly`, and a complete logbook is universally exempt from the 50% cap. -/
theorem art298_3a_hg68_5_universal (f : VehicleCap298Facts)
    (hAttr : f.expenseDirectlyAttributableToVehicle = true)
    (hMass : ¬ art298MassLimitKg < f.maxAuthorizedMassKg)
    (hSeat : ¬ art298SeatLimitInclDriver < f.seatCountInclDriver)
    (hCat : f.category = .emergencyInterventionHG68_6a1 ∨
            f.category = .securityProtectionLaw333HG68_6a2 ∨
            f.category = .courierParcelDeliveryHG68_6a3)
    (hNoConflict : f.usagePattern = none ∨
                   f.usagePattern = some .exclusiveBusinessNoCommuting ∨
                   f.usagePattern = some .employeeCommutingWithPublicDiff)
    (hUse : f.emergencyCourierUse = some .emergencyCourierPlusOtherEconomicOnly)
    (hLog : f.logbookCompleteHG68_2_7 = some true) :
    (evalArt298ExceptionAndCap f).capApplies = some false ∧
    (evalArt298ExceptionAndCap f).status = .exemptArt298_3aPlusOtherEconomicHG68_5 := by
  unfold evalArt298ExceptionAndCap evalSingleCategory298 hasUsageContradiction
  rcases hCat with hC | hC | hC <;> rcases hNoConflict with hU | hU | hU <;>
    simp [hAttr, hMass, hSeat, hC, hU, hUse, hLog]

/-- **Closed Counterexample & Boundary Proofs (All Review & Re-Review Findings)**:
    Verifies every exact counterexample cited in independent review and re-review:
    1. Multi-return cash VAT (June 400 + July 600 -> 600 now, 0 deferred; paid June, invoice July 5 -> 1,000 now on July 31);
    2. Affiliated cash-VAT supplier (`Art. 282(6)(d)` & `HG 67(6)`) -> 1,000 now for non-cash buyer; 0% pro rata never defers;
    3. Saturday correction expiry (`2026-07-17` -> Mon `2027-07-19` passes, Tue `2027-07-20` fails),
       out-of-calendar correction (`2023-01-02` -> `2024-01-03`) blocks identically on both `canClaimDeduction301` and
       `evalArt298VehicleDeduction`, and confirmed 2030 first payment passes without `HG 71(3)` notification;
    4. Conflicting courier+mixed/commuting rejected; courier+paid-taxi exempt; purchasing agent missing primary-duty blocked;
    5. Retained `evalAgentFleetVehicleInputVat`: same-car grouping, `agent-other-1/2/None` (both orders), and
       `agent-both-capped-None` (both orders -> 1,000);
    6. Pre-2016 blocks (`Art. 501`), `Art. 299(1)(c)-(d)` import evidence, `Art. 300(5)` mixed investment,
       `Art. 297(8)` fraud refusal, `HG 67(12)` post-cancellation, `Art. 312(10),(12)` margin-scheme bar/conflict,
       and `HG 71(3)` empty-claim + multi-year tranche preservation (`400` in 2026 denied, `600` in 2030 preserved). -/
theorem art298_review_counterexamples_verified :
    let exDate : Date := ⟨2026, 6, 15⟩
    let filJune : Date := ⟨2026, 6, 30⟩
    let filJuly : Date := ⟨2026, 7, 31⟩
    let prescEnd : Day := ymd 2031 12 31
    let taxiCap : VehicleCap298Facts := {
      maxAuthorizedMassKg := 3500, seatCountInclDriver := 9, category := .paidPassengerOrTaxi
    }
    -- 1a. Multi-return cash VAT: June 400 -> 400 now, 600 deferred; July cum 1000 prev 400 -> 600 now, 0 deferred!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 40000, previouslyClaimedVatBaseBani := 0,
        latestPaymentDate := some ⟨2026, 6, 20⟩,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.partiallyDeferredCashVatGeneralArt298_4, .exemptArt298_3cToF, true, some 40000, some 60000, some 0⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, previouslyClaimedVatBaseBani := 40000,
        latestPaymentDate := some ⟨2026, 7, 10⟩,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJuly, prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, true, some 60000, some 0, some 0⟩) ∧
    -- 1b. Paid 1000 in June, invoice received July 5, 0 paid in July -> July 31 gets 1000 now, 0 deferred!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, previouslyClaimedVatBaseBani := 0,
        latestPaymentDate := some ⟨2026, 6, 20⟩,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 7 5),
        returnFilingDate := filJuly, prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, true, some 100000, some 0, some 0⟩) ∧
    -- 2a. Affiliated cash-VAT supplier (Art. 282(6)(d) & HG 67(6)), non-cash buyer, unpaid -> 1000 now!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, supplierUsesCashVat := true,
        supplierBuyerAffiliatedArt7_26 := true, buyerUsesCashVat := false,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, false, some 100000, some 0, some 0⟩) ∧
    -- 2b. 0% pro rata with cash VAT and missing payment -> deniedZeroProRataArt300 (never asks for payment!)
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .mixedUseProRata,
        proRataPct := some 0, taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.deniedZeroProRataArt300, .exemptArt298_3cToF, false, some 0, some 0, some 0⟩) ∧
    -- 3a. Correction received 2026-07-17 (nominal Sat 2027-07-17): Mon 2027-07-19 PASSES, Tue 2027-07-20 FAILS!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 7 17), returnFilingDate := ⟨2027, 7, 19⟩,
        prescriptionEndDay := ymd 2026 12 31, correctionInvoiceReceived := some ⟨2026, 7, 17⟩
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, false, some 100000, some 0, some 0⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 7 17), returnFilingDate := ⟨2027, 7, 20⟩,
        prescriptionEndDay := ymd 2026 12 31, correctionInvoiceReceived := some ⟨2026, 7, 17⟩
      } = .value ⟨.deniedTimeBarredArt301_2, .exemptArt298_3cToF, false, some 0, some 0, some 0⟩) ∧
    (canClaimDeduction301 true exDate (some (ymd 2026 7 17)) ⟨2027, 7, 19⟩
      (ymd 2026 12 31) (some ⟨2026, 7, 17⟩) false = .value true) ∧
    (canClaimDeduction301 true exDate (some (ymd 2026 7 17)) ⟨2027, 7, 20⟩
      (ymd 2026 12 31) (some ⟨2026, 7, 17⟩) false = .value false) ∧
    -- 3b. Item D (bool-ny24-3): 2023-01-02 correction -> 2024-01-03 blocks on both routes (never silent false!):
    --     the vehicle route on the 2022 chargeability before coverage, `canClaimDeduction301` on the holiday table
    (canClaimDeduction301 true ⟨2022, 6, 15⟩ (some (ymd 2023 1 2)) ⟨2024, 1, 3⟩
      (ymd 2023 12 31) (some ⟨2023, 1, 2⟩) false = .blocked (.missing [.historicalText 139 1])) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, vatExigibleDate := ⟨2022, 6, 15⟩,
        formalitiesMetDay := some (ymd 2023 1 2), returnFilingDate := ⟨2024, 1, 3⟩,
        prescriptionEndDay := ymd 2023 12 31, correctionInvoiceReceived := some ⟨2023, 1, 2⟩
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    -- 3c. Confirmed first payment in Jan 2030 passes without HG 71(3) notification!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, latestPaymentDate := some ⟨2030, 1, 15⟩,
        allNewlyClaimedSettledInLatestPaymentYear := some true,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 1, 31⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, true, some 100000, some 0, some 0⟩) ∧
    -- 4a. Contradictory courier+mixed/commuting rejected; courier+paid-taxi exempt; purchasing agent missing primary-duty blocked
    ((evalArt298ExceptionAndCap {
        maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
        category := .courierParcelDeliveryHG68_6a3,
        usagePattern := some .mixedBusinessAndPersonal,
        emergencyCourierUse := some .emergencyCourierPlusOtherEconomicOnly,
        logbookCompleteHG68_2_7 := some true
      }) = ⟨none, .conflictingUsageEvidence, false⟩) ∧
    ((evalArt298ExceptionAndCap {
        maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
        category := .courierParcelDeliveryHG68_6a3,
        usagePattern := some .employeeCommutingWithoutDiff,
        emergencyCourierUse := some .exclusivelyEmergencySecurityCourier,
        logbookCompleteHG68_2_7 := some true
      }) = ⟨none, .conflictingUsageEvidence, false⟩) ∧
    ((evalArt298ExceptionAndCap {
        maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
        category := .courierParcelDeliveryHG68_6a3,
        secondaryCategory := some .paidPassengerOrTaxi,
        usagePattern := some .mixedBusinessAndPersonal,
        emergencyCourierUse := some .includesPersonalUse,
        abusivePracticeProvenHG68_5 := false
      }) = ⟨some false, .exemptArt298_3cToF, false⟩) ∧
    ((evalArt298ExceptionAndCap {
        maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
        category := .purchasingAgent,
        agentIsEmployeeWithPrimaryDutyHG68_6bc := none,
        agentAlreadyHasExemptVehicle := some false
      }) = ⟨none, .missingAgentEmployeePrimaryDutyEvidence, false⟩) ∧
    -- 5. Item A: fleet same-car grouping, agent-other-1/2/None (both orders), agent-both-capped-None (both orders)!
    (let c1 : VehicleVatFacts := {
       vehicleId := 1, inputVatBani := 100000, maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
       exception := .salesPurchasingAgent, exclusiveBusinessUse := some false,
       documentHeldArt299 := some true, proRataPct := some 100
     }
     let c2Claim : VehicleVatFacts := { c1 with vehicleId := 2, agentAlreadyHasExemptVehicle := some false }
     let c1Cap : VehicleVatFacts := { c1 with agentAlreadyHasExemptVehicle := some true }
     let c2Cap : VehicleVatFacts := { c1 with vehicleId := 2, agentAlreadyHasExemptVehicle := some true }
     evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(some 1, c1), (some 1, c1)] = .value 200000 ∧
     evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(some 1, c1), (some 1, c2Claim)] = .value 150000 ∧
     evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(some 1, c1), (some 2, c2Claim)] = .value 200000 ∧
     evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(some 1, c1), (none, c2Claim)] =
       .blocked (.missing [fkArt298AgentSingleVehicle]) ∧
     evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(none, c2Claim), (some 1, c1)] =
       .blocked (.missing [fkArt298AgentSingleVehicle]) ∧
     evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(none, c1Cap), (none, c2Cap)] = .value 100000 ∧
     evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(none, c2Cap), (none, c1Cap)] = .value 100000 ∧
     evalAgentFleetVehicleInputVat (ymd 2026 6 15)
       [(none, { c1 with agentAlreadyHasExemptVehicle := some false }), (none, c2Claim)] =
       .blocked (.missing [fkArt298AgentSingleVehicle])) ∧
    -- 6a. Before coverage, import evidence (Art. 299(1)(c)-(d)), Art. 300(5), Art. 297(8) fraud, HG 67(12)
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, vatExigibleDate := ⟨2015, 1, 15⟩,
        formalitiesMetDay := some (ymd 2015 1 15), returnFilingDate := ⟨2015, 1, 31⟩,
        prescriptionEndDay := ymd 2020 12 31
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, acquisitionKind := .importOfGoods,
        importVatEvidenceArt299 := none, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 6 15), returnFilingDate := filJune,
        prescriptionEndDay := prescEnd
      } = .value ⟨.missingImportEvidenceArt299_1cd, .exemptArt298_3cToF, false, none, none, none⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, fraudRefusalEstablishedArt297_8 := true,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.deniedFraudRefusalArt297_8, .exemptArt298_3cToF, false, some 0, some 0, some 0⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .mixedUseProRata,
        proRataPct := some 60, isMixedInvestmentInProgressArt300_5 := true,
        taxpayerRegisteredArt316 := true, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 6 15), returnFilingDate := filJune,
        prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleMixedInvestmentArt300_5SubjectToArt305, .exemptArt298_3cToF, false, some 100000, some 0, some 0⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := false, postCancellationArt316_11gNonStockPaymentHG67_12 := true,
        buyerUsesCashVat := true, cumulativePaidVatBani := some 100000,
        latestPaymentDate := some ⟨2026, 6, 20⟩, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 6 15), returnFilingDate := filJune,
        prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleViaArt324_9cPostCancellationHG67_12, .exemptArt298_3cToF, true, some 100000, some 0, some 0⟩) ∧
    -- 6b. Item B: margin-scheme Art. 312(10),(12) bars positive VAT input & combined flag asks for classification
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, supplierUsesCashVat := true,
        supplyUnderSpecialSchemeArt311To313 := true,
        specialSchemeKindArt311To313 := some .secondHandMarginArt312,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.conflictingSpecialSchemeVatArt311_312, .exemptArt298_3cToF, false, none, none, none⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 0, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, supplierUsesCashVat := true,
        supplyUnderSpecialSchemeArt311To313 := true,
        specialSchemeKindArt311To313 := some .secondHandMarginArt312,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.deniedMarginSchemeArt312_10, .exemptArt298_3cToF, false, some 0, some 0, some 0⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, supplierUsesCashVat := true,
        supplyUnderSpecialSchemeArt311To313 := true, specialSchemeKindArt311To313 := none,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.missingSpecialSchemeClassificationArt311To313, .exemptArt298_3cToF, false, none, none, none⟩) ∧
    -- 6c. Item C: HG 71(3) empty-claim (y-unpaid-no, old-no-new, y-stale-no) & multi-year tranches (400 in 2026 denied, 600 in 2030 preserved)
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 0, previouslyClaimedVatBaseBani := 0,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 1, 31⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.deferredPendingPaymentArt297_2_3, .exemptArt298_3cToF, true, some 0, some 100000, some 0⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 40000, previouslyClaimedVatBaseBani := 40000,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 1, 31⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.deferredPendingPaymentArt297_2_3, .exemptArt298_3cToF, true, some 0, some 60000, some 0⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, previouslyClaimedVatBaseBani := 100000,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 1, 31⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.alreadyFullyDeductedInPriorReturn, .exemptArt298_3cToF, true, some 0, some 0, some 0⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, previouslyClaimedVatBaseBani := 0,
        latestPaymentDate := some ⟨2030, 6, 20⟩,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 6, 30⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.missingCashVatPaymentHistoryByYear, .exemptArt298_3cToF, true, none, none, none⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        unclaimedPaymentTranches := some [⟨⟨2026, 6, 20⟩, 40000⟩, ⟨⟨2030, 6, 20⟩, 60000⟩],
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 6, 30⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.partiallyDeniedLateTrancheArt301_3, .exemptArt298_3cToF, true, some 60000, some 0, some 0⟩) := by
  decide +kernel

end RoFiscal.L2.Art298_Gold
