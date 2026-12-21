-- ABOUTME: Implements Fiscal Code Article 435 (Title VIII — Conditions for distribution and commercialization of excisable goods, wholesale/retail attestations, high-risk wholesalers, guarantees, raw tobacco, alcohol/marking restrictions, and energy residues/discrepancies).
-- ABOUTME: Covers Art. 435(1)-(14) (incl. (3^1)-(3^17), (5^1), (9^1)), FC Art. 367(1^3) risk criteria, HG 1/2016 Title VIII pts. 160-163, CPF Art. 75/155(2) 2025-2032 calendar bounds, and universal Lean proofs without false defaults.

import RoFiscal.Core.Time
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art435

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-!
# Fiscal Code Article 435 — Conditions for Distribution & Commercialization (Titlul VIII)

Primary statutory sources:
- Law 227/2015 (Fiscal Code, 10 Dec 2026 snapshot): Art. 435(1)-(14) including `(3^1)-(3^17)`, `(5^1)`,
  and `(9^1)`, plus cross-referenced Art. 367(1^3) (high fiscal risk criteria), Art. 345(1), Art. 348(1),
  Art. 359(1), Art. 421, and Annex 1 "other smoking tobacco" rates (`620 lei/kg` for 1 Aug 2025–31 Mar 2026;
  `634 lei/kg` for 1 Apr 2026–31 Mar 2027).
- Implementing norms: HG 1/2016 Title VIII `pct. 160` (sanitary alcohol consumers, distillates carve-out,
  wholesale exclusions for fuel cards/aviation/NATO-EU forces, alcohol delivery docs), `pct. 161` (energy
  residues and used oils), `pct. 162` (raw/partially processed tobacco warehouse carve-out), and `pct. 163`
  (outside-suspension energy quantity discrepancies).
- Fiscal Procedure Code (Law 207/2015): Art. 47(8)-(10), Art. 75, Art. 155(2), Art. 157.

All seven public evaluators preserve uncertainty with explicit `undeterminedNeedsEvidence` constructors
and leave Art. 435(3^9) (delegation to joint ANAF/AVR monitoring order) candidly outside executable scope.
-/

/-- Reusable three-state factual flag for Art. 435 evaluators. -/
inductive Art435TriState where
  | yes
  | no
  | unknown
deriving DecidableEq, Repr

/-- Exact helper: counts back `n` working days strictly before `d` within `[2025-01-01, 2032-12-31]`. -/
private def seekPrevWorkingDays (holidays : List Day) : Nat → Day → Nat → Verdict Day
  | 0, _, _ => .blocked (.missing [.historicalText 139 1])
  | _ + 1, cur, 0 => .value cur
  | fuel + 1, cur, rem =>
      let prev := cur - 1
      if prev < holidayTableMinDay || holidayTableMaxDay < prev then
        .blocked (.missing [.historicalText 139 1])
      else if !isNonWorkingDay prev holidays then
        seekPrevWorkingDays holidays fuel prev (rem - 1)
      else
        seekPrevWorkingDays holidays fuel prev rem

/-- Returns the latest date that is at least `n` working days before `targetDay` within 2025-2032. -/
def subtractWorkingDaysVerdict (targetDay : Day) (n : Nat) : Verdict Day :=
  if targetDay < holidayTableMinDay || holidayTableMaxDay < targetDay then
    .blocked (.missing [.historicalText 139 1])
  else
    seekPrevWorkingDays roHolidays2025_2032 (n * 4 + 14) targetDay n

/-! ## 1. Art. 435(3), (3^16), (4), (5), (5^1), (13), (14) — Wholesale/Retail Registration, Exemptions & 30-Day Change Notice -/

/-- Commercialization activity evaluated for Art. 435(3), (3^16), (4), (5), (5^1) and HG pt. 160(2^1). -/
inductive Art435ActivityKind where
  | wholesaleAlcoholTobaccoOrListedEnergyWithStorage
  | wholesaleAlcoholTobaccoOrListedEnergyWithoutStorage
  | wholesaleEnergyWithoutStorageOnly
  | retailListedEnergyProducts
  | retailAlcoholOrTobaccoOnly
  | fuelCardResaleFromRetailStationsHG160_2_1
  | aviationFuelIntermediaryHG160_2_1
  | armedForcesEnergySupplyContractorHG160_2_1
  | otherOutsideArt435_3_4
  | unknownActivity
deriving DecidableEq, Repr

/-- Operator status relevant to Art. 435(5) and (5^1) wholesale attestation exemptions. -/
inductive Art435OperatorExemptionStatus where
  | noneStandardOperator
  | authorizedWarehousekeeperAtAuthorizedWarehouse
  | authorizedWarehousekeeperAtOtherLocation
  | registeredOrCertifiedConsigneeAtDeclaredReceptionSite
  | registeredOrCertifiedConsigneeAtOtherLocation
  | smallIndependentStillWineProducerOwnProductionOnly
  | smallIndependentStillWineProducerAlsoOtherExcisableGoods
  | unknownOperatorStatus
deriving DecidableEq, Repr

/-- Buyer category for Art. 435(3^16) energy-without-storage restriction. -/
inductive Art435EnergyBuyerCategory where
  | notApplicableNotEnergyWithoutStorage
  | finalConsumer
  | fuelDistributionStation
  | otherWholesalerOrIntermediary
  | unknownBuyer
deriving DecidableEq, Repr

structure Art435RegistrationFacts where
  activityKind : Art435ActivityKind
  operatorExemptionStatus : Art435OperatorExemptionStatus
  energyWithoutStorageBuyer : Art435EnergyBuyerCategory
  relyingOnTacitApproval : Art435TriState
  hasRegistrationDataChange : Art435TriState
  changeDate : Option Day
  changeNoticeDate : Option Day
deriving DecidableEq, Repr

inductive Art435AttestationRequirementOutcome where
  | wholesaleAttestationRequiredByCommissionArt435_3
  | retailEnergyRegistrationRequiredByCustomsArt435_4
  | exemptWholesaleAttestationArt435_5_or_5_1
  | excludedFromWholesaleRequiresCommissionNoticeHG160_2_1_2_2
  | noArt435_3_or_4_RegistrationRequired
  | invalidTacitApprovalExcludedArt435_3_4
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435BuyerRestrictionOutcome where
  | buyerPermittedArt435_3_16
  | buyerProhibitedArt435_3_16_OnlyFinalConsumerOrFuelStation
  | notApplicableNotEnergyWithoutStorage
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435ChangeNoticeOutcome where
  | timelyChangeNoticeToCommissionArt435_13 (deadlineDay : Day)
  | lateChangeNoticeToCommissionArt435_13 (deadlineDay : Day)
  | commissionChangeNoticeRequiredByDayArt435_13 (deadlineDay : Day)
  | timelyChangeNoticeToCustomsArt435_14 (deadlineDay : Day)
  | lateChangeNoticeToCustomsArt435_14 (deadlineDay : Day)
  | customsChangeNoticeRequiredByDayArt435_14 (deadlineDay : Day)
  | changeNoticeRequiredWithin30DaysNeedsDates
  | calendarOutOf2025_2032RangeNeedsVerification
  | noChangeReportedOrNotRegisteredOperator
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art435RegistrationResult where
  attestationStatus : Art435AttestationRequirementOutcome
  buyerRestrictionArt435_3_16 : Art435BuyerRestrictionOutcome
  changeNoticeStatus : Art435ChangeNoticeOutcome
deriving DecidableEq, Repr

/-- Evaluates Art. 435(3), (4), (5), (5^1) wholesale/retail attestation mandates and exemptions
    (including HG pt. 160(2^1)-(2^2) carve-outs and tacit-approval exclusion), Art. 435(3^16) energy
    wholesaler-without-storage buyer restrictions, and Art. 435(13)-(14) 30-day change notices. -/
def evalArt435WholesaleRetailRegistrationAndExemptions (f : Art435RegistrationFacts) :
    Verdict Art435RegistrationResult :=
  let isEnergyNoStorage : Bool :=
    match f.activityKind with
    | .wholesaleEnergyWithoutStorageOnly
    | .wholesaleAlcoholTobaccoOrListedEnergyWithoutStorage => true
    | _ => false
  let attestation : Art435AttestationRequirementOutcome :=
    match f.activityKind with
    | .unknownActivity => .undeterminedNeedsEvidence
    | .otherOutsideArt435_3_4 | .retailAlcoholOrTobaccoOnly =>
        .noArt435_3_or_4_RegistrationRequired
    | .fuelCardResaleFromRetailStationsHG160_2_1
    | .aviationFuelIntermediaryHG160_2_1
    | .armedForcesEnergySupplyContractorHG160_2_1 =>
        .excludedFromWholesaleRequiresCommissionNoticeHG160_2_1_2_2
    | .retailListedEnergyProducts =>
        if f.relyingOnTacitApproval == .yes then .invalidTacitApprovalExcludedArt435_3_4
        else .retailEnergyRegistrationRequiredByCustomsArt435_4
    | .wholesaleAlcoholTobaccoOrListedEnergyWithStorage
    | .wholesaleAlcoholTobaccoOrListedEnergyWithoutStorage
    | .wholesaleEnergyWithoutStorageOnly =>
        match f.operatorExemptionStatus with
        | .authorizedWarehousekeeperAtAuthorizedWarehouse
        | .registeredOrCertifiedConsigneeAtDeclaredReceptionSite
        | .smallIndependentStillWineProducerOwnProductionOnly =>
            .exemptWholesaleAttestationArt435_5_or_5_1
        | .unknownOperatorStatus =>
            .undeterminedNeedsEvidence
        | .noneStandardOperator
        | .authorizedWarehousekeeperAtOtherLocation
        | .registeredOrCertifiedConsigneeAtOtherLocation
        | .smallIndependentStillWineProducerAlsoOtherExcisableGoods =>
            if f.relyingOnTacitApproval == .yes then .invalidTacitApprovalExcludedArt435_3_4
            else .wholesaleAttestationRequiredByCommissionArt435_3
  let buyerRes : Art435BuyerRestrictionOutcome :=
    if f.activityKind == .unknownActivity then .undeterminedNeedsEvidence
    else if !isEnergyNoStorage then
      .notApplicableNotEnergyWithoutStorage
    else match f.energyWithoutStorageBuyer with
    | .finalConsumer | .fuelDistributionStation => .buyerPermittedArt435_3_16
    | .otherWholesalerOrIntermediary => .buyerProhibitedArt435_3_16_OnlyFinalConsumerOrFuelStation
    | .notApplicableNotEnergyWithoutStorage =>
        if f.activityKind == .wholesaleEnergyWithoutStorageOnly then .undeterminedNeedsEvidence
        else .notApplicableNotEnergyWithoutStorage
    | .unknownBuyer => .undeterminedNeedsEvidence
  let noticeRes : Art435ChangeNoticeOutcome :=
    match f.hasRegistrationDataChange, attestation with
    | .no, _ | _, .exemptWholesaleAttestationArt435_5_or_5_1
    | _, .excludedFromWholesaleRequiresCommissionNoticeHG160_2_1_2_2
    | _, .noArt435_3_or_4_RegistrationRequired => .noChangeReportedOrNotRegisteredOperator
    | .unknown, _ | _, .undeterminedNeedsEvidence => .undeterminedNeedsEvidence
    | .yes, _ =>
        let retail := f.activityKind == .retailListedEnergyProducts
        match f.changeDate with
        | none => .changeNoticeRequiredWithin30DaysNeedsDates
        | some chDay =>
            -- CPF Art. 75 and CPC Art. 181 exclude the starting and expiry days.
            match nextWorkingDayVerdict (chDay + 31) with
            | .blocked _ | .ask _ _ _ => .calendarOutOf2025_2032RangeNeedsVerification
            | .value due =>
                match f.changeNoticeDate with
                | none =>
                    if retail then .customsChangeNoticeRequiredByDayArt435_14 due
                    else .commissionChangeNoticeRequiredByDayArt435_13 due
                | some nDay =>
                    if nDay < chDay then .undeterminedNeedsEvidence
                    else if retail then
                      if nDay ≤ due then .timelyChangeNoticeToCustomsArt435_14 due
                      else .lateChangeNoticeToCustomsArt435_14 due
                    else if nDay ≤ due then .timelyChangeNoticeToCommissionArt435_13 due
                    else .lateChangeNoticeToCommissionArt435_13 due
  .value {
    attestationStatus := attestation
    buyerRestrictionArt435_3_16 := buyerRes
    changeNoticeStatus := noticeRes
  }

/-! ## 2. Art. 435(3^14), (3^15), (3^17) — Wholesale Guarantees, Fixed Assets & Anti-Stacking -/

/-- Product mix for Art. 435(3^14)-(3^15) and (3^17) wholesale guarantee thresholds. -/
inductive Art435WholesaleProductScope where
  | motorFuelsOrBiofuelsArt435_3_14
  | motorFuelsPlusLpgFuelOilAlcoholOrTobaccoMixed
  | lpgHeavyFuelOilNonWineAlcoholOrTobaccoOnlyArt435_3_15
  | wineOnlyExemptFrom3_14_and_3_15Guarantees
  | unknownProductScope
deriving DecidableEq, Repr

structure Art435GuaranteeFacts where
  productScope : Art435WholesaleProductScope
  existingGuaranteeArt348Lei : Rat
  criminalPrejudiceAssessed : Art435TriState
  assessedPrejudiceLei : Option Rat
  ownedTangibleFixedAssetsAppraisedLei : Option Rat
  hasValuationReport : Art435TriState
deriving DecidableEq, Repr

inductive Art435GuaranteeBandOutcome where
  | tier2500000LeiArt435_3_14_ExemptFrom3_15Via3_17 (requiredGuaranteeLei : Rat)
  | tier250000LeiArt435_3_15 (requiredGuaranteeLei : Rat)
  | noGuaranteeUnder3_14_or_3_15_WineOnly
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435ReplenishmentOutcome where
  | guaranteeSufficientNoTopUpNeeded
  | topUpRequiredLei (additionalLei : Rat)
  | noGuaranteeRequired
  | undeterminedNeedsPrejudiceOrScopeEvidence
deriving DecidableEq, Repr

inductive Art435FixedAssetOutcome where
  | meets2500000LeiAppraisedFixedAssetRequirementArt435_3_14_b
  | failsFixedAssetRequirementBelow2500000LeiOrNoValuationReport
  | notRequiredOutsideArt435_3_14
  | undeterminedNeedsAssetOrValuationEvidence
deriving DecidableEq, Repr

structure Art435GuaranteeResult where
  guaranteeBand : Art435GuaranteeBandOutcome
  replenishmentStatus : Art435ReplenishmentOutcome
  fixedAssetRequirement : Art435FixedAssetOutcome
deriving DecidableEq, Repr

/-- Evaluates Art. 435(3^14) (2,500,000 lei guarantee + 2,500,000 lei owned appraised fixed assets),
    Art. 435(3^15) (250,000 lei guarantee for LPG, heavy fuel oil, non-wine alcohol and manufactured
    tobacco), Art. 435(3^17) anti-stacking exemption, and criminal-prejudice guarantee replenishment. -/
def evalArt435WholesaleGuaranteesAndAssets (f : Art435GuaranteeFacts) : Verdict Art435GuaranteeResult :=
  if f.existingGuaranteeArt348Lei < 0 || f.assessedPrejudiceLei.getD 0 < 0 ||
      f.ownedTangibleFixedAssetsAppraisedLei.getD 0 < 0 ||
      (f.criminalPrejudiceAssessed == .no && f.assessedPrejudiceLei.getD 0 > 0) then
    .blocked (.conflict 435 435)
  else match f.productScope with
  | .unknownProductScope =>
      .value {
        guaranteeBand := .undeterminedNeedsEvidence
        replenishmentStatus := .undeterminedNeedsPrejudiceOrScopeEvidence
        fixedAssetRequirement := .undeterminedNeedsAssetOrValuationEvidence
      }
  | .wineOnlyExemptFrom3_14_and_3_15Guarantees =>
      .value {
        guaranteeBand := .noGuaranteeUnder3_14_or_3_15_WineOnly
        replenishmentStatus := .noGuaranteeRequired
        fixedAssetRequirement := .notRequiredOutsideArt435_3_14
      }
  | scope =>
      let large := scope != .lpgHeavyFuelOilNonWineAlcoholOrTobaccoOnlyArt435_3_15
      let base : Rat := if large then 2500000 else 250000
      let target : Option Rat :=
        match f.criminalPrejudiceAssessed with
        | .yes => f.assessedPrejudiceLei.map (RatUtil.maxRat base)
        | .no => some base
        | .unknown => none
      let band : Art435GuaranteeBandOutcome :=
        match target with
        | none => .undeterminedNeedsEvidence
        | some amt =>
            if large then .tier2500000LeiArt435_3_14_ExemptFrom3_15Via3_17 amt
            else .tier250000LeiArt435_3_15 amt
      let repl : Art435ReplenishmentOutcome :=
        match target with
        | none => .undeterminedNeedsPrejudiceOrScopeEvidence
        | some amt =>
            if f.existingGuaranteeArt348Lei ≥ amt then .guaranteeSufficientNoTopUpNeeded
            else .topUpRequiredLei (amt - f.existingGuaranteeArt348Lei)
      let assets : Art435FixedAssetOutcome :=
        if !large then .notRequiredOutsideArt435_3_14
        else match f.hasValuationReport, f.ownedTangibleFixedAssetsAppraisedLei with
        | .no, _ => .failsFixedAssetRequirementBelow2500000LeiOrNoValuationReport
        | _, some a =>
            if a < 2500000 then .failsFixedAssetRequirementBelow2500000LeiOrNoValuationReport
            else if f.hasValuationReport == .yes then .meets2500000LeiAppraisedFixedAssetRequirementArt435_3_14_b
            else .undeterminedNeedsAssetOrValuationEvidence
        | _, none => .undeterminedNeedsAssetOrValuationEvidence
      .value { guaranteeBand := band, replenishmentStatus := repl, fixedAssetRequirement := assets }

/-! ## 3. Art. 435(3^1)-(3^8) & FC Art. 367(1^3) — High-Fiscal-Risk Wholesalers Without Storage -/

/-- Fiscal-risk trigger from Art. 367(1^3) incorporated by Art. 435(3^4)-(3^5). -/
inductive Art367_1_3RiskCriterion where
  | noneSatisfied
  | newlyFormedOrShareTransferLast12MonthsPt1
  | noEconomicActivityLast12MonthsPt2
  | reactivatedFromInactivityLast12MonthsPt3
  | fiscalDomicileAtLawOfficePt4
  | noExciseActivityLast36MonthsPt6
  | anafArrearsTriggeringGuaranteeExecutionLast5YearsPt7_a
  | taxReturnsOver15DaysLateLast12MonthsPt7_b
  | paymentReschedulingOrRestructuringDefaultLast5YearsPt7_c
  | shareholdersOrDirectorsRevokedExciseCompaniesLast10YearsPt7_d
  | refundOrOffsetDisallowedAtLeast25PctPt7_e
  | insufficientFinancialFundsVsMonthlyPurchasesPt7_f
  | unknownRiskStatus
deriving DecidableEq, Repr

structure Art435HighRiskFacts where
  wholesalerWithoutStorageHoldingInThirdPartyWarehouse : Art435TriState
  marketingNoticeProductsArt435_3_3 : Option Bool
  riskCriterionArt367_1_3 : Art367_1_3RiskCriterion
  consecutiveCleanMonthsSinceFirstDeclaration : Nat
  noEnforcedAnafArrearsConfirmedByAuthority : Art435TriState
  declaredReleaseExciseLei : Option Rat
  assessedCriminalPrejudiceLei : Option Rat
  expectedExhaustionDay : Option Day
  exhaustionNoticeDay : Option Day
  anafArrearsDaysOverdue : Option Nat
  anafComplianceVerifiedForGuaranteeRelease : Art435TriState
deriving DecidableEq, Repr

inductive Art435HighRiskStatusOutcome where
  | highFiscalRiskAppliesCommissionNotifiesArt435_3_4_3_5
  | exitedHighFiscalRiskAfter36CleanMonthsArt435_3_8
  | notHighFiscalRiskStandardWholesaleRegime
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435DeclarationOutcome where
  | declareIntendedReleaseQuantityToCustomsArt435_3_1
  | noDeclarationRequiredArt435_3_1
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435HighRiskGuaranteeOutcome where
  | required120PctOrPrejudiceLei (requiredLei : Rat)
  | minimum120PctPendingPrejudiceAssessment (minimumLei : Rat)
  | needsDeclaredExciseAmountArt435_3_1_3_2
  | notApplicableOutsideHighRiskRegime
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435ExhaustionNoticeOutcome where
  | needsMarketingScopeArt435_3_3
  | outsideNoticeProductOrMarketingScopeArt435_3_3
  | timelyNoticeAtLeast3CalendarDaysBeforeExhaustion (latestNoticeDay : Day)
  | lateNoticeUnder3CalendarDaysBeforeExhaustion (latestNoticeDay : Day)
  | noticeRequiredByLatestDayArt435_3_3 (latestNoticeDay : Day)
  | noticeRequired3DaysPriorNeedsDates
  | notApplicableOutsideHighRiskRegime
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435GuaranteeExtensionAndReleaseOutcome where
  | guaranteeAutomaticallyExtendsToAnafArrearsOver5DaysArt435_3_7
  | guaranteeMayBeReleasedAnafComplianceVerifiedArt435_3_6
  | guaranteeHeldPendingAnafComplianceVerificationArt435_3_6
  | notApplicableOutsideHighRiskRegime
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art435HighRiskResult where
  highRiskStatus : Art435HighRiskStatusOutcome
  selfDeclaration : Art435DeclarationOutcome
  guarantee120Pct : Art435HighRiskGuaranteeOutcome
  exhaustionNoticeArt435_3_3 : Art435ExhaustionNoticeOutcome
  extensionAndRelease : Art435GuaranteeExtensionAndReleaseOutcome
deriving DecidableEq, Repr

/-- Evaluates Art. 435(3^1)-(3^8) and incorporated Art. 367(1^3) criteria for wholesalers without
    storage holding excisable goods in a third-party tax warehouse: risk classification, 36-month exit,
    120% / prejudice guarantee, 3-calendar-day exhaustion notice, >5-day automatic ANAF arrears extension,
    and ANAF-verified guarantee release. -/
def evalArt435HighRiskWholesalerRegime (f : Art435HighRiskFacts) : Verdict Art435HighRiskResult :=
  if f.declaredReleaseExciseLei.getD 0 < 0 || f.assessedCriminalPrejudiceLei.getD 0 < 0 then
    .blocked (.conflict 435 435)
  else
    -- Classification and Commission notification do not depend on holding a particular lot.
    let risk : Art435HighRiskStatusOutcome :=
      if f.consecutiveCleanMonthsSinceFirstDeclaration ≥ 36 &&
          f.noEnforcedAnafArrearsConfirmedByAuthority == .yes then
        .exitedHighFiscalRiskAfter36CleanMonthsArt435_3_8
      else if f.riskCriterionArt367_1_3 == .noneSatisfied then .notHighFiscalRiskStandardWholesaleRegime
      else if f.riskCriterionArt367_1_3 == .unknownRiskStatus ||
          (f.consecutiveCleanMonthsSinceFirstDeclaration ≥ 36 &&
           f.noEnforcedAnafArrearsConfirmedByAuthority == .unknown) then .undeterminedNeedsEvidence
      else .highFiscalRiskAppliesCommissionNotifiesArt435_3_4_3_5
    let declaration : Art435DeclarationOutcome :=
      match risk, f.wholesalerWithoutStorageHoldingInThirdPartyWarehouse with
      | .exitedHighFiscalRiskAfter36CleanMonthsArt435_3_8, _
      | .notHighFiscalRiskStandardWholesaleRegime, _ | _, .no => .noDeclarationRequiredArt435_3_1
      | .undeterminedNeedsEvidence, _ | _, .unknown => .undeterminedNeedsEvidence
      | _, .yes => .declareIntendedReleaseQuantityToCustomsArt435_3_1
    let guarantee : Art435HighRiskGuaranteeOutcome :=
      match declaration with
      | .noDeclarationRequiredArt435_3_1 => .notApplicableOutsideHighRiskRegime
      | .undeterminedNeedsEvidence => .undeterminedNeedsEvidence
      | .declareIntendedReleaseQuantityToCustomsArt435_3_1 =>
          match f.declaredReleaseExciseLei with
          | none => .needsDeclaredExciseAmountArt435_3_1_3_2
          | some decl =>
              let base := ((120 : Rat) / 100) * decl
              match f.assessedCriminalPrejudiceLei with
              | none => .minimum120PctPendingPrejudiceAssessment base
              | some p => .required120PctOrPrejudiceLei (RatUtil.maxRat base p)
    -- Paragraph (3^3) lists the goods actually marketed. Unlike (3^1), it omits heavy fuel oil.
    let notice : Art435ExhaustionNoticeOutcome :=
      match risk, f.marketingNoticeProductsArt435_3_3 with
      | .exitedHighFiscalRiskAfter36CleanMonthsArt435_3_8, _
      | .notHighFiscalRiskStandardWholesaleRegime, _ => .notApplicableOutsideHighRiskRegime
      | _, some false => .outsideNoticeProductOrMarketingScopeArt435_3_3
      | .undeterminedNeedsEvidence, _ => .undeterminedNeedsEvidence
      | _, none => .needsMarketingScopeArt435_3_3
      | _, some true =>
          match f.expectedExhaustionDay, f.exhaustionNoticeDay with
          | none, _ => .noticeRequired3DaysPriorNeedsDates
          | some exDay, none => .noticeRequiredByLatestDayArt435_3_3 (exDay - 3)
          | some exDay, some nDay =>
              let latest := exDay - 3
              if nDay ≤ latest then .timelyNoticeAtLeast3CalendarDaysBeforeExhaustion latest
              else .lateNoticeUnder3CalendarDaysBeforeExhaustion latest
    let extension : Art435GuaranteeExtensionAndReleaseOutcome :=
      match declaration with
      | .noDeclarationRequiredArt435_3_1 => .notApplicableOutsideHighRiskRegime
      | .undeterminedNeedsEvidence => .undeterminedNeedsEvidence
      | .declareIntendedReleaseQuantityToCustomsArt435_3_1 =>
          match f.anafArrearsDaysOverdue with
          | none => .undeterminedNeedsEvidence
          | some overdue =>
              if overdue > 5 then .guaranteeAutomaticallyExtendsToAnafArrearsOver5DaysArt435_3_7
              else if overdue > 0 then .guaranteeHeldPendingAnafComplianceVerificationArt435_3_6
              else match f.anafComplianceVerifiedForGuaranteeRelease with
                | .yes => .guaranteeMayBeReleasedAnafComplianceVerifiedArt435_3_6
                | .no => .guaranteeHeldPendingAnafComplianceVerificationArt435_3_6
                | .unknown => .undeterminedNeedsEvidence
    .value {
      highRiskStatus := risk
      selfDeclaration := declaration
      guarantee120Pct := guarantee
      exhaustionNoticeArt435_3_3 := notice
      extensionAndRelease := extension
    }

/-! ## 4. Art. 435(3^10)-(3^13) — High-Risk Revocation, Communication & Non-Suspensive Appeal -/

/-- Revocation ground under Art. 435(3^10)(a)-(b). -/
inductive Art435RevocationGround where
  | noBreachReported
  | breachOfArt435_3_1_to_3_3_ObligationsLitA
  | exceededDeclaredQuantityArt435_3_1LitB
  | unknownGround
deriving DecidableEq, Repr

/-- Service method at fiscal domicile under Art. 435(3^11) and CPF Art. 47(8)-(10). -/
inductive Art435ServiceMode where
  | deliveredAtFiscalDomicile (deliveryDay : Day)
  | operatorAbsentPostedOnDoorCPF47_9 (postingDay : Day)
  | receiptRefusedPostedOnDoorCPF47_10 (postingDay : Day)
  | notYetServed
deriving DecidableEq, Repr

structure Art435RevocationFacts where
  ground : Art435RevocationGround
  hasControlBodyProposal : Art435TriState
  proposalReceivedDay : Option Day
  revocationDecisionDay : Option Day
  serviceMode : Art435ServiceMode
  administrativeAppealFiled : Art435TriState
deriving DecidableEq, Repr

inductive Art435RevocationDecisionOutcome where
  | revocationMandatoryWithin3CalendarDaysTimely (deadlineDay : Day)
  | revocationMandatoryExceeded3CalendarDaysDeadline (deadlineDay : Day)
  | revocationMandatoryByDeadlineDay (deadlineDay : Day)
  | revocationMandatoryNeedsProposalDate
  | noRevocationWithoutControlProposalOrGround
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435CommunicationOutcome where
  | communicatedOnDeliveryDayArt435_3_11 (effectiveDay : Day)
  | deemedCommunicatedOnDoorPostingDayArt435_3_11 (effectiveDay : Day)
  | pendingServiceAtFiscalDomicile
  | undeterminedNeedsDecisionEvidence
  | notApplicableNoRevocation
deriving DecidableEq, Repr

inductive Art435AppealEffectOutcome where
  | appealAtMinistryOfFinanceCentralApparatusDoesNotSuspendRevocationArt435_3_12_3_13
  | noAdministrativeAppealFiled
  | undeterminedNeedsDecisionEvidence
  | notApplicableNoRevocation
  | undeterminedNeedsAppealStatus
deriving DecidableEq, Repr

structure Art435RevocationResult where
  revocationOutcome : Art435RevocationDecisionOutcome
  communicationStatus : Art435CommunicationOutcome
  appealAndSuspensionEffect : Art435AppealEffectOutcome
deriving DecidableEq, Repr

/-- Evaluates Art. 435(3^10)-(3^13) mandatory registration revocation within max 3 calendar days of
    receiving a control-body proposal, service/door-posting deemed communication under CPF Art. 47(8)-(10),
    appeal jurisdiction at the Ministry of Finance central apparatus, and non-suspensive effect. -/
def evalArt435HighRiskRevocationAndAppeal (f : Art435RevocationFacts) : Verdict Art435RevocationResult :=
  match f.ground, f.hasControlBodyProposal with
  | .noBreachReported, _ | _, .no =>
      .value {
        revocationOutcome := .noRevocationWithoutControlProposalOrGround
        communicationStatus := .notApplicableNoRevocation
        appealAndSuspensionEffect := .notApplicableNoRevocation
      }
  | .unknownGround, _ | _, .unknown =>
      .value {
        revocationOutcome := .undeterminedNeedsEvidence
        communicationStatus := .undeterminedNeedsDecisionEvidence
        appealAndSuspensionEffect := .undeterminedNeedsDecisionEvidence
      }
  | .breachOfArt435_3_1_to_3_3_ObligationsLitA, .yes
  | .exceededDeclaredQuantityArt435_3_1LitB, .yes =>
      let serviceDay := match f.serviceMode with
        | .deliveredAtFiscalDomicile d | .operatorAbsentPostedOnDoorCPF47_9 d
        | .receiptRefusedPostedOnDoorCPF47_10 d => some d
        | .notYetServed => none
      let before (a b : Option Day) := match a, b with
        | some x, some y => decide (x < y)
        | _, _ => false
      if before f.revocationDecisionDay f.proposalReceivedDay ||
          before serviceDay f.revocationDecisionDay || before serviceDay f.proposalReceivedDay then
        .blocked (.conflict 435 435)
      else
      let revOut : Art435RevocationDecisionOutcome :=
        match f.proposalReceivedDay, f.revocationDecisionDay with
        | none, _ => .revocationMandatoryNeedsProposalDate
        | some pDay, none => .revocationMandatoryByDeadlineDay (pDay + 3)
        | some pDay, some dDay =>
            let due := pDay + 3
            if dDay ≤ due then .revocationMandatoryWithin3CalendarDaysTimely due
            else .revocationMandatoryExceeded3CalendarDaysDeadline due
      let commOut : Art435CommunicationOutcome :=
        match f.serviceMode with
        | .deliveredAtFiscalDomicile d => .communicatedOnDeliveryDayArt435_3_11 d
        | .operatorAbsentPostedOnDoorCPF47_9 d | .receiptRefusedPostedOnDoorCPF47_10 d =>
            .deemedCommunicatedOnDoorPostingDayArt435_3_11 d
        | .notYetServed =>
            if f.revocationDecisionDay.isSome then .pendingServiceAtFiscalDomicile
            else .undeterminedNeedsDecisionEvidence
      let appOut : Art435AppealEffectOutcome :=
        if f.revocationDecisionDay.isNone && serviceDay.isNone then .undeterminedNeedsDecisionEvidence
        else match f.administrativeAppealFiled with
        | .yes => .appealAtMinistryOfFinanceCentralApparatusDoesNotSuspendRevocationArt435_3_12_3_13
        | .no => .noAdministrativeAppealFiled
        | .unknown => .undeterminedNeedsAppealStatus
      .value {
        revocationOutcome := revOut
        communicationStatus := commOut
        appealAndSuspensionEffect := appOut
      }

/-! ## 5. Art. 435(1), (2), (6), (7), (11) & HG pt. 160 — Alcohol, Packaging, Provenance & Premium Sales -/

/-- Commercial practice evaluated under Art. 435(1), (2), (6), (7), (11) and HG pt. 160(1), (3)-(6). -/
inductive Art435CommercialPractice where
  | sanitaryAlcoholBulkSaleToConsumersArt435_1
  | sanitaryAlcoholNonConsumerOrPackagedSale
  | ethylAlcoholBulkSaleOrBeverageRawMaterialArt435_2 (abvPercent : Rat) (isDistillate : Bool)
  | producerAlcoholDeliveryToDistributorOrWholesalerArt435_6
  | producerWineDeliveryHG160_5 (hasAuthorizedAnalysisCopy : Art435TriState)
  | beerReleaseHG160_6 (hasProducerQualityEvidence : Art435TriState) (cerealPlatoPercent : Option Rat)
  | fermentedBeverageReleaseHG160_6 (hasProducerQualityEvidence : Art435TriState) (fruitAlcoholPercent : Option Rat)
  | holdingAlcoholTobaccoOrEnergyByTraderArt435_7
  | premiumSaleToConsumerArt435_11
  | unknownPractice
deriving DecidableEq, Repr

structure Art435AlcoholAndMarkingFacts where
  practice : Art435CommercialPractice
  hasTrademarkOrLicenseProofAndProducerOnPackaging : Art435TriState
  legalProvenanceDocumented : Art435TriState
  illegalProvenanceEstablished : Option Bool
  productSubjectToArt421Marking : Art435TriState
  buyerIsConsumerOG99_2000 : Art435TriState
deriving DecidableEq, Repr

inductive Art435PracticeComplianceOutcome where
  | prohibitedSanitaryAlcoholBulkToConsumersArt435_1
  | prohibitedEthylAlcoholBelow96AbvArt435_2
  | permittedOutsideArt435_1_or_2_Prohibition
  | compliantProducerAlcoholDeliveryArt435_6
  | nonCompliantMissingTrademarkOrProducerInfoArt435_6
  | missingWineAnalysisCopyHG160_5
  | meetsQualityEvidenceRequirementHG160_6
  | failsQualityEvidenceRequirementHG160_6
  | compliantLegalProvenanceDocumentedArt435_7
  | illegalProvenanceNotEstablishedArt435_7
  | traderLiableForIllegalProvenanceArt435_7
  | prohibitedConsumerPremiumSaleMarkedGoodsArt435_11
  | permittedNotArt435_11ProhibitedPremiumSale
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art435AlcoholAndMarkingResult where
  complianceOutcome : Art435PracticeComplianceOutcome
deriving DecidableEq, Repr

/-- Evaluates Art. 435(1) bulk sanitary alcohol ban (consumers per HG pt. 160(1)), Art. 435(2) <96.00% ABV
    ethyl alcohol ban (excluding distillates per HG pt. 160(1)), Art. 435(6) producer trademark/packaging
    requirements, Art. 435(7) trader illegal-provenance liability, and Art. 435(11) consumer premium-sales
    prohibition on Art. 421 marked products. -/
def evalArt435AlcoholAndMarkingRestrictions (f : Art435AlcoholAndMarkingFacts) :
    Verdict Art435AlcoholAndMarkingResult :=
  match f.practice with
  | .unknownPractice => .value { complianceOutcome := .undeterminedNeedsEvidence }
  | .sanitaryAlcoholBulkSaleToConsumersArt435_1 =>
      .value { complianceOutcome := .prohibitedSanitaryAlcoholBulkToConsumersArt435_1 }
  | .sanitaryAlcoholNonConsumerOrPackagedSale =>
      .value { complianceOutcome := .permittedOutsideArt435_1_or_2_Prohibition }
  | .ethylAlcoholBulkSaleOrBeverageRawMaterialArt435_2 abv isDist =>
      if abv < 0 || abv > 100 then .blocked (.conflict 435 435)
      else if isDist then
        .value { complianceOutcome := .permittedOutsideArt435_1_or_2_Prohibition }
      else if abv < 96 then
        .value { complianceOutcome := .prohibitedEthylAlcoholBelow96AbvArt435_2 }
      else
        .value { complianceOutcome := .permittedOutsideArt435_1_or_2_Prohibition }
  | .producerWineDeliveryHG160_5 .no =>
      .value { complianceOutcome := .missingWineAnalysisCopyHG160_5 }
  | .producerWineDeliveryHG160_5 .unknown =>
      .value { complianceOutcome := if f.hasTrademarkOrLicenseProofAndProducerOnPackaging == .no then
        .nonCompliantMissingTrademarkOrProducerInfoArt435_6 else .undeterminedNeedsEvidence }
  | .producerWineDeliveryHG160_5 .yes | .producerAlcoholDeliveryToDistributorOrWholesalerArt435_6 =>
      match f.hasTrademarkOrLicenseProofAndProducerOnPackaging with
      | .yes => .value { complianceOutcome := .compliantProducerAlcoholDeliveryArt435_6 }
      | .no => .value { complianceOutcome := .nonCompliantMissingTrademarkOrProducerInfoArt435_6 }
      | .unknown => .value { complianceOutcome := .undeterminedNeedsEvidence }
  | .beerReleaseHG160_6 evidence share => checkQuality evidence share 30
  | .fermentedBeverageReleaseHG160_6 evidence share => checkQuality evidence share 50
  | .holdingAlcoholTobaccoOrEnergyByTraderArt435_7 =>
      match f.legalProvenanceDocumented, f.illegalProvenanceEstablished with
      | .yes, some true => .blocked (.conflict 435 435)
      | .yes, _ => .value { complianceOutcome := .compliantLegalProvenanceDocumentedArt435_7 }
      | _, some true => .value { complianceOutcome := .traderLiableForIllegalProvenanceArt435_7 }
      | _, some false => .value { complianceOutcome := .illegalProvenanceNotEstablishedArt435_7 }
      | _, none => .value { complianceOutcome := .undeterminedNeedsEvidence }
  | .premiumSaleToConsumerArt435_11 =>
      match f.productSubjectToArt421Marking, f.buyerIsConsumerOG99_2000 with
      | .yes, .yes => .value { complianceOutcome := .prohibitedConsumerPremiumSaleMarkedGoodsArt435_11 }
      | .no, _ | _, .no => .value { complianceOutcome := .permittedNotArt435_11ProhibitedPremiumSale }
      | _, _ => .value { complianceOutcome := .undeterminedNeedsEvidence }
where
  checkQuality (evidence : Art435TriState) (share : Option Rat) (limit : Rat) : Verdict Art435AlcoholAndMarkingResult :=
    match share with
    | none =>
        .value { complianceOutcome := if evidence == .no then .failsQualityEvidenceRequirementHG160_6
                                     else .undeterminedNeedsEvidence }
    | some pct =>
        if pct < 0 || pct > 100 then .blocked (.conflict 435 435)
        else if pct ≤ limit || evidence == .no then .value { complianceOutcome := .failsQualityEvidenceRequirementHG160_6 }
        else if evidence == .yes then .value { complianceOutcome := .meetsQualityEvidenceRequirementHG160_6 }
        else .value { complianceOutcome := .undeterminedNeedsEvidence }

/-! ## 6. Art. 435(9), (9^1), (10) & HG pt. 162 — Raw / Partially Processed Tobacco & Sanction Excise -/

/-- Raw/partially processed tobacco material under Art. 435(9) and (9^1). -/
inductive Art435RawTobaccoMaterial where
  | rawTobacco
  | partiallyProcessedTobacco
  | unprocessedTobaccoLeavesBeforeFermentationArt435_9_1
  | otherNotRawOrPartiallyProcessedTobacco
  | unknownMaterial
deriving DecidableEq, Repr

/-- Recipient type for sales in Romania under Art. 435(9)(b). -/
inductive Art435RawTobaccoRecipient where
  | authorizedTobaccoProductionTaxWarehouseInRo
  | authorizedFirstProcessingUnitInRo
  | otherUnauthorizedRecipientInRo
  | exportOrIntraEuRecipientOutsideRo
  | unknownRecipient
deriving DecidableEq, Repr

structure Art435RawTobaccoFacts where
  material : Art435RawTobaccoMaterial
  sellerIsAuthorizedTobaccoProductionWarehouseHG162_2 : Art435TriState
  sellerHoldsArt435_9_aCustomsAuthorization : Art435TriState
  recipient : Art435RawTobaccoRecipient
  directTransportToAuthorizedFacility : Art435TriState
  movementInRomaniaByArt435_9_aOperator : Option Bool
  accompaniedByDocWithAuthorizationNumber : Art435TriState
  breachDay : Option Day
  quantityKg : Option Rat
deriving DecidableEq, Repr

inductive Art435RawTobaccoComplianceOutcome where
  | compliantArt435_9
  | breachMissingArt435_9_aAuthorization
  | breachIneligibleRecipientOrNonDirectTransportArt435_9_b
  | breachMissingAuthorizationNumberOnTransportDocArt435_9_c
  | outsideArt435_9NotRawOrPartiallyProcessedTobacco
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435RawTobaccoSanctionOutcome where
  | noSanctionExciseCompliantOrOutsideScope
  | sanctionDueNeedsBreachDate
  | sanctionDueNeedsQuantity
  | sanctionExciseDueOtherSmokingTobaccoRateArt435_10 (amountLei : Rat)
  | sanctionExciseDueRateNotPinnedOutsideAug2025ToMar2027
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art435RawTobaccoResult where
  complianceStatus : Art435RawTobaccoComplianceOutcome
  sanctionExciseArt435_10 : Art435RawTobaccoSanctionOutcome
deriving DecidableEq, Repr

/-- Bounded Annex 1 "other smoking tobacco" rate (`620 lei/kg` for 1 Aug 2025–31 Mar 2026;
    `634 lei/kg` for 1 Apr 2026–31 Mar 2027); returns `none` outside pinned schedule dates. -/
def otherSmokingTobaccoRateBoundedOpt (d : Day) : Option Rat :=
  if d < ymd 2025 8 1 then none
  else if d < ymd 2026 4 1 then some 620
  else if d < ymd 2027 4 1 then some 634
  else none

/-- Evaluates Art. 435(9)(a)-(c), Art. 435(9^1) unprocessed-leaf inclusion, HG pt. 162(2) production-warehouse
    carve-out, and Art. 435(10) sanction excise calculated at the bounded Annex 1 other-smoking-tobacco rate. -/
def evalArt435RawTobaccoTradingAndSanction (f : Art435RawTobaccoFacts) : Verdict Art435RawTobaccoResult :=
  if f.quantityKg.getD 0 < 0 then
    .blocked (.conflict 435 435)
  else match f.material with
  | .otherNotRawOrPartiallyProcessedTobacco =>
      .value {
        complianceStatus := .outsideArt435_9NotRawOrPartiallyProcessedTobacco
        sanctionExciseArt435_10 := .noSanctionExciseCompliantOrOutsideScope
      }
  | .unknownMaterial =>
      .value {
        complianceStatus := .undeterminedNeedsEvidence
        sanctionExciseArt435_10 := .undeterminedNeedsEvidence
      }
  | .rawTobacco | .partiallyProcessedTobacco | .unprocessedTobaccoLeavesBeforeFermentationArt435_9_1 =>
      let sanctionAmt : Art435RawTobaccoSanctionOutcome :=
        match f.breachDay with
        | none => .sanctionDueNeedsBreachDate
        | some day =>
            match otherSmokingTobaccoRateBoundedOpt day, f.quantityKg with
            | none, _ => .sanctionExciseDueRateNotPinnedOutsideAug2025ToMar2027
            | some _, none => .sanctionDueNeedsQuantity
            | some r, some qty => .sanctionExciseDueOtherSmokingTobaccoRateArt435_10 (qty * r)
      let authOk : Art435TriState :=
        if f.sellerIsAuthorizedTobaccoProductionWarehouseHG162_2 == .yes then .yes
        else if f.sellerHoldsArt435_9_aCustomsAuthorization == .yes then .yes
        else if f.sellerIsAuthorizedTobaccoProductionWarehouseHG162_2 == .no &&
                f.sellerHoldsArt435_9_aCustomsAuthorization == .no then .no
        else .unknown
      if authOk == .no then
        .value { complianceStatus := .breachMissingArt435_9_aAuthorization, sanctionExciseArt435_10 := sanctionAmt }
      else
        let recOk : Art435TriState :=
          match f.recipient with
          | .exportOrIntraEuRecipientOutsideRo => .yes
          | .otherUnauthorizedRecipientInRo => .no
          | .unknownRecipient => .unknown
          | .authorizedTobaccoProductionTaxWarehouseInRo | .authorizedFirstProcessingUnitInRo =>
              f.directTransportToAuthorizedFacility
        if recOk == .no then
          .value {
            complianceStatus := .breachIneligibleRecipientOrNonDirectTransportArt435_9_b
            sanctionExciseArt435_10 := sanctionAmt
          }
        else if f.sellerIsAuthorizedTobaccoProductionWarehouseHG162_2 == .no &&
                f.movementInRomaniaByArt435_9_aOperator == some true &&
                f.accompaniedByDocWithAuthorizationNumber == .no then
          .value {
            complianceStatus := .breachMissingAuthorizationNumberOnTransportDocArt435_9_c
            sanctionExciseArt435_10 := sanctionAmt
          }
        else if authOk == .yes && recOk == .yes &&
                (f.sellerIsAuthorizedTobaccoProductionWarehouseHG162_2 == .yes ||
                 f.movementInRomaniaByArt435_9_aOperator == some false ||
                 f.accompaniedByDocWithAuthorizationNumber == .yes) then
          .value {
            complianceStatus := .compliantArt435_9
            sanctionExciseArt435_10 := .noSanctionExciseCompliantOrOutsideScope
          }
        else
          .value {
            complianceStatus := .undeterminedNeedsEvidence
            sanctionExciseArt435_10 := .undeterminedNeedsEvidence
          }

/-! ## 7. Art. 435(8), (12) & HG pts. 161, 163 — Energy Residues, Used Oils & Outside-Suspension Discrepancies -/

/-- Scenario under Art. 435(8)/HG pt. 161 (residues/used oils) or Art. 435(12)/HG pt. 163 (discrepancies). -/
inductive Art435EnergyComplianceScenario where
  | residueOrUsedOilTransferToProductionTaxWarehouseArt435_8
  | residueOrUsedOilTransferToNonWarehouseForProcessingArt435_8
  | residueOrUsedOilEnvironmentalTreatmentHG161
  | usedOilCollectedForHeatingUseHG161_4
  | usedOilTransferForHeatingHG161_5
  | residueDestructionHandoverHG161_6
  | transportDiscrepancyOutsideSuspensionHG163_2_a
  | annualInventoryDiscrepancyOutsideSuspensionHG163_2_b
  | discrepancyOutsideArt435_12
  | unknownScenario
deriving DecidableEq, Repr

structure Art435EnergyResidueAndDiscrepancyFacts where
  scenario : Art435EnergyComplianceScenario
  customsCountersignedDocsPresentHG161 : Art435TriState
  hasAuthorizedTechnicalStudyHG163 : Art435TriState
  warehousekeeperAdjustedSalesDocsHG163_6 : Art435TriState
  plusDiscrepancyQty : Option Rat
  minusDiscrepancyQty : Option Rat
  studyToleranceLimitQty : Option Rat
  eventOrInventoryDay : Option Day
  inventoryCompletionDay : Option Day
  priorCustomsNoticeDay : Option Day
deriving DecidableEq, Repr

inductive Art435EnergyRuleOutcome where
  | permittedResidueTransferToProductionWarehouseArt435_8
  | prohibitedResidueTransferToNonWarehouseArt435_8
  | permittedEnvironmentalTreatmentOrDestructionHG161
  | missingCustomsCountersignatureOr5WorkingDayNoticeHG161
  | usedOilHeatingSubjectToArt355_4EquivalenceHG161_4
  | noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHG163
  | needsDiscrepancyQuantities
  | exciseChargeableOnSurplusQtyHG163 (taxableSurplusQty : Rat)
  | outsideArt435_12
  | calendarOutOf2025_2032RangeNeedsVerification
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435InventoryNoticeOutcome where
  | timelyInventoryNoticeHG163_2_b
  | missing5WorkingDayInventoryNoticeHG163_2_b
  | needsInventoryNoticeDates
  | undeterminedNeedsScenario
  | notAnnualInventory
  | calendarOutOf2025_2032RangeNeedsVerification
deriving DecidableEq, Repr

inductive Art435DiscrepancyPaymentOutcome where
  | payableArt345_1 (chargeableDay paymentDeadlineDay : Day)
  | needsReceiptDate
  | needsInventoryCompletionDate
  | calendarOutOf2025_2032RangeNeedsVerification
  | noDiscrepancyExcise
  | outsideDiscrepancyScope
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art435EnergyResidueAndDiscrepancyResult where
  outcome : Art435EnergyRuleOutcome
  inventoryNotice : Art435InventoryNoticeOutcome
  discrepancyPayment : Art435DiscrepancyPaymentOutcome
deriving DecidableEq, Repr

/-- Evaluates Art. 435(8) and HG pt. 161 (energy residues/used oils transfers, customs countersignature,
    used-oil heating equivalence, 5-working-day destruction notice) and Art. 435(12) / HG pt. 163
    (outside-suspension transport and annual-inventory quantity discrepancies and study tolerances). -/
def evalArt435EnergyResiduesAndDiscrepancies (f : Art435EnergyResidueAndDiscrepancyFacts) :
    Verdict Art435EnergyResidueAndDiscrepancyResult :=
  let annual := f.scenario == .annualInventoryDiscrepancyOutsideSuspensionHG163_2_b
  let transport := f.scenario == .transportDiscrepancyOutsideSuspensionHG163_2_a
  if f.plusDiscrepancyQty.getD 0 < 0 || f.minusDiscrepancyQty.getD 0 < 0 || f.studyToleranceLimitQty.getD 0 < 0 ||
      (annual && match f.eventOrInventoryDay, f.inventoryCompletionDay with
        | some start, some finish => decide (finish < start)
        | _, _ => false) then
    .blocked (.conflict 435 435)
  else
    let notice : Art435InventoryNoticeOutcome :=
      if f.scenario == .unknownScenario then .undeterminedNeedsScenario
      else if !annual then .notAnnualInventory
      else match f.eventOrInventoryDay, f.priorCustomsNoticeDay with
      | some ev, some sent =>
          match subtractWorkingDaysVerdict ev 5 with
          | .value latest =>
              if sent ≤ latest then .timelyInventoryNoticeHG163_2_b
              else .missing5WorkingDayInventoryNoticeHG163_2_b
          | _ => .calendarOutOf2025_2032RangeNeedsVerification
      | _, _ => .needsInventoryNoticeDates
    -- HG pt. 163(3)-(6) treats the discrepancy separately from the written notice.
    let outcome : Art435EnergyRuleOutcome :=
      match f.scenario with
      | .unknownScenario => .undeterminedNeedsEvidence
      | .discrepancyOutsideArt435_12 => .outsideArt435_12
      | .residueOrUsedOilTransferToNonWarehouseForProcessingArt435_8 =>
          .prohibitedResidueTransferToNonWarehouseArt435_8
      | .usedOilCollectedForHeatingUseHG161_4 => .usedOilHeatingSubjectToArt355_4EquivalenceHG161_4
      | .residueOrUsedOilEnvironmentalTreatmentHG161 => .permittedEnvironmentalTreatmentOrDestructionHG161
      | .residueOrUsedOilTransferToProductionTaxWarehouseArt435_8 | .usedOilTransferForHeatingHG161_5 =>
          match f.customsCountersignedDocsPresentHG161 with
          | .yes =>
              if f.scenario == .usedOilTransferForHeatingHG161_5 then .usedOilHeatingSubjectToArt355_4EquivalenceHG161_4
              else .permittedResidueTransferToProductionWarehouseArt435_8
          | .no => .missingCustomsCountersignatureOr5WorkingDayNoticeHG161
          | .unknown => .undeterminedNeedsEvidence
      | .residueDestructionHandoverHG161_6 =>
          match f.eventOrInventoryDay, f.priorCustomsNoticeDay with
          | some ev, some sent =>
              match subtractWorkingDaysVerdict ev 5 with
              | .value latest =>
                  if sent ≤ latest then .permittedEnvironmentalTreatmentOrDestructionHG161
                  else .missingCustomsCountersignatureOr5WorkingDayNoticeHG161
              | _ => .calendarOutOf2025_2032RangeNeedsVerification
          | _, _ => .undeterminedNeedsEvidence
      | .transportDiscrepancyOutsideSuspensionHG163_2_a | .annualInventoryDiscrepancyOutsideSuspensionHG163_2_b =>
          let difference := f.plusDiscrepancyQty.bind fun plus =>
            if annual && plus > 0 then f.minusDiscrepancyQty.map (plus - ·) else some plus
          match difference with
          | none => .needsDiscrepancyQuantities
          | some qty =>
              if qty ≤ 0 then .noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHG163
              else match f.hasAuthorizedTechnicalStudyHG163 with
              | .unknown => .undeterminedNeedsEvidence
              | .no =>
                  if annual || f.warehousekeeperAdjustedSalesDocsHG163_6 == .no then
                    .exciseChargeableOnSurplusQtyHG163 qty
                  else if f.warehousekeeperAdjustedSalesDocsHG163_6 == .yes then
                    .noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHG163
                  else .undeterminedNeedsEvidence
              | .yes =>
                  -- The limit classifies the positive difference. The norm specifies no deductible allowance.
                  match f.studyToleranceLimitQty with
                  | none => .undeterminedNeedsEvidence
                  | some lim =>
                      if qty ≤ lim then .noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHG163
                      else .exciseChargeableOnSurplusQtyHG163 qty
    let payment : Art435DiscrepancyPaymentOutcome :=
      match outcome with
      | .exciseChargeableOnSurplusQtyHG163 _ =>
          match (if annual then f.inventoryCompletionDay else f.eventOrInventoryDay) with
          | none => if annual then .needsInventoryCompletionDate else .needsReceiptDate
          | some event =>
              let (year, month, _) := civilFromDays event
              match following25WorkingDay year.toNat month with
              | .value due => .payableArt345_1 event due
              | _ => .calendarOutOf2025_2032RangeNeedsVerification
      | .noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHG163 => .noDiscrepancyExcise
      | _ => if annual || transport || f.scenario == .unknownScenario then .undeterminedNeedsEvidence
             else .outsideDiscrepancyScope
    .value { outcome := outcome, inventoryNotice := notice, discrepancyPayment := payment }

/-! ## 8. Universal Lean Invariants & Concrete Regression Proofs -/

/-- Art. 435(3^16): an energy wholesaler without storage is ALWAYS prohibited from selling to another
    wholesaler or intermediary. -/
theorem art435_3_16_energy_without_storage_prohibits_wholesaler_buyer
    (ex : Art435OperatorExemptionStatus) (tac ch : Art435TriState) (d1 d2 : Option Day) :
    Core.Verdict.map (·.buyerRestrictionArt435_3_16) (evalArt435WholesaleRetailRegistrationAndExemptions
      { activityKind := .wholesaleEnergyWithoutStorageOnly
        operatorExemptionStatus := ex
        energyWithoutStorageBuyer := .otherWholesalerOrIntermediary
        relyingOnTacitApproval := tac
        hasRegistrationDataChange := ch
        changeDate := d1
        changeNoticeDate := d2 }) =
      .value .buyerProhibitedArt435_3_16_OnlyFinalConsumerOrFuelStation := by
  rfl

/-- Art. 435(3^17): operators trading motor fuels/biofuels PLUS LPG/alcohol/tobacco owe the single
    2,500,000 lei guarantee under Art. 435(3^14), NEVER stacked with Art. 435(3^15)'s 250,000 lei. -/
theorem art435_3_17_anti_stacking_guarantee (existing : Rat) (hNonneg : ¬ existing < 0)
    (val : Art435TriState) :
    Core.Verdict.map (·.guaranteeBand) (evalArt435WholesaleGuaranteesAndAssets
      { productScope := .motorFuelsPlusLpgFuelOilAlcoholOrTobaccoMixed
        existingGuaranteeArt348Lei := existing
        criminalPrejudiceAssessed := .no
        assessedPrejudiceLei := none
        ownedTangibleFixedAssetsAppraisedLei := none
        hasValuationReport := val }) =
      .value (.tier2500000LeiArt435_3_14_ExemptFrom3_15Via3_17 2500000) := by
  simp [evalArt435WholesaleGuaranteesAndAssets, Core.Verdict.map, hNonneg, Option.getD]

/-- Art. 435(3^8): 36+ consecutive clean months confirmed by the authority ALWAYS exits high fiscal risk. -/
theorem art435_3_8_36_clean_months_exits_high_risk (crit : Art367_1_3RiskCriterion)
    (m : Nat) (hm : m ≥ 36) (d1 d2 : Option Day) (ov : Option Nat) (ver : Art435TriState) :
    Core.Verdict.map (·.highRiskStatus) (evalArt435HighRiskWholesalerRegime
      { wholesalerWithoutStorageHoldingInThirdPartyWarehouse := .yes
        marketingNoticeProductsArt435_3_3 := none
        riskCriterionArt367_1_3 := crit
        consecutiveCleanMonthsSinceFirstDeclaration := m
        noEnforcedAnafArrearsConfirmedByAuthority := .yes
        declaredReleaseExciseLei := none
        assessedCriminalPrejudiceLei := none
        expectedExhaustionDay := d1
        exhaustionNoticeDay := d2
        anafArrearsDaysOverdue := ov
        anafComplianceVerifiedForGuaranteeRelease := ver }) =
      .value .exitedHighFiscalRiskAfter36CleanMonthsArt435_3_8 := by
  simp [evalArt435HighRiskWholesalerRegime, Core.Verdict.map, hm, Option.getD]

/-- Art. 435(3^13): filing an administrative appeal NEVER suspends the revocation decision's effects. -/
theorem art435_3_13_appeal_never_suspends_revocation (pDay dDay : Day) (h : ¬ dDay < pDay) :
    Core.Verdict.map (·.appealAndSuspensionEffect) (evalArt435HighRiskRevocationAndAppeal
      { ground := .exceededDeclaredQuantityArt435_3_1LitB
        hasControlBodyProposal := .yes
        proposalReceivedDay := some pDay
        revocationDecisionDay := some dDay
        serviceMode := .deliveredAtFiscalDomicile dDay
        administrativeAppealFiled := .yes }) =
      .value .appealAtMinistryOfFinanceCentralApparatusDoesNotSuspendRevocationArt435_3_12_3_13 := by
  simp [evalArt435HighRiskRevocationAndAppeal, Core.Verdict.map, h]

/-- Art. 435(2) + HG pt. 160(1): distillates are NEVER prohibited under Art. 435(2) for any valid ABV in [0, 100]. -/
theorem art435_2_distillates_excluded_hg160_1 (abv : Rat) (h0 : ¬ abv < 0) (h100 : ¬ abv > 100)
    (tm prov m421 cons : Art435TriState) :
    evalArt435AlcoholAndMarkingRestrictions
      { practice := .ethylAlcoholBulkSaleOrBeverageRawMaterialArt435_2 abv true
        hasTrademarkOrLicenseProofAndProducerOnPackaging := tm
        legalProvenanceDocumented := prov
        illegalProvenanceEstablished := none
        productSubjectToArt421Marking := m421
        buyerIsConsumerOG99_2000 := cons } =
      .value { complianceOutcome := .permittedOutsideArt435_1_or_2_Prohibition } := by
  simp [evalArt435AlcoholAndMarkingRestrictions, h0, h100]

/-- Art. 435(11): consumer premium sales of Art. 421 marked excisable products are ALWAYS prohibited. -/
theorem art435_11_consumer_premium_sales_marked_prohibited (tm prov : Art435TriState) :
    evalArt435AlcoholAndMarkingRestrictions
      { practice := .premiumSaleToConsumerArt435_11
        hasTrademarkOrLicenseProofAndProducerOnPackaging := tm
        legalProvenanceDocumented := prov
        illegalProvenanceEstablished := none
        productSubjectToArt421Marking := .yes
        buyerIsConsumerOG99_2000 := .yes } =
      .value { complianceOutcome := .prohibitedConsumerPremiumSaleMarkedGoodsArt435_11 } := rfl

/-- Art. 435(10): unauthorized sale of raw tobacco in Romania triggers sanction excise at 634 lei/kg in April 2026. -/
theorem art435_10_unauthorized_raw_tobacco_excise_apr2026 (q : Rat) (hq : ¬ q < 0)
    (dir doc : Art435TriState) :
    evalArt435RawTobaccoTradingAndSanction
      { material := .unprocessedTobaccoLeavesBeforeFermentationArt435_9_1
        sellerIsAuthorizedTobaccoProductionWarehouseHG162_2 := .no
        sellerHoldsArt435_9_aCustomsAuthorization := .no
        recipient := .otherUnauthorizedRecipientInRo
        directTransportToAuthorizedFacility := dir
        movementInRomaniaByArt435_9_aOperator := none
        accompaniedByDocWithAuthorizationNumber := doc
        breachDay := some (ymd 2026 4 15)
        quantityKg := some q } =
      .value {
        complianceStatus := .breachMissingArt435_9_aAuthorization
        sanctionExciseArt435_10 := .sanctionExciseDueOtherSmokingTobaccoRateArt435_10 (q * 634)
      } := by
  have hr : otherSmokingTobaccoRateBoundedOpt (ymd 2026 4 15) = some 634 := by decide +kernel
  simp [evalArt435RawTobaccoTradingAndSanction, hr, hq]

/-- Concrete kernel regression checks across all seven Art. 435 evaluators. -/
theorem art435_kernel_regressions :
    -- 1. Small still-wine producer selling own wine only -> exempt under Art. 435(5)/(5^1)
    (evalArt435WholesaleRetailRegistrationAndExemptions
      { activityKind := .wholesaleAlcoholTobaccoOrListedEnergyWithStorage
        operatorExemptionStatus := .smallIndependentStillWineProducerOwnProductionOnly
        energyWithoutStorageBuyer := .notApplicableNotEnergyWithoutStorage
        relyingOnTacitApproval := .no
        hasRegistrationDataChange := .no
        changeDate := none
        changeNoticeDate := none } =
      .value {
        attestationStatus := .exemptWholesaleAttestationArt435_5_or_5_1
        buyerRestrictionArt435_3_16 := .notApplicableNotEnergyWithoutStorage
        changeNoticeStatus := .noChangeReportedOrNotRegisteredOperator
      }) ∧
    -- 2. Art. 435(3^15) LPG wholesaler with 300k criminal prejudice & 250k existing guarantee -> 50k top-up
    (evalArt435WholesaleGuaranteesAndAssets
      { productScope := .lpgHeavyFuelOilNonWineAlcoholOrTobaccoOnlyArt435_3_15
        existingGuaranteeArt348Lei := 250000
        criminalPrejudiceAssessed := .yes
        assessedPrejudiceLei := some 300000
        ownedTangibleFixedAssetsAppraisedLei := none
        hasValuationReport := .no } =
      .value {
        guaranteeBand := .tier250000LeiArt435_3_15 300000
        replenishmentStatus := .topUpRequiredLei 50000
        fixedAssetRequirement := .notRequiredOutsideArt435_3_14
      }) ∧
    -- 3. Art. 435(3^1)-(3^7) high-risk wholesaler: 100k declared excise -> 120k guarantee, 6 days overdue -> auto-extends
    (evalArt435HighRiskWholesalerRegime
      { wholesalerWithoutStorageHoldingInThirdPartyWarehouse := .yes
        marketingNoticeProductsArt435_3_3 := some true
        riskCriterionArt367_1_3 := .fiscalDomicileAtLawOfficePt4
        consecutiveCleanMonthsSinceFirstDeclaration := 2
        noEnforcedAnafArrearsConfirmedByAuthority := .no
        declaredReleaseExciseLei := some 100000
        assessedCriminalPrejudiceLei := some 0
        expectedExhaustionDay := some (ymd 2026 5 20)
        exhaustionNoticeDay := some (ymd 2026 5 17)
        anafArrearsDaysOverdue := some 6
        anafComplianceVerifiedForGuaranteeRelease := .no } =
      .value {
        highRiskStatus := .highFiscalRiskAppliesCommissionNotifiesArt435_3_4_3_5
        selfDeclaration := .declareIntendedReleaseQuantityToCustomsArt435_3_1
        guarantee120Pct := .required120PctOrPrejudiceLei 120000
        exhaustionNoticeArt435_3_3 := .timelyNoticeAtLeast3CalendarDaysBeforeExhaustion (ymd 2026 5 17)
        extensionAndRelease := .guaranteeAutomaticallyExtendsToAnafArrearsOver5DaysArt435_3_7
      }) ∧
    -- 4. Art. 435(3^10)-(3^13) revocation: proposal 2026-06-01, decision 2026-06-04 (timely <= 3 days), door posted 2026-06-05
    (evalArt435HighRiskRevocationAndAppeal
      { ground := .exceededDeclaredQuantityArt435_3_1LitB
        hasControlBodyProposal := .yes
        proposalReceivedDay := some (ymd 2026 6 1)
        revocationDecisionDay := some (ymd 2026 6 4)
        serviceMode := .operatorAbsentPostedOnDoorCPF47_9 (ymd 2026 6 5)
        administrativeAppealFiled := .yes } =
      .value {
        revocationOutcome := .revocationMandatoryWithin3CalendarDaysTimely (ymd 2026 6 4)
        communicationStatus := .deemedCommunicatedOnDoorPostingDayArt435_3_11 (ymd 2026 6 5)
        appealAndSuspensionEffect := .appealAtMinistryOfFinanceCentralApparatusDoesNotSuspendRevocationArt435_3_12_3_13
      }) ∧
    -- 5. HG pt. 163(4): the net surplus exceeds the study limit. Payment follows CPF Art. 155(2).
    (evalArt435EnergyResiduesAndDiscrepancies
      { scenario := .annualInventoryDiscrepancyOutsideSuspensionHG163_2_b
        customsCountersignedDocsPresentHG161 := .unknown
        hasAuthorizedTechnicalStudyHG163 := .yes
        warehousekeeperAdjustedSalesDocsHG163_6 := .no
        plusDiscrepancyQty := some 800
        minusDiscrepancyQty := some 300
        studyToleranceLimitQty := some 300
        eventOrInventoryDay := some (ymd 2026 11 20)
        inventoryCompletionDay := some (ymd 2026 11 21)
        priorCustomsNoticeDay := some (ymd 2026 11 13) } =
      .value {
        outcome := .exciseChargeableOnSurplusQtyHG163 500
        inventoryNotice := .timelyInventoryNoticeHG163_2_b
        discrepancyPayment := .payableArt345_1 (ymd 2026 11 21) (ymd 2026 12 21)
      }) := by
  decide +kernel

end RoFiscal.Articles.Art435
