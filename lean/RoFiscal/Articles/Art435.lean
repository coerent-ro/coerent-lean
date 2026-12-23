-- ABOUTME: Implements Fiscal Code Article 435 (Title VIII — Conditions for distribution and commercialization of excisable goods, wholesale/retail attestations, high-risk wholesalers, guarantees, raw tobacco, alcohol/marking restrictions, and energy residues/discrepancies).
-- ABOUTME: Covers Art. 435(1)-(14) (incl. (3^1)-(3^17), (5^1), (9^1)), FC Art. 367(1^3) risk criteria, HG 1/2016 Title VIII pts. 160-163, CPF Art. 75/155(2) 2025-2032 calendar bounds, and universal Lean proofs without false defaults.

import RoFiscal.Core.Time
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Parameters.Excise
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art435

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-!
# Fiscal Code Article 435 — Conditions for Distribution & Commercialization (Titlul VIII)

Primary statutory sources:
- Law 227/2015 (Fiscal Code, 10 Dec 2026 snapshot): Art. 435(1)-(14) including `(3^1)-(3^17)`, `(5^1)`,
  and `(9^1)`, plus cross-referenced Art. 367(1^3) (high fiscal risk criteria), Art. 345(1), Art. 348(1),
  Art. 359(1), Art. 421, and the Annex 1 "other smoking tobacco" rates (`otherSmokingTobaccoExcise`).
- OUG 54/2026 Art. 10(1) pct. 9: Art. 435(11^1) and (11^2), the bans on cigarette advertising lotteries and free
  cigarettes, in force from 18 January 2027.
- Implementing norms: HG 1/2016 Title VIII `pct. 160` (sanitary alcohol consumers, distillates carve-out,
  wholesale exclusions for fuel cards/aviation/NATO-EU forces, alcohol delivery docs), `pct. 161` (energy
  residues and used oils), `pct. 162` (raw/partially processed tobacco warehouse carve-out), and `pct. 163`
  (outside-suspension energy quantity discrepancies).
- Fiscal Procedure Code (Law 207/2015): Art. 47(8)-(10), Art. 75, Art. 155(2), Art. 157.

All seven public evaluators preserve uncertainty with explicit `undeterminedNeedsEvidence` constructors
and leave Art. 435(3^9) (delegation to joint ANAF/AVR monitoring order) candidly outside executable scope.
-/

/-- Reusable three-state factual flag for Art. 435 evaluators. -/
inductive Art435TriStatus where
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
    seekPrevWorkingDays roHolidaysFullSpan (n * 4 + 14) targetDay n

/-! ## 1. Art. 435(3), (3^16), (4), (5), (5^1), (13), (14) — Wholesale/Retail Registration, Exemptions & 30-Day Change Notice -/

/-- Commercialization activity evaluated for Art. 435(3), (3^16), (4), (5), (5^1) and HG pt. 160(2^1). -/
inductive Art435ActivityKind where
  | wholesaleAlcoholTobaccoOrListedEnergyWithStorage
  | wholesaleAlcoholTobaccoOrListedEnergyWithoutStorage
  | wholesaleEnergyWithoutStorageOnly
  | retailListedEnergyProducts
  | retailAlcoholOrTobaccoOnly
  | fuelCardResaleFromRetailStationsHg160_2_1
  | aviationFuelIntermediaryHg160_2_1
  | armedForcesEnergySupplyContractorHg160_2_1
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
  relyingOnTacitApproval : Art435TriStatus
  hasRegistrationDataChange : Art435TriStatus
  changeDate : Option Day
  changeNoticeDate : Option Day
deriving DecidableEq, Repr

inductive Art435AttestationRequirementStatus where
  | wholesaleAttestationRequiredByCommissionArt435_3
  | retailEnergyRegistrationRequiredByCustomsArt435_4
  | exemptWholesaleAttestationArt435_5_or_5_1
  | excludedFromWholesaleRequiresCommissionNoticeHg160_2_1_2_2
  | noArt435_3_or_4_RegistrationRequired
  | invalidTacitApprovalExcludedArt435_3_4
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435BuyerRestrictionStatus where
  | buyerPermittedArt435_3_16
  | buyerProhibitedArt435_3_16_OnlyFinalConsumerOrFuelStation
  | notApplicableNotEnergyWithoutStorage
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435ChangeNoticeStatus where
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
  attestationStatus : Art435AttestationRequirementStatus
  buyerRestrictionArt435_3_16 : Art435BuyerRestrictionStatus
  changeNoticeStatus : Art435ChangeNoticeStatus
  missingFacts : List FactKey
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
  let attestation : Art435AttestationRequirementStatus :=
    match f.activityKind with
    | .unknownActivity => .undeterminedNeedsEvidence
    | .otherOutsideArt435_3_4 | .retailAlcoholOrTobaccoOnly =>
        .noArt435_3_or_4_RegistrationRequired
    | .fuelCardResaleFromRetailStationsHg160_2_1
    | .aviationFuelIntermediaryHg160_2_1
    | .armedForcesEnergySupplyContractorHg160_2_1 =>
        .excludedFromWholesaleRequiresCommissionNoticeHg160_2_1_2_2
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
  let buyerRes : Art435BuyerRestrictionStatus :=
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
  let noticeRes : Art435ChangeNoticeStatus :=
    match f.hasRegistrationDataChange, attestation with
    | .no, _ | _, .exemptWholesaleAttestationArt435_5_or_5_1
    | _, .excludedFromWholesaleRequiresCommissionNoticeHg160_2_1_2_2
    | _, .noArt435_3_or_4_RegistrationRequired => .noChangeReportedOrNotRegisteredOperator
    | .unknown, _ | _, .undeterminedNeedsEvidence => .undeterminedNeedsEvidence
    | .yes, _ =>
        let retail := f.activityKind == .retailListedEnergyProducts
        match f.changeDate with
        | none => .changeNoticeRequiredWithin30DaysNeedsDates
        | some chDay =>
            -- CPF Art. 75 and CPC Art. 181 exclude the starting and expiry days.
            match evalNextWorkingDayVerdict (chDay + 31) with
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
    missingFacts :=
      if noticeRes == .changeNoticeRequiredWithin30DaysNeedsDates && f.changeDate.isNone then
        [.inputFact "f_change_date" []]
      else []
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
  criminalPrejudiceAssessed : Art435TriStatus
  assessedPrejudiceLei : Option Rat
  ownedTangibleFixedAssetsAppraisedLei : Option Rat
  hasValuationReport : Art435TriStatus
deriving DecidableEq, Repr

inductive Art435GuaranteeBandStatus where
  | tier2500000LeiArt435_3_14_ExemptFrom3_15Via3_17 (requiredGuaranteeLei : Rat)
  | tier250000LeiArt435_3_15 (requiredGuaranteeLei : Rat)
  | noGuaranteeUnder3_14_or_3_15_WineOnly
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435ReplenishmentStatus where
  | guaranteeSufficientNoTopUpNeeded
  | topUpRequiredLei (additionalLei : Rat)
  | noGuaranteeRequired
  | undeterminedNeedsPrejudiceOrScopeEvidence
deriving DecidableEq, Repr

inductive Art435FixedAssetStatus where
  | meets2500000LeiAppraisedFixedAssetRequirementArt435_3_14_b
  | failsFixedAssetRequirementBelow2500000LeiOrNoValuationReport
  | notRequiredOutsideArt435_3_14
  | undeterminedNeedsAssetOrValuationEvidence
deriving DecidableEq, Repr

structure Art435GuaranteeResult where
  guaranteeBand : Art435GuaranteeBandStatus
  replenishmentStatus : Art435ReplenishmentStatus
  fixedAssetRequirement : Art435FixedAssetStatus
  missingFacts : List FactKey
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
        missingFacts := []
      }
  | .wineOnlyExemptFrom3_14_and_3_15Guarantees =>
      .value {
        guaranteeBand := .noGuaranteeUnder3_14_or_3_15_WineOnly
        replenishmentStatus := .noGuaranteeRequired
        fixedAssetRequirement := .notRequiredOutsideArt435_3_14
        missingFacts := []
      }
  | scope =>
      let large := scope != .lpgHeavyFuelOilNonWineAlcoholOrTobaccoOnlyArt435_3_15
      let base : Rat := if large then 2500000 else 250000
      let target : Option Rat :=
        match f.criminalPrejudiceAssessed with
        | .yes => f.assessedPrejudiceLei.map (RatUtil.maxRat base)
        | .no => some base
        | .unknown => none
      let band : Art435GuaranteeBandStatus :=
        match target with
        | none => .undeterminedNeedsEvidence
        | some amt =>
            if large then .tier2500000LeiArt435_3_14_ExemptFrom3_15Via3_17 amt
            else .tier250000LeiArt435_3_15 amt
      let repl : Art435ReplenishmentStatus :=
        match target with
        | none => .undeterminedNeedsPrejudiceOrScopeEvidence
        | some amt =>
            if f.existingGuaranteeArt348Lei ≥ amt then .guaranteeSufficientNoTopUpNeeded
            else .topUpRequiredLei (amt - f.existingGuaranteeArt348Lei)
      let assets : Art435FixedAssetStatus :=
        if !large then .notRequiredOutsideArt435_3_14
        else match f.hasValuationReport, f.ownedTangibleFixedAssetsAppraisedLei with
        | .no, _ => .failsFixedAssetRequirementBelow2500000LeiOrNoValuationReport
        | _, some a =>
            if a < 2500000 then .failsFixedAssetRequirementBelow2500000LeiOrNoValuationReport
            else if f.hasValuationReport == .yes then .meets2500000LeiAppraisedFixedAssetRequirementArt435_3_14_b
            else .undeterminedNeedsAssetOrValuationEvidence
        | _, none => .undeterminedNeedsAssetOrValuationEvidence
      let mf : List FactKey :=
        (if repl == .undeterminedNeedsPrejudiceOrScopeEvidence && f.criminalPrejudiceAssessed == .yes &&
            f.assessedPrejudiceLei.isNone then
          [.inputFact "f_assessed_prejudice_lei" []]
        else []) ++
        (if assets == .undeterminedNeedsAssetOrValuationEvidence && f.hasValuationReport == .yes &&
            f.ownedTangibleFixedAssetsAppraisedLei.isNone then
          [.inputFact "f_owned_tangible_fixed_assets_appraised_lei" []]
        else [])
      .value { guaranteeBand := band, replenishmentStatus := repl, fixedAssetRequirement := assets, missingFacts := mf }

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
  wholesalerWithoutStorageHoldingInThirdPartyWarehouse : Art435TriStatus
  marketingNoticeProductsArt435_3_3 : Option Bool
  riskCriterionArt367_1_3 : Art367_1_3RiskCriterion
  consecutiveCleanMonthsSinceFirstDeclaration : Nat
  noEnforcedAnafArrearsConfirmedByAuthority : Art435TriStatus
  declaredReleaseExciseLei : Option Rat
  assessedCriminalPrejudiceLei : Option Rat
  expectedExhaustionDay : Option Day
  exhaustionNoticeDay : Option Day
  anafArrearsDaysOverdue : Option Nat
  anafComplianceVerifiedForGuaranteeRelease : Art435TriStatus
deriving DecidableEq, Repr

inductive Art435HighRiskStatus where
  | highFiscalRiskAppliesCommissionNotifiesArt435_3_4_3_5
  | exitedHighFiscalRiskAfter36CleanMonthsArt435_3_8
  | notHighFiscalRiskStandardWholesaleRegime
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435DeclarationStatus where
  | declareIntendedReleaseQuantityToCustomsArt435_3_1
  | noDeclarationRequiredArt435_3_1
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435HighRiskGuaranteeStatus where
  | required120PctOrPrejudiceLei (requiredLei : Rat)
  | minimum120PctPendingPrejudiceAssessment (minimumLei : Rat)
  | needsDeclaredExciseAmountArt435_3_1_3_2
  | notApplicableOutsideHighRiskRegime
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435ExhaustionNoticeStatus where
  | needsMarketingScopeArt435_3_3
  | outsideNoticeProductOrMarketingScopeArt435_3_3
  | timelyNoticeAtLeast3CalendarDaysBeforeExhaustion (latestNoticeDay : Day)
  | lateNoticeUnder3CalendarDaysBeforeExhaustion (latestNoticeDay : Day)
  | noticeRequiredByLatestDayArt435_3_3 (latestNoticeDay : Day)
  | noticeRequired3DaysPriorNeedsDates
  | notApplicableOutsideHighRiskRegime
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435GuaranteeExtensionAndReleaseStatus where
  | guaranteeAutomaticallyExtendsToAnafArrearsOver5DaysArt435_3_7
  | guaranteeMayBeReleasedAnafComplianceVerifiedArt435_3_6
  | guaranteeHeldPendingAnafComplianceVerificationArt435_3_6
  | notApplicableOutsideHighRiskRegime
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art435HighRiskResult where
  highRiskStatus : Art435HighRiskStatus
  selfDeclaration : Art435DeclarationStatus
  guarantee120Pct : Art435HighRiskGuaranteeStatus
  exhaustionNoticeArt435_3_3 : Art435ExhaustionNoticeStatus
  extensionAndRelease : Art435GuaranteeExtensionAndReleaseStatus
  missingFacts : List FactKey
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
    let risk : Art435HighRiskStatus :=
      if f.consecutiveCleanMonthsSinceFirstDeclaration ≥ 36 &&
          f.noEnforcedAnafArrearsConfirmedByAuthority == .yes then
        .exitedHighFiscalRiskAfter36CleanMonthsArt435_3_8
      else if f.riskCriterionArt367_1_3 == .noneSatisfied then .notHighFiscalRiskStandardWholesaleRegime
      else if f.riskCriterionArt367_1_3 == .unknownRiskStatus ||
          (f.consecutiveCleanMonthsSinceFirstDeclaration ≥ 36 &&
           f.noEnforcedAnafArrearsConfirmedByAuthority == .unknown) then .undeterminedNeedsEvidence
      else .highFiscalRiskAppliesCommissionNotifiesArt435_3_4_3_5
    let declaration : Art435DeclarationStatus :=
      match risk, f.wholesalerWithoutStorageHoldingInThirdPartyWarehouse with
      | .exitedHighFiscalRiskAfter36CleanMonthsArt435_3_8, _
      | .notHighFiscalRiskStandardWholesaleRegime, _ | _, .no => .noDeclarationRequiredArt435_3_1
      | .undeterminedNeedsEvidence, _ | _, .unknown => .undeterminedNeedsEvidence
      | _, .yes => .declareIntendedReleaseQuantityToCustomsArt435_3_1
    let guarantee : Art435HighRiskGuaranteeStatus :=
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
    let notice : Art435ExhaustionNoticeStatus :=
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
    let extension : Art435GuaranteeExtensionAndReleaseStatus :=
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
    let mf : List FactKey :=
      (if declaration == .declareIntendedReleaseQuantityToCustomsArt435_3_1 then
        (if f.declaredReleaseExciseLei.isNone then [.inputFact "f_declared_release_excise_lei" []] else []) ++
        (if f.assessedCriminalPrejudiceLei.isNone then [.inputFact "f_assessed_criminal_prejudice_lei" []] else []) ++
        (if f.anafArrearsDaysOverdue.isNone then [.inputFact "f_anaf_arrears_days_overdue" []] else [])
      else []) ++
      (if notice == .needsMarketingScopeArt435_3_3 && f.marketingNoticeProductsArt435_3_3.isNone then
        [.inputFact "f_marketing_notice_products_art435_3_3" []]
      else if notice == .noticeRequired3DaysPriorNeedsDates && f.expectedExhaustionDay.isNone then
        [.inputFact "f_expected_exhaustion_date" []]
      else [])
    .value {
      highRiskStatus := risk
      selfDeclaration := declaration
      guarantee120Pct := guarantee
      exhaustionNoticeArt435_3_3 := notice
      extensionAndRelease := extension
      missingFacts := mf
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
  | operatorAbsentPostedOnDoorCpf47_9 (postingDay : Day)
  | receiptRefusedPostedOnDoorCpf47_10 (postingDay : Day)
  | notYetServed
deriving DecidableEq, Repr

structure Art435RevocationFacts where
  ground : Art435RevocationGround
  hasControlBodyProposal : Art435TriStatus
  proposalReceivedDay : Option Day
  revocationDecisionDay : Option Day
  serviceMode : Art435ServiceMode
  administrativeAppealFiled : Art435TriStatus
deriving DecidableEq, Repr

inductive Art435RevocationDecisionStatus where
  | revocationMandatoryWithin3CalendarDaysTimely (deadlineDay : Day)
  | revocationMandatoryExceeded3CalendarDaysDeadline (deadlineDay : Day)
  | revocationMandatoryByDeadlineDay (deadlineDay : Day)
  | revocationMandatoryNeedsProposalDate
  | noRevocationWithoutControlProposalOrGround
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435CommunicationStatus where
  | communicatedOnDeliveryDayArt435_3_11 (effectiveDay : Day)
  | deemedCommunicatedOnDoorPostingDayArt435_3_11 (effectiveDay : Day)
  | pendingServiceAtFiscalDomicile
  | undeterminedNeedsDecisionEvidence
  | notApplicableNoRevocation
deriving DecidableEq, Repr

inductive Art435AppealEffectStatus where
  | appealAtMinistryOfFinanceCentralApparatusDoesNotSuspendRevocationArt435_3_12_3_13
  | noAdministrativeAppealFiled
  | undeterminedNeedsDecisionEvidence
  | notApplicableNoRevocation
  | undeterminedNeedsAppealStatus
deriving DecidableEq, Repr

structure Art435RevocationResult where
  revocationOutcome : Art435RevocationDecisionStatus
  communicationStatus : Art435CommunicationStatus
  appealAndSuspensionEffect : Art435AppealEffectStatus
  missingFacts : List FactKey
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
        missingFacts := []
      }
  | .unknownGround, _ | _, .unknown =>
      .value {
        revocationOutcome := .undeterminedNeedsEvidence
        communicationStatus := .undeterminedNeedsDecisionEvidence
        appealAndSuspensionEffect := .undeterminedNeedsDecisionEvidence
        missingFacts := []
      }
  | .breachOfArt435_3_1_to_3_3_ObligationsLitA, .yes
  | .exceededDeclaredQuantityArt435_3_1LitB, .yes =>
      let serviceDay := match f.serviceMode with
        | .deliveredAtFiscalDomicile d | .operatorAbsentPostedOnDoorCpf47_9 d
        | .receiptRefusedPostedOnDoorCpf47_10 d => some d
        | .notYetServed => none
      let before (a b : Option Day) := match a, b with
        | some x, some y => decide (x < y)
        | _, _ => false
      if before f.revocationDecisionDay f.proposalReceivedDay ||
          before serviceDay f.revocationDecisionDay || before serviceDay f.proposalReceivedDay then
        .blocked (.conflict 435 435)
      else
      let revOut : Art435RevocationDecisionStatus :=
        match f.proposalReceivedDay, f.revocationDecisionDay with
        | none, _ => .revocationMandatoryNeedsProposalDate
        | some pDay, none => .revocationMandatoryByDeadlineDay (pDay + 3)
        | some pDay, some dDay =>
            let due := pDay + 3
            if dDay ≤ due then .revocationMandatoryWithin3CalendarDaysTimely due
            else .revocationMandatoryExceeded3CalendarDaysDeadline due
      let commOut : Art435CommunicationStatus :=
        match f.serviceMode with
        | .deliveredAtFiscalDomicile d => .communicatedOnDeliveryDayArt435_3_11 d
        | .operatorAbsentPostedOnDoorCpf47_9 d | .receiptRefusedPostedOnDoorCpf47_10 d =>
            .deemedCommunicatedOnDoorPostingDayArt435_3_11 d
        | .notYetServed =>
            if f.revocationDecisionDay.isSome then .pendingServiceAtFiscalDomicile
            else .undeterminedNeedsDecisionEvidence
      let appOut : Art435AppealEffectStatus :=
        if f.revocationDecisionDay.isNone && serviceDay.isNone then .undeterminedNeedsDecisionEvidence
        else match f.administrativeAppealFiled with
        | .yes => .appealAtMinistryOfFinanceCentralApparatusDoesNotSuspendRevocationArt435_3_12_3_13
        | .no => .noAdministrativeAppealFiled
        | .unknown => .undeterminedNeedsAppealStatus
      let needsDecisionDay : Bool :=
        match revOut with
        | .revocationMandatoryNeedsProposalDate | .revocationMandatoryByDeadlineDay _ => true
        | _ => false
      let mf : List FactKey :=
        (if revOut == .revocationMandatoryNeedsProposalDate && f.proposalReceivedDay.isNone then
          [.inputFact "f_proposal_received_date" []]
        else []) ++
        (if needsDecisionDay && (f.serviceMode != .notYetServed || f.administrativeAppealFiled == .yes) &&
            f.revocationDecisionDay.isNone then
          [.inputFact "f_revocation_decision_date" []]
        else [])
      .value {
        revocationOutcome := revOut
        communicationStatus := commOut
        appealAndSuspensionEffect := appOut
        missingFacts := mf
      }

/-! ## 5. Art. 435(1), (2), (6), (7), (11)-(11^2) & HG pt. 160 — Alcohol, Packaging, Provenance & Promotions -/

/-- First day of the bans of Art. 435(11^1) and (11^2) and of Art. 449(2)(u): 30 days from the publication of
    OUG 54/2026 on 19 December 2026 (Art. 69(2)(d)). -/
def cigarettePromotionBanFirstDay : Day := ymd 2026 12 19 + 30

/-- Commercial practice evaluated under Art. 435(1), (2), (6), (7), (11)-(11^2) and HG pt. 160(1), (3)-(6). -/
inductive Art435CommercialPractice where
  | sanitaryAlcoholBulkSaleToConsumersArt435_1
  | sanitaryAlcoholNonConsumerOrPackagedSale
  | ethylAlcoholBulkSaleOrBeverageRawMaterialArt435_2 (abvPercent : Rat) (isDistillate : Bool)
  | producerAlcoholDeliveryToDistributorOrWholesalerArt435_6
  | producerWineDeliveryHg160_5 (hasAuthorizedAnalysisCopy : Art435TriStatus)
  | beerReleaseHg160_6 (hasProducerQualityEvidence : Art435TriStatus) (cerealPlatoPercent : Option Rat)
  | fermentedBeverageReleaseHg160_6 (hasProducerQualityEvidence : Art435TriStatus) (fruitAlcoholPercent : Option Rat)
  | holdingAlcoholTobaccoOrEnergyByTraderArt435_7
  | premiumSaleToConsumerArt435_11
  | cigaretteAdvertisingLotteryArt435_11_1
  | freeCigarettesArt435_11_2
  | unknownPractice
deriving DecidableEq, Repr

/-- `conductDay` is the day of the practice. Only the bans of Art. 435(11^1) and (11^2) depend on it.
    `cigaretteLotteryTargetsConsumers` says whether an advertising lottery promotes cigarettes to consumers
    (Art. 435(11^1), "pentru promovarea către consumatori a țigaretelor"), whether or not anyone buys. -/
structure Art435AlcoholAndMarkingFacts where
  practice : Art435CommercialPractice
  hasTrademarkOrLicenceProofAndProducerOnPackaging : Art435TriStatus
  legalProvenanceDocumented : Art435TriStatus
  illegalProvenanceEstablished : Option Bool
  productSubjectToArt421Marking : Art435TriStatus
  buyerIsConsumerOg99_2000 : Art435TriStatus
  conductDay : Option Day := none
  cigaretteLotteryTargetsConsumers : Option Bool := none
deriving DecidableEq, Repr

inductive Art435PracticeComplianceStatus where
  | prohibitedSanitaryAlcoholBulkToConsumersArt435_1
  | prohibitedEthylAlcoholBelow96AbvArt435_2
  | permittedOutsideArt435_1_or_2_Prohibition
  | compliantProducerAlcoholDeliveryArt435_6
  | nonCompliantMissingTrademarkOrProducerInfoArt435_6
  | missingWineAnalysisCopyHg160_5
  | meetsQualityEvidenceRequirementHg160_6
  | failsQualityEvidenceRequirementHg160_6
  | compliantLegalProvenanceDocumentedArt435_7
  | illegalProvenanceNotEstablishedArt435_7
  | traderLiableForIllegalProvenanceArt435_7
  | prohibitedConsumerPremiumSaleMarkedGoodsArt435_11
  | permittedNotArt435_11ProhibitedPremiumSale
  | prohibitedCigaretteAdvertisingLotteryArt435_11_1
  | prohibitedFreeCigarettesToConsumersArt435_11_2
  | notProhibitedByArt435_11_1_or_11_2
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art435AlcoholAndMarkingResult where
  complianceOutcome : Art435PracticeComplianceStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Whether a cigarette lottery promotes cigarettes to consumers: the stated audience, or a buyer or recipient who is a
    consumer. One who is not says nothing about the audience of the promotion. -/
private def cigaretteLotteryAudience (f : Art435AlcoholAndMarkingFacts) : Option Bool :=
  if f.cigaretteLotteryTargetsConsumers.isNone && f.buyerIsConsumerOg99_2000 == .yes then some true
  else f.cigaretteLotteryTargetsConsumers

private def art435AlcoholMissingFacts (f : Art435AlcoholAndMarkingFacts)
    (outcome : Art435PracticeComplianceStatus) : List FactKey :=
  if outcome != .undeterminedNeedsEvidence then []
  else
    match f.practice with
    | .holdingAlcoholTobaccoOrEnergyByTraderArt435_7 =>
        if f.illegalProvenanceEstablished.isNone then [.inputFact "f_illegal_provenance_established" []] else []
    | .beerReleaseHg160_6 .yes none =>
        [.inputFact "f_practice_beer_release_hg160_6_cereal_plato_percent" []]
    | .fermentedBeverageReleaseHg160_6 .yes none =>
        [.inputFact "f_practice_fermented_beverage_release_hg160_6_fruit_alcohol_percent" []]
    | .cigaretteAdvertisingLotteryArt435_11_1 =>
        (if (cigaretteLotteryAudience f).isNone then [.inputFact "f_cigarette_lottery_targets_consumers" []] else []) ++
        (if f.conductDay.isNone then [.inputFact "f_conduct_date" []] else [])
    | .freeCigarettesArt435_11_2 =>
        if f.conductDay.isNone then [.inputFact "f_conduct_date" []] else []
    | _ => []

/-- Evaluates Art. 435(1) bulk sanitary alcohol ban (consumers per HG pt. 160(1)), Art. 435(2) <96.00% ABV
    ethyl alcohol ban (excluding distillates per HG pt. 160(1)), Art. 435(6) producer trademark/packaging
    requirements, Art. 435(7) trader illegal-provenance liability, Art. 435(11) consumer premium-sales
    prohibition on Art. 421 marked products, and, from 18 January 2027, the bans on advertising lotteries (OG 99/2000
    Art. 41(1)) that promote cigarettes to consumers, whatever the method, and on free cigarettes to consumers. -/
def evalArt435AlcoholAndMarkingRestrictions (f : Art435AlcoholAndMarkingFacts) :
    Verdict Art435AlcoholAndMarkingResult :=
  let vOut : Verdict Art435PracticeComplianceStatus :=
    match f.practice with
    | .unknownPractice => .value .undeterminedNeedsEvidence
    | .sanitaryAlcoholBulkSaleToConsumersArt435_1 => .value .prohibitedSanitaryAlcoholBulkToConsumersArt435_1
    | .sanitaryAlcoholNonConsumerOrPackagedSale => .value .permittedOutsideArt435_1_or_2_Prohibition
    | .ethylAlcoholBulkSaleOrBeverageRawMaterialArt435_2 abv isDist =>
        if abv < 0 || abv > 100 then .blocked (.conflict 435 435)
        else if isDist then .value .permittedOutsideArt435_1_or_2_Prohibition
        else if abv < 96 then .value .prohibitedEthylAlcoholBelow96AbvArt435_2
        else .value .permittedOutsideArt435_1_or_2_Prohibition
    | .producerWineDeliveryHg160_5 .no => .value .missingWineAnalysisCopyHg160_5
    | .producerWineDeliveryHg160_5 .unknown =>
        .value (if f.hasTrademarkOrLicenceProofAndProducerOnPackaging == .no then
          .nonCompliantMissingTrademarkOrProducerInfoArt435_6 else .undeterminedNeedsEvidence)
    | .producerWineDeliveryHg160_5 .yes | .producerAlcoholDeliveryToDistributorOrWholesalerArt435_6 =>
        match f.hasTrademarkOrLicenceProofAndProducerOnPackaging with
        | .yes => .value .compliantProducerAlcoholDeliveryArt435_6
        | .no => .value .nonCompliantMissingTrademarkOrProducerInfoArt435_6
        | .unknown => .value .undeterminedNeedsEvidence
    | .beerReleaseHg160_6 evidence share => checkQuality evidence share 30
    | .fermentedBeverageReleaseHg160_6 evidence share => checkQuality evidence share 50
    | .holdingAlcoholTobaccoOrEnergyByTraderArt435_7 =>
        match f.legalProvenanceDocumented, f.illegalProvenanceEstablished with
        | .yes, some true => .blocked (.conflict 435 435)
        | .yes, _ => .value .compliantLegalProvenanceDocumentedArt435_7
        | _, some true => .value .traderLiableForIllegalProvenanceArt435_7
        | _, some false => .value .illegalProvenanceNotEstablishedArt435_7
        | _, none => .value .undeterminedNeedsEvidence
    | .premiumSaleToConsumerArt435_11 =>
        match f.productSubjectToArt421Marking, f.buyerIsConsumerOg99_2000 with
        | .yes, .yes => .value .prohibitedConsumerPremiumSaleMarkedGoodsArt435_11
        | .no, _ | _, .no => .value .permittedNotArt435_11ProhibitedPremiumSale
        | _, _ => .value .undeterminedNeedsEvidence
    | .cigaretteAdvertisingLotteryArt435_11_1 =>
        .value (cigarettePromotion (cigaretteLotteryAudience f) .prohibitedCigaretteAdvertisingLotteryArt435_11_1)
    | .freeCigarettesArt435_11_2 =>
        let forConsumers := match f.buyerIsConsumerOg99_2000 with
          | .yes => some true
          | .no => some false
          | .unknown => none
        .value (cigarettePromotion forConsumers .prohibitedFreeCigarettesToConsumersArt435_11_2)
  Core.Verdict.bind vOut fun outcome =>
    .value { complianceOutcome := outcome, missingFacts := art435AlcoholMissingFacts f outcome }
where
  /-- Art. 435(11^1), (11^2): the ban covers consumers and starts on `cigarettePromotionBanFirstDay`. -/
  cigarettePromotion (forConsumers : Option Bool) (prohibited : Art435PracticeComplianceStatus) :
      Art435PracticeComplianceStatus :=
    if forConsumers == some false || f.conductDay.any (· < cigarettePromotionBanFirstDay) then
      .notProhibitedByArt435_11_1_or_11_2
    else if forConsumers == some true && f.conductDay.isSome then prohibited
    else .undeterminedNeedsEvidence
  checkQuality (evidence : Art435TriStatus) (share : Option Rat) (limit : Rat) :
      Verdict Art435PracticeComplianceStatus :=
    match share with
    | none =>
        .value (if evidence == .no then .failsQualityEvidenceRequirementHg160_6
                else .undeterminedNeedsEvidence)
    | some pct =>
        if pct < 0 || pct > 100 then .blocked (.conflict 435 435)
        else if pct ≤ limit || evidence == .no then .value .failsQualityEvidenceRequirementHg160_6
        else if evidence == .yes then .value .meetsQualityEvidenceRequirementHg160_6
        else .value .undeterminedNeedsEvidence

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
  sellerIsAuthorizedTobaccoProductionWarehouseHg162_2 : Art435TriStatus
  sellerHoldsArt435_9_aCustomsAuthorization : Art435TriStatus
  recipient : Art435RawTobaccoRecipient
  directTransportToAuthorizedFacility : Art435TriStatus
  movementInRomaniaByArt435_9_aOperator : Option Bool
  accompaniedByDocWithAuthorizationNumber : Art435TriStatus
  breachDay : Option Day
  quantityKg : Option Rat
deriving DecidableEq, Repr

inductive Art435RawTobaccoComplianceStatus where
  | compliantArt435_9
  | breachMissingArt435_9_aAuthorization
  | breachIneligibleRecipientOrNonDirectTransportArt435_9_b
  | breachMissingAuthorizationNumberOnTransportDocArt435_9_c
  | outsideArt435_9NotRawOrPartiallyProcessedTobacco
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435RawTobaccoSanctionStatus where
  | noSanctionExciseCompliantOrOutsideScope
  | sanctionDueNeedsBreachDate
  | sanctionDueNeedsQuantity
  | sanctionExciseDueOtherSmokingTobaccoRateArt435_10 (amountLei : Rat)
  | sanctionExciseDueRateNotPinnedOutsideAug2025ToMar2027
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art435RawTobaccoResult where
  complianceStatus : Art435RawTobaccoComplianceStatus
  sanctionExciseArt435_10 : Art435RawTobaccoSanctionStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Annex 1 level of "other smoking tobacco", in lei per kg, on the day of the breach; `none` before the first
    stored level. -/
def otherSmokingTobaccoRateOpt (d : Day) : Option Rat :=
  match RoFiscal.Parameters.Excise.otherSmokingTobaccoExcise.on d with
  | .inForce bani _ => some ((bani : Rat) / 100)
  | .beforeCoverage _ | .pendingAct _ => none

private def art435RawTobaccoMissingFacts (f : Art435RawTobaccoFacts)
    (comp : Art435RawTobaccoComplianceStatus) (sanction : Art435RawTobaccoSanctionStatus) : List FactKey :=
  (match sanction with
  | .sanctionDueNeedsBreachDate =>
      if f.breachDay.isNone then [.inputFact "f_breach_date" []] else []
  | .sanctionDueNeedsQuantity =>
      if f.quantityKg.isNone then [.inputFact "f_quantity_kg" []] else []
  | _ => []) ++
  (if comp == .undeterminedNeedsEvidence &&
      f.sellerIsAuthorizedTobaccoProductionWarehouseHg162_2 == .no &&
      f.accompaniedByDocWithAuthorizationNumber != .yes &&
      f.material != .unknownMaterial &&
      f.movementInRomaniaByArt435_9_aOperator.isNone then
    [.inputFact "f_movement_in_romania_by_art435_9_a_operator" []]
  else [])

/-- Evaluates Art. 435(9)(a)-(c), Art. 435(9^1) unprocessed-leaf inclusion, HG pt. 162(2) production-warehouse
    carve-out, and Art. 435(10) sanction excise calculated at the Annex 1 other-smoking-tobacco rate of the breach day. -/
def evalArt435RawTobaccoTradingAndSanction (f : Art435RawTobaccoFacts) : Verdict Art435RawTobaccoResult :=
  if f.quantityKg.getD 0 < 0 then
    .blocked (.conflict 435 435)
  else
    let (comp, sanction) : Art435RawTobaccoComplianceStatus × Art435RawTobaccoSanctionStatus :=
      match f.material with
      | .otherNotRawOrPartiallyProcessedTobacco =>
          (.outsideArt435_9NotRawOrPartiallyProcessedTobacco, .noSanctionExciseCompliantOrOutsideScope)
      | .unknownMaterial => (.undeterminedNeedsEvidence, .undeterminedNeedsEvidence)
      | .rawTobacco | .partiallyProcessedTobacco | .unprocessedTobaccoLeavesBeforeFermentationArt435_9_1 =>
          let sanctionAmt : Art435RawTobaccoSanctionStatus :=
            match f.breachDay with
            | none => .sanctionDueNeedsBreachDate
            | some day =>
                match otherSmokingTobaccoRateOpt day, f.quantityKg with
                | none, _ => .sanctionExciseDueRateNotPinnedOutsideAug2025ToMar2027
                | some _, none => .sanctionDueNeedsQuantity
                | some r, some qty => .sanctionExciseDueOtherSmokingTobaccoRateArt435_10 (qty * r)
          let authOk : Art435TriStatus :=
            if f.sellerIsAuthorizedTobaccoProductionWarehouseHg162_2 == .yes then .yes
            else if f.sellerHoldsArt435_9_aCustomsAuthorization == .yes then .yes
            else if f.sellerIsAuthorizedTobaccoProductionWarehouseHg162_2 == .no &&
                    f.sellerHoldsArt435_9_aCustomsAuthorization == .no then .no
            else .unknown
          if authOk == .no then (.breachMissingArt435_9_aAuthorization, sanctionAmt)
          else
            let recOk : Art435TriStatus :=
              match f.recipient with
              | .exportOrIntraEuRecipientOutsideRo => .yes
              | .otherUnauthorizedRecipientInRo => .no
              | .unknownRecipient => .unknown
              | .authorizedTobaccoProductionTaxWarehouseInRo | .authorizedFirstProcessingUnitInRo =>
                  f.directTransportToAuthorizedFacility
            if recOk == .no then (.breachIneligibleRecipientOrNonDirectTransportArt435_9_b, sanctionAmt)
            else if f.sellerIsAuthorizedTobaccoProductionWarehouseHg162_2 == .no &&
                    f.movementInRomaniaByArt435_9_aOperator == some true &&
                    f.accompaniedByDocWithAuthorizationNumber == .no then
              (.breachMissingAuthorizationNumberOnTransportDocArt435_9_c, sanctionAmt)
            else if authOk == .yes && recOk == .yes &&
                    (f.sellerIsAuthorizedTobaccoProductionWarehouseHg162_2 == .yes ||
                     f.movementInRomaniaByArt435_9_aOperator == some false ||
                     f.accompaniedByDocWithAuthorizationNumber == .yes) then
              (.compliantArt435_9, .noSanctionExciseCompliantOrOutsideScope)
            else
              (.undeterminedNeedsEvidence, .undeterminedNeedsEvidence)
    .value {
      complianceStatus := comp
      sanctionExciseArt435_10 := sanction
      missingFacts := art435RawTobaccoMissingFacts f comp sanction
    }

/-! ## 7. Art. 435(8), (12) & HG pts. 161, 163 — Energy Residues, Used Oils & Outside-Suspension Discrepancies -/

/-- Scenario under Art. 435(8)/HG pt. 161 (residues/used oils) or Art. 435(12)/HG pt. 163 (discrepancies). -/
inductive Art435EnergyComplianceScenario where
  | residueOrUsedOilTransferToProductionTaxWarehouseArt435_8
  | residueOrUsedOilTransferToNonWarehouseForProcessingArt435_8
  | residueOrUsedOilEnvironmentalTreatmentHg161
  | usedOilCollectedForHeatingUseHg161_4
  | usedOilTransferForHeatingHg161_5
  | residueDestructionHandoverHg161_6
  | transportDiscrepancyOutsideSuspensionHg163_2_a
  | annualInventoryDiscrepancyOutsideSuspensionHg163_2_b
  | discrepancyOutsideArt435_12
  | unknownScenario
deriving DecidableEq, Repr

structure Art435EnergyResidueAndDiscrepancyFacts where
  scenario : Art435EnergyComplianceScenario
  customsCountersignedDocsPresentHg161 : Art435TriStatus
  hasAuthorizedTechnicalStudyHg163 : Art435TriStatus
  warehousekeeperAdjustedSalesDocsHg163_6 : Art435TriStatus
  plusDiscrepancyQty : Option Rat
  minusDiscrepancyQty : Option Rat
  studyToleranceLimitQty : Option Rat
  eventOrInventoryDay : Option Day
  inventoryCompletionDay : Option Day
  priorCustomsNoticeDay : Option Day
deriving DecidableEq, Repr

inductive Art435EnergyRuleStatus where
  | permittedResidueTransferToProductionWarehouseArt435_8
  | prohibitedResidueTransferToNonWarehouseArt435_8
  | permittedEnvironmentalTreatmentOrDestructionHg161
  | missingCustomsCountersignatureOr5WorkingDayNoticeHg161
  | usedOilHeatingSubjectToArt355_4EquivalenceHg161_4
  | noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHg163
  | needsDiscrepancyQuantities
  | exciseChargeableOnSurplusQtyHg163 (taxableSurplusQty : Rat)
  | outsideArt435_12
  | calendarOutOf2025_2032RangeNeedsVerification
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art435InventoryNoticeStatus where
  | timelyInventoryNoticeHg163_2_b
  | missing5WorkingDayInventoryNoticeHg163_2_b
  | needsInventoryNoticeDates
  | undeterminedNeedsScenario
  | notAnnualInventory
  | calendarOutOf2025_2032RangeNeedsVerification
deriving DecidableEq, Repr

inductive Art435DiscrepancyPaymentStatus where
  | payableArt345_1 (chargeableDay paymentDeadlineDay : Day)
  | needsReceiptDate
  | needsInventoryCompletionDate
  | calendarOutOf2025_2032RangeNeedsVerification
  | noDiscrepancyExcise
  | outsideDiscrepancyScope
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art435EnergyResidueAndDiscrepancyResult where
  outcome : Art435EnergyRuleStatus
  inventoryNotice : Art435InventoryNoticeStatus
  discrepancyPayment : Art435DiscrepancyPaymentStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates Art. 435(8) and HG pt. 161 (energy residues/used oils transfers, customs countersignature,
    used-oil heating equivalence, 5-working-day destruction notice) and Art. 435(12) / HG pt. 163
    (outside-suspension transport and annual-inventory quantity discrepancies and study tolerances). -/
def evalArt435EnergyResiduesAndDiscrepancies (f : Art435EnergyResidueAndDiscrepancyFacts) :
    Verdict Art435EnergyResidueAndDiscrepancyResult :=
  let annual := f.scenario == .annualInventoryDiscrepancyOutsideSuspensionHg163_2_b
  let transport := f.scenario == .transportDiscrepancyOutsideSuspensionHg163_2_a
  if f.plusDiscrepancyQty.getD 0 < 0 || f.minusDiscrepancyQty.getD 0 < 0 || f.studyToleranceLimitQty.getD 0 < 0 ||
      (annual && match f.eventOrInventoryDay, f.inventoryCompletionDay with
        | some start, some finish => decide (finish < start)
        | _, _ => false) then
    .blocked (.conflict 435 435)
  else
    let notice : Art435InventoryNoticeStatus :=
      if f.scenario == .unknownScenario then .undeterminedNeedsScenario
      else if !annual then .notAnnualInventory
      else match f.eventOrInventoryDay, f.priorCustomsNoticeDay with
      | some ev, some sent =>
          match subtractWorkingDaysVerdict ev 5 with
          | .value latest =>
              if sent ≤ latest then .timelyInventoryNoticeHg163_2_b
              else .missing5WorkingDayInventoryNoticeHg163_2_b
          | _ => .calendarOutOf2025_2032RangeNeedsVerification
      | _, _ => .needsInventoryNoticeDates
    -- HG pt. 163(3)-(6) treats the discrepancy separately from the written notice.
    let outcome : Art435EnergyRuleStatus :=
      match f.scenario with
      | .unknownScenario => .undeterminedNeedsEvidence
      | .discrepancyOutsideArt435_12 => .outsideArt435_12
      | .residueOrUsedOilTransferToNonWarehouseForProcessingArt435_8 =>
          .prohibitedResidueTransferToNonWarehouseArt435_8
      | .usedOilCollectedForHeatingUseHg161_4 => .usedOilHeatingSubjectToArt355_4EquivalenceHg161_4
      | .residueOrUsedOilEnvironmentalTreatmentHg161 => .permittedEnvironmentalTreatmentOrDestructionHg161
      | .residueOrUsedOilTransferToProductionTaxWarehouseArt435_8 | .usedOilTransferForHeatingHg161_5 =>
          match f.customsCountersignedDocsPresentHg161 with
          | .yes =>
              if f.scenario == .usedOilTransferForHeatingHg161_5 then .usedOilHeatingSubjectToArt355_4EquivalenceHg161_4
              else .permittedResidueTransferToProductionWarehouseArt435_8
          | .no => .missingCustomsCountersignatureOr5WorkingDayNoticeHg161
          | .unknown => .undeterminedNeedsEvidence
      | .residueDestructionHandoverHg161_6 =>
          match f.eventOrInventoryDay, f.priorCustomsNoticeDay with
          | some ev, some sent =>
              match subtractWorkingDaysVerdict ev 5 with
              | .value latest =>
                  if sent ≤ latest then .permittedEnvironmentalTreatmentOrDestructionHg161
                  else .missingCustomsCountersignatureOr5WorkingDayNoticeHg161
              | _ => .calendarOutOf2025_2032RangeNeedsVerification
          | _, _ => .undeterminedNeedsEvidence
      | .transportDiscrepancyOutsideSuspensionHg163_2_a | .annualInventoryDiscrepancyOutsideSuspensionHg163_2_b =>
          let difference := f.plusDiscrepancyQty.bind fun plus =>
            if annual && plus > 0 then f.minusDiscrepancyQty.map (plus - ·) else some plus
          match difference with
          | none => .needsDiscrepancyQuantities
          | some qty =>
              if qty ≤ 0 then .noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHg163
              else match f.hasAuthorizedTechnicalStudyHg163 with
              | .unknown => .undeterminedNeedsEvidence
              | .no =>
                  if annual || f.warehousekeeperAdjustedSalesDocsHg163_6 == .no then
                    .exciseChargeableOnSurplusQtyHg163 qty
                  else if f.warehousekeeperAdjustedSalesDocsHg163_6 == .yes then
                    .noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHg163
                  else .undeterminedNeedsEvidence
              | .yes =>
                  -- The limit classifies the positive difference. The norm specifies no deductible allowance.
                  match f.studyToleranceLimitQty with
                  | none => .undeterminedNeedsEvidence
                  | some lim =>
                      if qty ≤ lim then .noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHg163
                      else .exciseChargeableOnSurplusQtyHg163 qty
    let payment : Art435DiscrepancyPaymentStatus :=
      match outcome with
      | .exciseChargeableOnSurplusQtyHg163 _ =>
          match (if annual then f.inventoryCompletionDay else f.eventOrInventoryDay) with
          | none => if annual then .needsInventoryCompletionDate else .needsReceiptDate
          | some event =>
              let (year, month, _) := civilFromDays event
              match following25WorkingDay year.toNat month with
              | .value due => .payableArt345_1 event due
              | _ => .calendarOutOf2025_2032RangeNeedsVerification
      | .noExciseDueDiscrepancyWithinStudyOrMinusOrAdjustedHg163 => .noDiscrepancyExcise
      | _ => if annual || transport || f.scenario == .unknownScenario then .undeterminedNeedsEvidence
             else .outsideDiscrepancyScope
    let mf : List FactKey :=
      ((if outcome == .needsDiscrepancyQuantities then
        (if f.plusDiscrepancyQty.isNone then [FactKey.inputFact "f_plus_discrepancy_qty" []] else []) ++
        (if annual && f.minusDiscrepancyQty.isNone then [FactKey.inputFact "f_minus_discrepancy_qty" []] else [])
      else []) ++
      (if outcome == .undeterminedNeedsEvidence && (transport || annual) &&
          f.hasAuthorizedTechnicalStudyHg163 == .yes && f.studyToleranceLimitQty.isNone then
        [FactKey.inputFact "f_study_tolerance_limit_qty" []]
      else []) ++
      (if notice == .needsInventoryNoticeDates ||
          (f.scenario == .residueDestructionHandoverHg161_6 && outcome == .undeterminedNeedsEvidence) then
        (if f.eventOrInventoryDay.isNone then [FactKey.inputFact "f_event_or_inventory_date" []] else []) ++
        (if f.priorCustomsNoticeDay.isNone then [FactKey.inputFact "f_prior_customs_notice_date" []] else [])
      else []) ++
      (if payment == .needsReceiptDate && f.eventOrInventoryDay.isNone then
        [FactKey.inputFact "f_event_or_inventory_date" []]
      else if payment == .needsInventoryCompletionDate && f.inventoryCompletionDay.isNone then
        [FactKey.inputFact "f_inventory_completion_date" []]
      else [])).eraseDups
    .value { outcome := outcome, inventoryNotice := notice, discrepancyPayment := payment, missingFacts := mf }

/-! ## 8. Universal Lean Invariants & Concrete Regression Proofs -/

/-- Art. 435(3^16): an energy wholesaler without storage is ALWAYS prohibited from selling to another
    wholesaler or intermediary. -/
theorem art435_3_16_energy_without_storage_prohibits_wholesaler_buyer
    (ex : Art435OperatorExemptionStatus) (tac ch : Art435TriStatus) (d1 d2 : Option Day) :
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
    (val : Art435TriStatus) :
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
    (m : Nat) (hm : m ≥ 36) (d1 d2 : Option Day) (ov : Option Nat) (ver : Art435TriStatus) :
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
    (tm prov m421 cons : Art435TriStatus) :
    evalArt435AlcoholAndMarkingRestrictions
      { practice := .ethylAlcoholBulkSaleOrBeverageRawMaterialArt435_2 abv true
        hasTrademarkOrLicenceProofAndProducerOnPackaging := tm
        legalProvenanceDocumented := prov
        illegalProvenanceEstablished := none
        productSubjectToArt421Marking := m421
        buyerIsConsumerOg99_2000 := cons } =
      .value { complianceOutcome := .permittedOutsideArt435_1_or_2_Prohibition, missingFacts := [] } := by
  simp [evalArt435AlcoholAndMarkingRestrictions, art435AlcoholMissingFacts, Core.Verdict.bind, h0, h100]

/-- Art. 435(11): consumer premium sales of Art. 421 marked excisable products are ALWAYS prohibited. -/
theorem art435_11_consumer_premium_sales_marked_prohibited (tm prov : Art435TriStatus) :
    evalArt435AlcoholAndMarkingRestrictions
      { practice := .premiumSaleToConsumerArt435_11
        hasTrademarkOrLicenceProofAndProducerOnPackaging := tm
        legalProvenanceDocumented := prov
        illegalProvenanceEstablished := none
        productSubjectToArt421Marking := .yes
        buyerIsConsumerOg99_2000 := .yes } =
      .value { complianceOutcome := .prohibitedConsumerPremiumSaleMarkedGoodsArt435_11, missingFacts := [] } := rfl

/-- Art. 435(10): unauthorized sale of raw tobacco in Romania triggers sanction excise at 634 lei/kg in April 2026. -/
theorem art435_10_unauthorized_raw_tobacco_excise_apr2026 (q : Rat) (hq : ¬ q < 0)
    (dir doc : Art435TriStatus) :
    evalArt435RawTobaccoTradingAndSanction
      { material := .unprocessedTobaccoLeavesBeforeFermentationArt435_9_1
        sellerIsAuthorizedTobaccoProductionWarehouseHg162_2 := .no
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
        missingFacts := []
      } := by
  have hr : otherSmokingTobaccoRateOpt (ymd 2026 4 15) = some 634 := by decide +kernel
  simp [evalArt435RawTobaccoTradingAndSanction, art435RawTobaccoMissingFacts, hr, hq]

/-- Art. 435(10) reads the level in force on the day of the breach: 1 kg sold on 31 March 2027 owes 634 lei and on
    1 April 2027 665 lei (Annex 1 row 9 and its footnote 1, Art. 342(2), OUG 54/2026 Art. 10(4)); no level is stored
    before 1 August 2025. -/
theorem art435_10_sanction_excise_follows_the_level_of_the_day :
    let sanction (day : Day) := (evalArt435RawTobaccoTradingAndSanction
      { material := .rawTobacco
        sellerIsAuthorizedTobaccoProductionWarehouseHg162_2 := .no
        sellerHoldsArt435_9_aCustomsAuthorization := .no
        recipient := .otherUnauthorizedRecipientInRo
        directTransportToAuthorizedFacility := .no
        movementInRomaniaByArt435_9_aOperator := none
        accompaniedByDocWithAuthorizationNumber := .no
        breachDay := some day
        quantityKg := some 1 }).map (·.sanctionExciseArt435_10)
    sanction (ymd 2025 7 31) = .value .sanctionExciseDueRateNotPinnedOutsideAug2025ToMar2027 ∧
    sanction (ymd 2027 3 31) = .value (.sanctionExciseDueOtherSmokingTobaccoRateArt435_10 634) ∧
    sanction (ymd 2027 4 1) = .value (.sanctionExciseDueOtherSmokingTobaccoRateArt435_10 665) := by
  decide +kernel

private def cigarettePromotionFacts (practice : Art435CommercialPractice) (consumer : Art435TriStatus)
    (day : Option Day) : Art435AlcoholAndMarkingFacts :=
  { practice := practice
    hasTrademarkOrLicenceProofAndProducerOnPackaging := .unknown
    legalProvenanceDocumented := .unknown
    illegalProvenanceEstablished := none
    productSubjectToArt421Marking := .unknown
    buyerIsConsumerOg99_2000 := consumer
    conductDay := day }

/-- Art. 435(11^1), (11^2): a cigarette lottery or free cigarettes for consumers are prohibited on every day from
    18 January 2027 and on no earlier day. -/
theorem art435_11_1_11_2_prohibited_exactly_from_first_day (day : Day) :
    let outcome (practice : Art435CommercialPractice) :=
      evalArt435AlcoholAndMarkingRestrictions (cigarettePromotionFacts practice .yes (some day))
    outcome .cigaretteAdvertisingLotteryArt435_11_1 =
      .value ⟨if day < cigarettePromotionBanFirstDay then .notProhibitedByArt435_11_1_or_11_2
              else .prohibitedCigaretteAdvertisingLotteryArt435_11_1, []⟩ ∧
    outcome .freeCigarettesArt435_11_2 =
      .value ⟨if day < cigarettePromotionBanFirstDay then .notProhibitedByArt435_11_1_or_11_2
              else .prohibitedFreeCigarettesToConsumersArt435_11_2, []⟩ := by
  by_cases h : day < cigarettePromotionBanFirstDay <;>
    simp [evalArt435AlcoholAndMarkingRestrictions, evalArt435AlcoholAndMarkingRestrictions.cigarettePromotion,
      cigarettePromotionFacts, cigaretteLotteryAudience, art435AlcoholMissingFacts, Core.Verdict.bind, h]

/-- The bans start on 18 January 2027, need the day of the practice and do not cover persons who are not consumers.
    A lottery is judged by its audience: one aimed at consumers is prohibited although nobody bought, and a buyer who is
    not a consumer leaves the question of the audience open.
    A premium sale of marked products to consumers (Art. 435(11)) is prohibited without asking for the day. -/
theorem art435_11_1_11_2_first_day_and_facts :
    let outcome (practice : Art435CommercialPractice) (consumer : Art435TriStatus) (day : Option Day) :=
      evalArt435AlcoholAndMarkingRestrictions (cigarettePromotionFacts practice consumer day)
    cigarettePromotionBanFirstDay = ymd 2027 1 18 ∧
    outcome .freeCigarettesArt435_11_2 .yes none =
      .value ⟨.undeterminedNeedsEvidence, [.inputFact "f_conduct_date" []]⟩ ∧
    outcome .freeCigarettesArt435_11_2 .no none = .value ⟨.notProhibitedByArt435_11_1_or_11_2, []⟩ ∧
    [Art435TriStatus.no, .unknown].all (fun buyer =>
      let lottery (targetsConsumers : Option Bool) (day : Option Day) :=
        evalArt435AlcoholAndMarkingRestrictions
          { cigarettePromotionFacts .cigaretteAdvertisingLotteryArt435_11_1 buyer day with
            cigaretteLotteryTargetsConsumers := targetsConsumers }
      lottery (some true) (some (ymd 2027 1 17)) == .value ⟨.notProhibitedByArt435_11_1_or_11_2, []⟩ &&
      lottery (some true) (some (ymd 2027 1 18)) ==
        .value ⟨.prohibitedCigaretteAdvertisingLotteryArt435_11_1, []⟩ &&
      lottery (some false) none == .value ⟨.notProhibitedByArt435_11_1_or_11_2, []⟩ &&
      lottery none (some (ymd 2027 1 18)) ==
        .value ⟨.undeterminedNeedsEvidence, [.inputFact "f_cigarette_lottery_targets_consumers" []]⟩ &&
      lottery none none == .value ⟨.undeterminedNeedsEvidence,
        [.inputFact "f_cigarette_lottery_targets_consumers" [], .inputFact "f_conduct_date" []]⟩) = true ∧
    evalArt435AlcoholAndMarkingRestrictions
      { cigarettePromotionFacts .premiumSaleToConsumerArt435_11 .yes none with productSubjectToArt421Marking := .yes } =
      .value ⟨.prohibitedConsumerPremiumSaleMarkedGoodsArt435_11, []⟩ := by
  decide +kernel

/-- Concrete kernel regression checks across all seven Art. 435 evaluators. -/
theorem art435_kernel_checks :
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
        missingFacts := []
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
        missingFacts := []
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
        missingFacts := []
      }) ∧
    -- 4. Art. 435(3^10)-(3^13) revocation: proposal 2026-06-01, decision 2026-06-04 (timely <= 3 days), door posted 2026-06-05
    (evalArt435HighRiskRevocationAndAppeal
      { ground := .exceededDeclaredQuantityArt435_3_1LitB
        hasControlBodyProposal := .yes
        proposalReceivedDay := some (ymd 2026 6 1)
        revocationDecisionDay := some (ymd 2026 6 4)
        serviceMode := .operatorAbsentPostedOnDoorCpf47_9 (ymd 2026 6 5)
        administrativeAppealFiled := .yes } =
      .value {
        revocationOutcome := .revocationMandatoryWithin3CalendarDaysTimely (ymd 2026 6 4)
        communicationStatus := .deemedCommunicatedOnDoorPostingDayArt435_3_11 (ymd 2026 6 5)
        appealAndSuspensionEffect := .appealAtMinistryOfFinanceCentralApparatusDoesNotSuspendRevocationArt435_3_12_3_13
        missingFacts := []
      }) ∧
    -- 5. HG pt. 163(4): the net surplus exceeds the study limit. Payment follows CPF Art. 155(2).
    (evalArt435EnergyResiduesAndDiscrepancies
      { scenario := .annualInventoryDiscrepancyOutsideSuspensionHg163_2_b
        customsCountersignedDocsPresentHg161 := .unknown
        hasAuthorizedTechnicalStudyHg163 := .yes
        warehousekeeperAdjustedSalesDocsHg163_6 := .no
        plusDiscrepancyQty := some 800
        minusDiscrepancyQty := some 300
        studyToleranceLimitQty := some 300
        eventOrInventoryDay := some (ymd 2026 11 20)
        inventoryCompletionDay := some (ymd 2026 11 21)
        priorCustomsNoticeDay := some (ymd 2026 11 13) } =
      .value {
        outcome := .exciseChargeableOnSurplusQtyHg163 500
        inventoryNotice := .timelyInventoryNoticeHg163_2_b
        discrepancyPayment := .payableArt345_1 (ymd 2026 11 21) (ymd 2026 12 21)
        missingFacts := []
      }) := by
  decide +kernel

theorem art435_missing_facts_checks :
    (match evalArt435WholesaleRetailRegistrationAndExemptions
      { activityKind := .retailListedEnergyProducts
        operatorExemptionStatus := .noneStandardOperator
        energyWithoutStorageBuyer := .notApplicableNotEnergyWithoutStorage
        relyingOnTacitApproval := .no
        hasRegistrationDataChange := .yes
        changeDate := none
        changeNoticeDate := none } with
    | .value r => r.missingFacts == [.inputFact "f_change_date" []]
    | _ => false) = true ∧
    (match evalArt435HighRiskWholesalerRegime
      { wholesalerWithoutStorageHoldingInThirdPartyWarehouse := .yes
        marketingNoticeProductsArt435_3_3 := none
        riskCriterionArt367_1_3 := .fiscalDomicileAtLawOfficePt4
        consecutiveCleanMonthsSinceFirstDeclaration := 0
        noEnforcedAnafArrearsConfirmedByAuthority := .no
        declaredReleaseExciseLei := none
        assessedCriminalPrejudiceLei := none
        expectedExhaustionDay := none
        exhaustionNoticeDay := none
        anafArrearsDaysOverdue := none
        anafComplianceVerifiedForGuaranteeRelease := .unknown } with
    | .value r => r.missingFacts ==
        [.inputFact "f_declared_release_excise_lei" [],
         .inputFact "f_assessed_criminal_prejudice_lei" [],
         .inputFact "f_anaf_arrears_days_overdue" [],
         .inputFact "f_marketing_notice_products_art435_3_3" []]
    | _ => false) = true ∧
    (match evalArt435EnergyResiduesAndDiscrepancies
      { scenario := .annualInventoryDiscrepancyOutsideSuspensionHg163_2_b
        customsCountersignedDocsPresentHg161 := .unknown
        hasAuthorizedTechnicalStudyHg163 := .yes
        warehousekeeperAdjustedSalesDocsHg163_6 := .no
        plusDiscrepancyQty := some 800
        minusDiscrepancyQty := some 300
        studyToleranceLimitQty := none
        eventOrInventoryDay := none
        inventoryCompletionDay := none
        priorCustomsNoticeDay := none } with
    | .value r => r.missingFacts ==
        [.inputFact "f_study_tolerance_limit_qty" [],
         .inputFact "f_event_or_inventory_date" [],
         .inputFact "f_prior_customs_notice_date" []]
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art435
