-- ABOUTME: Implements Fiscal Code Arts. 440, 441, 443, 444, 444^1, 446, 448, 448^2, 451, 451^1, and 452 (Title VIII Chapter II non-harmonized excises & Chapter III sanctions/crimes).
-- ABOUTME: Incorporates HG 1/2016 Title VIII pct. 165-170^3, CPF Arts. 75 and 155(2) (2025-2032 holiday guard), exact Art. 452(1)(h)/(m) thresholds, and universal Lean kernel proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art440_452

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Articles 440 & 441 — Non-Harmonized Excises Chargeable Event & Exigibility
Covers `Art. 440`, `Art. 441(a)-(c)` + `HG 1/2016 pct. 165(3)`.
-/

inductive Art440OperationChannel where
  | domesticProductionAndSaleInRomania
      (isSugaryDrinkArt439_2_dOrE : Option Bool)
      (isRestaurantOrCateringServicePct165_3 : Option Bool)
      (saleOnDomesticMarketDate : Option Day)
  | icaInRomania
      (receiptDateInRomania : Option Day)
  | importIntoEuTerritory
      (releaseForFreeCirculationDate : Option Day)
  | domesticProductionNotYetSoldInRomania
  | domesticProductionForExport
  | exportOrNonTaxableActivityOutsideArt440
  | unknown
  deriving Repr, DecidableEq

structure Art440And441Facts where
  channel : Art440OperationChannel
  deriving Repr, DecidableEq

inductive Art440TaxableEventStatus where
  | taxableEventOnProductionArt440
  | taxableEventOnIcaArt440
  | taxableEventOnImportArt440
  | excludedRestaurantOrCateringServicePct165_3
  | noTaxableEventOutsideArt440
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art441ChargeabilityMoment where
  | exigibleOnReceiptInRomaniaArt441_a (day : Day)
  | exigibleOnReleaseForFreeCirculationArt441_b (day : Day)
  | exigibleOnDomesticSaleArt441_c (day : Day)
  | exigibleArt441_aNeedsReceiptDate
  | exigibleArt441_bNeedsImportReleaseDate
  | exigibleArt441_cNeedsDomesticSaleDate
  | notYetExigibleProducedNotSoldInRomania
  | notExigibleExcludedOrOutsideArt440
  | needsEvidence
  deriving Repr, DecidableEq

structure Art440And441Result where
  taxableEventStatus : Art440TaxableEventStatus
  chargeabilityMoment : Art441ChargeabilityMoment
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- `Art. 440, 441` & `HG 1/2016 pct. 165(3)`: Determines the chargeable event (production,
    intra-EU acquisition, or import into EU territory) and exact exigibility date (receipt in
    Romania under Art. 441(a), release for free circulation under Art. 441(b), or domestic sale
    under Art. 441(c)), excluding restaurant/catering service of sugary drinks under pct. 165(3). A receipt,
    release or sale day before 1 January 2025 is before coverage. -/
def evalArt440And441NonHarmonizedTaxableEventAndChargeability (f : Art440And441Facts) :
    Verdict Art440And441Result :=
  match f.channel with
  | .unknown =>
      .value ⟨.needsEvidence, .needsEvidence, [.inputFact "f_channel" []]⟩
  | .exportOrNonTaxableActivityOutsideArt440 =>
      .value ⟨.noTaxableEventOutsideArt440, .notExigibleExcludedOrOutsideArt440, []⟩
  | .domesticProductionForExport | .domesticProductionNotYetSoldInRomania =>
      .value ⟨.taxableEventOnProductionArt440, .notYetExigibleProducedNotSoldInRomania, []⟩
  | .icaInRomania receiptOpt =>
      match receiptOpt with
      | some d => if d < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
                  else .value ⟨.taxableEventOnIcaArt440, .exigibleOnReceiptInRomaniaArt441_a d, []⟩
      | none =>
          .value ⟨.taxableEventOnIcaArt440, .exigibleArt441_aNeedsReceiptDate,
            [.inputFact "f_channel_ica_in_romania_receipt_date_in_romania_date" []]⟩
  | .importIntoEuTerritory relOpt =>
      match relOpt with
      | some d => if d < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
                  else .value ⟨.taxableEventOnImportArt440, .exigibleOnReleaseForFreeCirculationArt441_b d, []⟩
      | none =>
          .value ⟨.taxableEventOnImportArt440, .exigibleArt441_bNeedsImportReleaseDate,
            [.inputFact "f_channel_import_into_eu_territory_release_for_free_circulation_date" []]⟩
  | .domesticProductionAndSaleInRomania sugaryOpt cateringOpt saleOpt =>
      if saleOpt.any (fun d => decide (d < ymd 2025 1 1)) then
        .blocked (.beforeCoverage (ymd 2025 1 1))
      else match sugaryOpt, cateringOpt with
      | some false, _ | _, some false =>
          -- HG VIII pct. 165(3) catering exclusion applies ONLY to Art. 439(2)(d)-(e) sugary drinks.
          match saleOpt with
          | some d => .value ⟨.taxableEventOnProductionArt440, .exigibleOnDomesticSaleArt441_c d, []⟩
          | none =>
              .value ⟨.taxableEventOnProductionArt440, .exigibleArt441_cNeedsDomesticSaleDate,
                [.inputFact "f_channel_domestic_production_and_sale_in_romania_sale_on_domestic_market_date" []]⟩
      | some true, some true =>
          .value ⟨.excludedRestaurantOrCateringServicePct165_3, .notExigibleExcludedOrOutsideArt440, []⟩
      | _, _ =>
          let mf : List FactKey :=
            if sugaryOpt.isNone then
              [.inputFact "f_channel_domestic_production_and_sale_in_romania_is_sugary_drink_art439_2_d_or_e" []]
            else if cateringOpt.isNone then
              [.inputFact "f_channel_domestic_production_and_sale_in_romania_is_restaurant_or_catering_service_pct165_3" []]
            else []
          .value ⟨.needsEvidence, .needsEvidence, mf⟩

/-!
## 2. Articles 443 & 448^2 — Non-Harmonized Excise Refunds & Special Warehouse Refunds
Covers `Art. 443(1)-(3)`, `Art. 448^2(1)-(3)` + `HG 1/2016 pct. 166, 167, 168, 170^1, 170^2` + `CPF Art. 75`.
-/

inductive Art443_1SubsequentFlow where
  | exportOutsideEuPct166
  | intraEuDispatchPct167
  | returnToSupplierArt443_1
  | unknown
  deriving Repr, DecidableEq

inductive Art443SupplierReturnRoute where
  | exportOutsideEu
  | dispatchToAnotherMemberState
  | neitherProcedureEstablished
  | unknown
  deriving Repr, DecidableEq

inductive Art443And448_2RefundTrack where
  | art443_1DirectEuOrImportThenDispatchExportOrReturn
      (excisePaidToStateBudgetBani : Option Nat)
      (claimedRefundBani : Option Nat)
      (subsequentFlow : Art443_1SubsequentFlow)
      (priorCustomsNoticeWorkingDaysBefore : Option Nat)
      (exitOrReceiptProofAndPaymentDocsAttached : Option Bool)
      (productsAreStampMarkedArt439_2_aOrG : Option Bool)
      (markedStampRemovalMinutesSignedIfMarked : Option Bool)
      (supplierReturnRoute : Option Art443SupplierReturnRoute)
  | art443_2WithdrawnUnfitOrNonMarketable
      (excisePaidToStateBudgetBani : Option Nat)
      (claimedRefundBani : Option Nat)
      (unfitOrNonMarketableConfirmed : Option Bool)
      (priorCustomsNoticeAtLeast7WorkingDaysBeforeDestructionPct168_2 : Option Bool)
      (customsCertifiedDestructionAndPaymentDocsAttachedPct168_4_7 : Option Bool)
  | art448_2RoProdWarehouseExportOrIntraEu
      (isArt439_2_aOrGProducedInRoProdWarehouse : Option Bool)
      (excisePaidToStateBudgetBani : Option Nat)
      (claimedRefundBani : Option Nat)
      (priorCustomsNoticeAtLeast2WorkingDaysBeforePct170_1_2 : Option Bool)
      (exitOrDestinationReceiptAndTaxProofAttached : Option Bool)
      (markedStampRemovalMinutesSignedIfMarked : Option Bool)
      (isAuthorizedWarehousekeeper : Option Bool)
      (productsAreStampMarkedArt439_2_aOrG : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art443And448_2RefundFacts where
  refundTrack : Art443And448_2RefundTrack
  claimFilingDate : Option Day
  deriving Repr, DecidableEq

inductive Art443And448_2RefundStatus where
  | eligibleFullRefundClaimWithinPaidExcise
  | eligibleRefundCappedAtExciseActuallyPaidArt448_2_2
  | refundLimitedToExcisePaidArt443
  | noPositivePaidExciseOrClaim
  | supplierReturnProcedureNeedsReviewArt443_1
  | ineligibleOutsideArt448_2ProductOrRoProdWarehouseScope
  | ineligibleNotUnfitOrNonMarketableArt443_2
  | blockedMissingPriorNoticeOrRequiredProofDocs
  | needsEvidence
  deriving Repr, DecidableEq

structure Art443And448_2RefundResult where
  refundStatus : Art443And448_2RefundStatus
  refundableAmountCapBani : Option Nat
  authorityDecisionDeadline : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art443RefundMissingFacts (f : Art443And448_2RefundFacts)
    (st : Art443And448_2RefundStatus) : List FactKey :=
  if st == .needsEvidence then
    match f.refundTrack with
    | .unknown => [.inputFact "f_refund_track" []]
    | .art443_1DirectEuOrImportThenDispatchExportOrReturn
        paidOpt claimOpt flow noticeDaysOpt proofOpt isMarkedOpt stampOpt route =>
        if flow == .returnToSupplierArt443_1 && (route.isNone || route == some .unknown) then
          [.inputFact "f_refund_track_art443_1_direct_eu_or_import_then_dispatch_export_or_return_supplier_return_route" []]
        else
          (if paidOpt.isNone then
            [.inputFact "f_refund_track_art443_1_direct_eu_or_import_then_dispatch_export_or_return_excise_paid_to_state_budget_lei" []]
          else []) ++
          (if claimOpt.isNone then
            [.inputFact "f_refund_track_art443_1_direct_eu_or_import_then_dispatch_export_or_return_claimed_refund_lei" []]
          else []) ++
          (if flow == .unknown then
            [.inputFact "f_refund_track_art443_1_direct_eu_or_import_then_dispatch_export_or_return_subsequent_flow" []]
          else []) ++
          (if proofOpt.isNone then
            [.inputFact "f_refund_track_art443_1_direct_eu_or_import_then_dispatch_export_or_return_exit_or_receipt_proof_and_payment_docs_attached" []]
          else []) ++
          (if stampOpt != some true then
            (if isMarkedOpt.isNone then
              [.inputFact "f_refund_track_art443_1_direct_eu_or_import_then_dispatch_export_or_return_products_are_stamp_marked_art439_2_a_or_g" []]
            else []) ++
            (if isMarkedOpt == some true && stampOpt.isNone then
              [.inputFact "f_refund_track_art443_1_direct_eu_or_import_then_dispatch_export_or_return_marked_stamp_removal_minutes_signed_if_marked" []]
            else [])
          else []) ++
          (if flow != .unknown && noticeDaysOpt.isNone then
            [.inputFact "f_refund_track_art443_1_direct_eu_or_import_then_dispatch_export_or_return_prior_customs_notice_working_days_before" []]
          else [])
    | .art443_2WithdrawnUnfitOrNonMarketable paidOpt claimOpt unfitOpt notice7Opt destProofOpt =>
        (if paidOpt.isNone then
          [.inputFact "f_refund_track_art443_2_withdrawn_unfit_or_non_marketable_excise_paid_to_state_budget_lei" []]
        else []) ++
        (if claimOpt.isNone then
          [.inputFact "f_refund_track_art443_2_withdrawn_unfit_or_non_marketable_claimed_refund_lei" []]
        else []) ++
        (if unfitOpt.isNone then
          [.inputFact "f_refund_track_art443_2_withdrawn_unfit_or_non_marketable_unfit_or_non_marketable_confirmed" []]
        else []) ++
        (if notice7Opt.isNone then
          [.inputFact "f_refund_track_art443_2_withdrawn_unfit_or_non_marketable_prior_customs_notice_at_least7_working_days_before_destruction_pct168_2" []]
        else []) ++
        (if destProofOpt.isNone then
          [.inputFact "f_refund_track_art443_2_withdrawn_unfit_or_non_marketable_customs_certified_destruction_and_payment_docs_attached_pct168_4_7" []]
        else [])
    | .art448_2RoProdWarehouseExportOrIntraEu scopeOpt paidOpt claimOpt notice2Opt proofOpt stampOpt keeperOpt markedOpt =>
        (if scopeOpt.isNone then
          [.inputFact "f_refund_track_art448_2_ro_prod_warehouse_export_or_intra_eu_is_art439_2_a_or_g_produced_in_ro_prod_warehouse" []]
        else []) ++
        (if paidOpt.isNone then
          [.inputFact "f_refund_track_art448_2_ro_prod_warehouse_export_or_intra_eu_excise_paid_to_state_budget_lei" []]
        else []) ++
        (if claimOpt.isNone then
          [.inputFact "f_refund_track_art448_2_ro_prod_warehouse_export_or_intra_eu_claimed_refund_lei" []]
        else []) ++
        (if notice2Opt.isNone then
          [.inputFact "f_refund_track_art448_2_ro_prod_warehouse_export_or_intra_eu_prior_customs_notice_at_least2_working_days_before_pct170_1_2" []]
        else []) ++
        (if proofOpt.isNone then
          [.inputFact "f_refund_track_art448_2_ro_prod_warehouse_export_or_intra_eu_exit_or_destination_receipt_and_tax_proof_attached" []]
        else []) ++
        (if keeperOpt.isNone then
          [.inputFact "f_refund_track_art448_2_ro_prod_warehouse_export_or_intra_eu_is_authorized_warehousekeeper" []]
        else []) ++
        (if stampOpt != some true then
          (if markedOpt.isNone then
            [.inputFact "f_refund_track_art448_2_ro_prod_warehouse_export_or_intra_eu_products_are_stamp_marked_art439_2_a_or_g" []]
          else []) ++
          (if markedOpt == some true && stampOpt.isNone then
            [.inputFact "f_refund_track_art448_2_ro_prod_warehouse_export_or_intra_eu_marked_stamp_removal_minutes_signed_if_marked" []]
          else [])
        else [])
  else if (st == .eligibleFullRefundClaimWithinPaidExcise ||
      st == .eligibleRefundCappedAtExciseActuallyPaidArt448_2_2 ||
      st == .refundLimitedToExcisePaidArt443) && f.claimFilingDate.isNone then
    [.inputFact "f_claim_filing_date" []]
  else []

/-- `Art. 443(1)-(3), 448^2(1)-(3)` & `HG 1/2016 pct. 166-168, 170^1-170^2`: Evaluates refund
    eligibility for direct EU/import goods subsequently exported, dispatched intra-EU, or returned
    (Art. 443(1); requiring customs stamp-removal minutes only when the products are stamp-marked
    under Art. 439(2)(a)/(g)), withdrawn unfit/non-marketable goods (Art. 443(2)), and Romanian
    production warehouse Art. 439(2)(a)/(g) goods exported or dispatched intra-EU (Art. 448^2(1)),
    capping every approved refund at the excise actually paid to the state budget (Art. 448^2(2))
    and computing the 30-working-day (Art. 443) or 30-free-day (`d + 31`, CPF Art. 75 / CPC Art.
    181(1) pt. 2, Art. 448^2) decision deadline strictly on eligible claims. -/
def evalArt443And448_2NonHarmonizedExciseRefunds (f : Art443And448_2RefundFacts) :
    Verdict Art443And448_2RefundResult :=
  let finish (st : Art443And448_2RefundStatus) (cap : Option Nat) (due : Option Day) :
      Verdict Art443And448_2RefundResult :=
    .value ⟨st, cap, due, art443RefundMissingFacts f st⟩
  let settleEligible (isArt448_2 : Bool) (paid claimed : Nat) : Verdict Art443And448_2RefundResult :=
    let (st, cap) :=
      if claimed ≤ paid then
        (.eligibleFullRefundClaimWithinPaidExcise, claimed)
      else if isArt448_2 then
        (.eligibleRefundCappedAtExciseActuallyPaidArt448_2_2, paid)
      else
        (.refundLimitedToExcisePaidArt443, paid)
    match f.claimFilingDate with
    | none => finish st (some cap) none
    | some d =>
        let dueV :=
          if isArt448_2 then evalNextWorkingDayVerdict (d + 31)
          else RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d 30
        Core.Verdict.bind dueV fun due => finish st (some cap) (some due)
  let emptyClaim (paid claimed : Option Nat) := paid == some 0 || claimed == some 0
  let noAmount := finish .noPositivePaidExciseOrClaim (some 0) none
  let minutes (marked proof : Option Bool) := if marked == some false then some true else
    if proof == some true then some true else if marked == some true then proof else none
  match f.refundTrack with
  | .unknown => finish .needsEvidence none none
  | .art443_1DirectEuOrImportThenDispatchExportOrReturn
      paidOpt claimOpt flow noticeDaysOpt proofOpt isMarkedOpt stampOpt route =>
      -- Art. 443(1) includes supplier returns. HG 166/167 depend on the actual movement.
      let minNoticeDays : Option Nat :=
        match flow, route with
        | .exportOutsideEuPct166, _ | .returnToSupplierArt443_1, some .exportOutsideEu => some 7
        | .intraEuDispatchPct167, _ | .returnToSupplierArt443_1, some .dispatchToAnotherMemberState => some 2
        | _, _ => none
      let noticeCheck := minNoticeDays.bind fun req => noticeDaysOpt.map fun actual => decide (actual ≥ req)
      let stampCheck := minutes isMarkedOpt stampOpt
      if emptyClaim paidOpt claimOpt then noAmount
      else if flow == .returnToSupplierArt443_1 && route == some .neitherProcedureEstablished then
        finish .supplierReturnProcedureNeedsReviewArt443_1 none none
      else if noticeCheck == some false || proofOpt == some false || stampCheck == some false then
        finish .blockedMissingPriorNoticeOrRequiredProofDocs none none
      else
        match paidOpt, claimOpt, noticeCheck, proofOpt, stampCheck with
        | some paid, some claimed, some true, some true, some true =>
            settleEligible false paid claimed
        | _, _, _, _, _ =>
            finish .needsEvidence none none
  | .art443_2WithdrawnUnfitOrNonMarketable paidOpt claimOpt unfitOpt notice7Opt destProofOpt =>
      if unfitOpt == some false then
        finish .ineligibleNotUnfitOrNonMarketableArt443_2 none none
      else if emptyClaim paidOpt claimOpt then noAmount
      else if notice7Opt == some false || destProofOpt == some false then
        finish .blockedMissingPriorNoticeOrRequiredProofDocs none none
      else
        match paidOpt, claimOpt, unfitOpt, notice7Opt, destProofOpt with
        | some paid, some claimed, some true, some true, some true =>
            settleEligible false paid claimed
        | _, _, _, _, _ =>
            finish .needsEvidence none none
  | .art448_2RoProdWarehouseExportOrIntraEu scopeOpt paidOpt claimOpt notice2Opt proofOpt stampOpt keeperOpt markedOpt =>
      let stampCheck := minutes markedOpt stampOpt
      if scopeOpt == some false || keeperOpt == some false then
        finish .ineligibleOutsideArt448_2ProductOrRoProdWarehouseScope none none
      else if emptyClaim paidOpt claimOpt then noAmount
      else if notice2Opt == some false || proofOpt == some false || stampCheck == some false then
        finish .blockedMissingPriorNoticeOrRequiredProofDocs none none
      else
        match scopeOpt, paidOpt, claimOpt, notice2Opt, proofOpt, stampCheck, keeperOpt with
        | some true, some paid, some claimed, some true, some true, some true, some true =>
            settleEligible true paid claimed
        | _, _, _, _, _, _, _ =>
            finish .needsEvidence none none

/-!
## 3. Articles 444 & 446 — Excise Payers, Customs Authorization/Notice (3% Guarantee), Fiscal Rep & Monthly Declaration
Covers `Art. 444(1)-(4)` (incl. `444(3^1)`), `Art. 446` + `HG 1/2016 pct. 170` + `CPF Arts. 75, 155(2)`.
-/

inductive Art444ActivityRole where
  | producerOwningRawMaterialOwnOrOutsourcedArt444_1_2 (marketedInRomania : Option Bool)
  | contractProcessorNotOwningRawMaterial
  | intraEuAcquirerArt444_1
  | importerArt444_1
  | otherNonPayer
  | unknown
  deriving Repr, DecidableEq

inductive Art444ProductAuthGroup where
  | groupA_C_F_G_RequiresAuthorizationArt444_3
  | groupD_E_SugaryDrinksRequiresCustomsNoticeArt444_3_1
  | art448_1RoProductionWarehouseHarmonizedRegime
  | exemptMixedRefillWarehouseOrImporterPct170_15
  | unknown
  deriving Repr, DecidableEq

structure Art446ReportingMonth where
  year : Nat
  month : Nat
  deriving Repr, DecidableEq

structure Art444And446Facts where
  activityRole : Art444ActivityRole
  productGroup : Art444ProductAuthGroup
  hasRomanianFiscalDomicile : Option Bool
  annualPriorOrEstimatedExciseBani : Option Nat
  reportingMonth : Option Art446ReportingMonth
  deriving Repr, DecidableEq

inductive Art444PayerStatus where
  | art444ExcisePayer
  | notArt444ExcisePayer
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art444AuthorizationStatus where
  | mustAuthorizeAtTerritorialCustomsWith3PctGuaranteeArt444_3
  | mustNotifyTerritorialCustomsAnnex45_1Art444_3_1
  | governedByHarmonizedWarehouseRegimeArt448_1
  | exemptWarehouseOrImporterPct170_15
  | notRequiredNonPayer
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art444FiscalRepStatus where
  | mustAppointRomanianFiscalRepresentativeArt444_4
  | notRequiredHasRomanianFiscalDomicile
  | notRequiredNonPayer
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art446DeclarationStatus where
  | mandatoryMonthlyDeclarationIncludingNilReturnArt446
  | exemptImporterNoMonthlyArt446Declaration
  | notRequiredNonPayer
  | needsEvidence
  deriving Repr, DecidableEq

structure Art444And446Result where
  excisePayerStatus : Art444PayerStatus
  authorizationOrNoticeRequirement : Art444AuthorizationStatus
  requiredGuarantee3PctBani : Option Rat
  fiscalRepresentativeRequirement : Art444FiscalRepStatus
  monthlyDeclarationStatus : Art446DeclarationStatus
  monthlyDeclarationDeadline : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art444And446MissingFacts (f : Art444And446Facts) (res : Art444And446Result) :
    List FactKey :=
  let producer : Bool :=
    match f.activityRole with
    | .producerOwningRawMaterialOwnOrOutsourcedArt444_1_2 _ => true
    | _ => false
  (if res.excisePayerStatus == .needsEvidence then
    match f.activityRole with
    | .producerOwningRawMaterialOwnOrOutsourcedArt444_1_2 none =>
        [.inputFact "f_activity_role_producer_owning_raw_material_own_or_outsourced_art444_1_2_marketed_in_romania" []]
    | .unknown => [.inputFact "f_activity_role" []]
    | _ => []
  else []) ++
  (if producer || res.excisePayerStatus == .art444ExcisePayer then
    if res.authorizationOrNoticeRequirement == .needsEvidence && f.productGroup == .unknown then
      [.inputFact "f_product_group" []]
    else if res.authorizationOrNoticeRequirement == .mustAuthorizeAtTerritorialCustomsWith3PctGuaranteeArt444_3 &&
        f.annualPriorOrEstimatedExciseBani.isNone then
      [.inputFact "f_annual_prior_or_estimated_excise_lei" []]
    else []
  else []) ++
  (if res.excisePayerStatus == .art444ExcisePayer then
    (if res.fiscalRepresentativeRequirement == .needsEvidence && f.hasRomanianFiscalDomicile.isNone then
      [.inputFact "f_has_romanian_fiscal_domicile" []]
    else []) ++
    (if res.monthlyDeclarationStatus == .mandatoryMonthlyDeclarationIncludingNilReturnArt446 &&
        f.reportingMonth.isNone then
      [.inputFact "f_reporting_month_year" [], .inputFact "f_reporting_month_month" []]
    else [])
  else [])

/-- `Art. 444(1)-(4), 446, 448^1(1)` & `HG 1/2016 pct. 170` + `CPF Arts. 75, 155(2)`: Identifies
    non-harmonized excise payers (including raw-material owners outsourcing processing in Romania or
    abroad under Art. 444(2)), distinguishes Romanian production fiscal warehouses for Art. 439(2)(a)/(g)
    under Art. 448^1(1) and pct. 170(15) mixed-refill warehousekeepers/registered consignees/authorized
    importers from territorial customs authorization with exact 3% rational guarantee (Art. 444(3) &
    pct. 170(4)) vs Annex 45^1 notification (Art. 444(3^1) & pct. 170(16)), enforces Romanian fiscal
    representative appointment for non-domiciled operators (Art. 444(4)), and computes the monthly
    Art. 446 excise declaration duty (mandatory even for nil months, excluding importers) with its
    25th-of-following-month deadline (Dec 21/19 pullback for November per CPF Art. 155(2)), rejecting
    invalid calendar months via `.blocked (.conflict 44601 44601)`. -/
def evalArt444And446TaxpayerAuthorizationRepAndMonthlyReturn (f : Art444And446Facts) :
    Verdict Art444And446Result :=
  let (payerSt, isImporter) : Art444PayerStatus × Bool :=
    match f.activityRole with
    | .unknown => (.needsEvidence, false)
    | .contractProcessorNotOwningRawMaterial | .otherNonPayer => (.notArt444ExcisePayer, false)
    | .intraEuAcquirerArt444_1 => (.art444ExcisePayer, false)
    | .importerArt444_1 => (.art444ExcisePayer, true)
    | .producerOwningRawMaterialOwnOrOutsourcedArt444_1_2 mktOpt =>
        match mktOpt with
        | some true => (.art444ExcisePayer, false)
        | some false => (.notArt444ExcisePayer, false)
        | none => (.needsEvidence, false)
  let producer := match f.activityRole with
    | .producerOwningRawMaterialOwnOrOutsourcedArt444_1_2 _ => true
    | _ => false
  -- Arts. 444(3) and (3^1) attach to production, even before a Romanian sale.
  let (authSt, guarBani) : Art444AuthorizationStatus × Option Rat :=
    match f.productGroup with
    | .unknown => (.needsEvidence, none)
    | .art448_1RoProductionWarehouseHarmonizedRegime =>
        (.governedByHarmonizedWarehouseRegimeArt448_1, none)
    | .exemptMixedRefillWarehouseOrImporterPct170_15 =>
        (.exemptWarehouseOrImporterPct170_15, none)
    | .groupD_E_SugaryDrinksRequiresCustomsNoticeArt444_3_1 =>
        (.mustNotifyTerritorialCustomsAnnex45_1Art444_3_1, none)
    | .groupA_C_F_G_RequiresAuthorizationArt444_3 =>
        let g := f.annualPriorOrEstimatedExciseBani.map (fun a => ((a : Rat) * 3) / 100)
        (.mustAuthorizeAtTerritorialCustomsWith3PctGuaranteeArt444_3, g)
  let vRes : Verdict Art444And446Result :=
    if f.productGroup == .art448_1RoProductionWarehouseHarmonizedRegime &&
        (isImporter || f.activityRole == .intraEuAcquirerArt444_1) then
      .blocked (.conflict 44401 44401)
    else match payerSt with
    | .notArt444ExcisePayer =>
        .value ⟨.notArt444ExcisePayer, if producer then authSt else .notRequiredNonPayer,
                if producer then guarBani else none, .notRequiredNonPayer, .notRequiredNonPayer, none, []⟩
    | .needsEvidence =>
        .value ⟨.needsEvidence, if producer then authSt else .needsEvidence,
                if producer then guarBani else none, .needsEvidence, .needsEvidence, none, []⟩
    | .art444ExcisePayer =>
        let repSt : Art444FiscalRepStatus :=
          match f.hasRomanianFiscalDomicile with
          | some true => .notRequiredHasRomanianFiscalDomicile
          | some false => .mustAppointRomanianFiscalRepresentativeArt444_4
          | none => .needsEvidence
        if isImporter then
          .value ⟨.art444ExcisePayer, authSt, guarBani, repSt,
                  .exemptImporterNoMonthlyArt446Declaration, none, []⟩
        else
          match f.reportingMonth with
          | none =>
              .value ⟨.art444ExcisePayer, authSt, guarBani, repSt,
                      .mandatoryMonthlyDeclarationIncludingNilReturnArt446, none, []⟩
          | some rm =>
              if rm.month < 1 || rm.month > 12 then
                .blocked (.conflict 44601 44601)
              else
                Core.Verdict.bind (following25WorkingDay rm.year rm.month) fun due =>
                  .value ⟨.art444ExcisePayer, authSt, guarBani, repSt,
                          .mandatoryMonthlyDeclarationIncludingNilReturnArt446, some due, []⟩
  Core.Verdict.bind vRes fun res => .value { res with missingFacts := art444And446MissingFacts f res }

/-!
## 4. Article 444^1 — Non-Harmonized Stamp Marking for Heated, Chewing & Nasal Tobacco
Covers `Art. 444^1(1)-(13)` + `HG 1/2016 pct. 170^3` + `CPF Art. 75`.
-/

inductive Art444_1StampUse where
  | domesticProduction
  | dispatchForSupplierMarkingAbroad
  | otherLocalMarking
  | unknown
  deriving Repr, DecidableEq

inductive Art444_1MarkingProductKind where
  | heatedTobaccoArt439_2_a
  | chewingOrNasalTobaccoArt439_2_g
  | otherArt439ProductNotSubjectToArt444_1
  | unknown
  deriving Repr, DecidableEq

inductive Art444_1ExemptionGround where
  | noneTaxableForRoMarket
  | exciseExemptArt444_1_2
  | domesticProdForExportOrIntraEuPct170_3_1_a
  | importInTransitOrTempImportPct170_3_1_b
  | unknown
  deriving Repr, DecidableEq

structure Art444_1StampMarkingFacts where
  productKind : Art444_1MarkingProductKind
  exemptionGround : Art444_1ExemptionGround
  markingAppliedVisiblyAndTamperEvidentArt444_1_6 : Option Bool
  stampIntactAndMeetsNormSpecsArt444_1_5_7 : Option Bool
  orderNoteAnnex41FiledAtCustomsArt444_1_9Pct170_3_10 : Option Bool
  completeOrderNoteDate : Option Day
  printerOrderReceiptDate : Option Day
  stampsAcquisitionDate : Option Day
  unusedStampsCheckDate : Option Day
  hasUnusedStampsRemaining : Option Bool
  stampsUsedCount : Option Nat
  unrecoverableDestroyedStampsCount : Option Nat
  unusedStampUse : Option Art444_1StampUse
  deriving Repr, DecidableEq

inductive Art444_1MarkingStatus where
  | compliantMarkedWithValidStampsArt444_1
  | exemptFromArt444_1Marking
  | notSubjectOtherArt439Product
  | treatedAsUnmarkedDamagedOrNonCompliantStampArt444_1_7
  | blockedMissingCustomsOrderNoteArt444_1_8_9
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art444_1UnusedReturnStatus where
  | withinSupplierDispatchWindowHg170_3_17
  | returnUndispatchedStampsHg170_3_18
  | withinSixMonthUsageWindowArt444_1_13
  | mustReturnUnusedStampsToPrinterForDestructionArt444_1_13
  | exceededUnusedStampsReturnDeadlinePct170_3_21
  | noUnusedStampsRemaining
  | notApplicableNotSubjectOrExempt
  | undeterminedNeedsDates
  deriving Repr, DecidableEq

inductive Art444_1DestroyedToleranceStatus where
  | within0_5PctTolerancePct170_3_24
  | exceeds0_5PctToleranceExciseEquivalentDuePct170_3_26
  | noStampsUsedZeroDestroyed
  | notApplicableNotSubjectOrExempt
  | undeterminedNeedsCounts
  deriving Repr, DecidableEq

structure Art444_1StampMarkingResult where
  markingComplianceStatus : Art444_1MarkingStatus
  unusedStampsReturnStatus : Art444_1UnusedReturnStatus
  destroyedStampsToleranceStatus : Art444_1DestroyedToleranceStatus
  customsApprovalDeadline7WorkingDays : Option Day
  printerExecutionDeadline15WorkingDays : Option Day
  unusedUsageDeadline6Months : Option Day
  unusedReturnDeadline6Months : Option Day
  supplierDispatchDeadline15WorkingDays : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art444_1MissingFacts (f : Art444_1StampMarkingFacts) (markSt : Art444_1MarkingStatus)
    (unusedSt : Art444_1UnusedReturnStatus) (tolSt : Art444_1DestroyedToleranceStatus) :
    List FactKey :=
  let taxableTobacco : Bool :=
    (f.productKind == .heatedTobaccoArt439_2_a || f.productKind == .chewingOrNasalTobaccoArt439_2_g) &&
    f.exemptionGround == .noneTaxableForRoMarket
  (if markSt == .needsEvidence then
    if f.productKind != .heatedTobaccoArt439_2_a && f.productKind != .chewingOrNasalTobaccoArt439_2_g then
      if f.productKind == .unknown then [.inputFact "f_product_kind" []] else []
    else if f.exemptionGround != .noneTaxableForRoMarket then
      if f.exemptionGround == .unknown then [.inputFact "f_exemption_ground" []] else []
    else
      (if f.markingAppliedVisiblyAndTamperEvidentArt444_1_6.isNone then
        [.inputFact "f_marking_applied_visibly_and_tamper_evident_art444_1_6" []] else []) ++
      (if f.stampIntactAndMeetsNormSpecsArt444_1_5_7.isNone then
        [.inputFact "f_stamp_intact_and_meets_norm_specs_art444_1_5_7" []] else []) ++
      (if f.orderNoteAnnex41FiledAtCustomsArt444_1_9Pct170_3_10.isNone then
        [.inputFact "f_order_note_annex41_filed_at_customs_art444_1_9_pct170_3_10" []] else [])
  else []) ++
  (if taxableTobacco then
    (if unusedSt == .undeterminedNeedsDates then
      if f.hasUnusedStampsRemaining.isNone then
        [.inputFact "f_has_unused_stamps_remaining" []]
      else if f.hasUnusedStampsRemaining == some true then
        (if f.unusedStampUse.isNone || f.unusedStampUse == some .unknown then
          [.inputFact "f_unused_stamp_use" []] else []) ++
        (if f.stampsAcquisitionDate.isNone then [.inputFact "f_stamps_acquisition_date" []] else []) ++
        (if f.unusedStampsCheckDate.isNone then [.inputFact "f_unused_stamps_check_date" []] else [])
      else []
    else []) ++
    (if tolSt == .undeterminedNeedsCounts then
      (if f.stampsUsedCount.isNone then [.inputFact "f_stamps_used_count" []] else []) ++
      (if f.unrecoverableDestroyedStampsCount.isNone then
        [.inputFact "f_unrecoverable_destroyed_stamps_count" []] else [])
    else [])
  else [])

private def datesReversed (first last : Option Day) : Bool :=
  first.any fun a => last.any fun b => decide (b < a)

/-- `Art. 444^1(1)-(13)` & `HG 1/2016 pct. 170^3`: Enforces mandatory stamp marking for heated
    tobacco (Art. 439(2)(a)) and chewing/nasal tobacco (Art. 439(2)(g)), marking exemptions
    (Art. 444^1(2), pct. 170^3(1)), tamper-evident placement and damaged-stamp equivalence to
    unmarked goods (Art. 444^1(6)-(7)), customs 7-working-day approval and Imprimeria Nationala
    15-working-day execution deadlines, a 15-working-day dispatch period for supplier marking abroad,
    the six-month usage period and separate domestic return period (Art. 444^1(13), pct. 170^3(17)-(21)),
    and the 0.5% unrecoverable-destroyed-stamps tolerance
    (pct. 170^3(24),(26)) without falsely passing 0/0 or evaluating deadlines on non-subject/exempt goods. -/
def evalArt444s1NonHarmonizedStampMarking (f : Art444_1StampMarkingFacts) :
    Verdict Art444_1StampMarkingResult :=
  match f.productKind with
  | .otherArt439ProductNotSubjectToArt444_1 =>
      .value ⟨.notSubjectOtherArt439Product, .notApplicableNotSubjectOrExempt,
              .notApplicableNotSubjectOrExempt, none, none, none, none, none, []⟩
  | .unknown =>
      .value ⟨.needsEvidence, .undeterminedNeedsDates, .undeterminedNeedsCounts,
              none, none, none, none, none, [.inputFact "f_product_kind" []]⟩
  | .heatedTobaccoArt439_2_a | .chewingOrNasalTobaccoArt439_2_g =>
      match f.exemptionGround with
      | .exciseExemptArt444_1_2
      | .domesticProdForExportOrIntraEuPct170_3_1_a
      | .importInTransitOrTempImportPct170_3_1_b =>
          .value ⟨.exemptFromArt444_1Marking, .notApplicableNotSubjectOrExempt,
                  .notApplicableNotSubjectOrExempt, none, none, none, none, none, []⟩
      | .unknown =>
          .value ⟨.needsEvidence, .undeterminedNeedsDates, .undeterminedNeedsCounts,
                  none, none, none, none, none, [.inputFact "f_exemption_ground" []]⟩
      | .noneTaxableForRoMarket =>
          if datesReversed f.completeOrderNoteDate f.printerOrderReceiptDate ||
              datesReversed f.completeOrderNoteDate f.stampsAcquisitionDate ||
              datesReversed f.printerOrderReceiptDate f.stampsAcquisitionDate ||
              datesReversed f.completeOrderNoteDate f.unusedStampsCheckDate ||
              datesReversed f.printerOrderReceiptDate f.unusedStampsCheckDate ||
              datesReversed f.stampsAcquisitionDate f.unusedStampsCheckDate then
            .blocked (.conflict 44411 44411)
          else if (f.completeOrderNoteDate.isSome || f.printerOrderReceiptDate.isSome) &&
              f.orderNoteAnnex41FiledAtCustomsArt444_1_9Pct170_3_10 == some false then
            .blocked (.conflict 44412 44412)
          else
            let customsVerdict : Verdict (Option Day) :=
              match f.completeOrderNoteDate with
              | none => .value none
              | some d => Core.Verdict.bind (RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d 7) fun due => .value (some due)
            let printerVerdict : Verdict (Option Day) :=
              match f.printerOrderReceiptDate with
              | none => .value none
              | some d => Core.Verdict.bind (RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d 15) fun due => .value (some due)
            let unusedVerdict :
                Verdict (Art444_1UnusedReturnStatus × Option Day × Option Day × Option Day) :=
              match f.hasUnusedStampsRemaining, f.stampsAcquisitionDate, f.unusedStampUse with
              | some false, _, _ => .value (.noUnusedStampsRemaining, none, none, none)
              | some true, some acq, some .dispatchForSupplierMarkingAbroad =>
                  Core.Verdict.bind (RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict acq 15) fun dispatchDue =>
                    let st := match f.unusedStampsCheckDate with
                      | none => .undeterminedNeedsDates
                      | some chk => if chk ≤ dispatchDue then .withinSupplierDispatchWindowHg170_3_17
                                    else .returnUndispatchedStampsHg170_3_18
                    .value (st, none, none, some dispatchDue)
              | some true, some acq, some .domesticProduction
              | some true, some acq, some .otherLocalMarking =>
                  Core.Verdict.bind (evalNextWorkingDayVerdict (addMonthsToDay acq 6)) fun usageExp =>
                    -- HG 170^3(21) grants a separate outer return deadline only to domestic producers.
                    let retV := if f.unusedStampUse == some .domesticProduction then
                        Core.Verdict.bind (evalNextWorkingDayVerdict (addMonthsToDay usageExp 6)) fun d => .value (some d)
                      else .value none
                    Core.Verdict.bind retV fun retExp =>
                      let st := match f.unusedStampsCheckDate with
                        | none => .undeterminedNeedsDates
                        | some chk =>
                            if chk ≤ usageExp then .withinSixMonthUsageWindowArt444_1_13
                            else if retExp.any (fun d => decide (chk > d)) then
                              .exceededUnusedStampsReturnDeadlinePct170_3_21
                            else .mustReturnUnusedStampsToPrinterForDestructionArt444_1_13
                      .value (st, some usageExp, retExp, none)
              | _, _, _ => .value (.undeterminedNeedsDates, none, none, none)
            Core.Verdict.bind customsVerdict fun customsDue =>
              Core.Verdict.bind printerVerdict fun printerDue =>
                Core.Verdict.bind unusedVerdict fun (unusedSt, usageDue, retDue, dispatchDue) =>
                  let tolSt : Art444_1DestroyedToleranceStatus :=
                    match f.stampsUsedCount, f.unrecoverableDestroyedStampsCount with
                    | some 0, some 0 => .noStampsUsedZeroDestroyed
                    | some 0, some _ => .exceeds0_5PctToleranceExciseEquivalentDuePct170_3_26
                    | some used, some dest =>
                        -- Exact integer test for dest / used <= 0.5% (1/200): dest * 200 <= used
                        if dest * 200 ≤ used then .within0_5PctTolerancePct170_3_24
                        else .exceeds0_5PctToleranceExciseEquivalentDuePct170_3_26
                    | _, _ => .undeterminedNeedsCounts
                  let markSt : Art444_1MarkingStatus :=
                    if f.markingAppliedVisiblyAndTamperEvidentArt444_1_6 == some false ||
                       f.stampIntactAndMeetsNormSpecsArt444_1_5_7 == some false then
                      .treatedAsUnmarkedDamagedOrNonCompliantStampArt444_1_7
                    else if f.orderNoteAnnex41FiledAtCustomsArt444_1_9Pct170_3_10 == some false then
                      .blockedMissingCustomsOrderNoteArt444_1_8_9
                    else if f.markingAppliedVisiblyAndTamperEvidentArt444_1_6 == some true &&
                            f.stampIntactAndMeetsNormSpecsArt444_1_5_7 == some true &&
                            f.orderNoteAnnex41FiledAtCustomsArt444_1_9Pct170_3_10 == some true then
                      .compliantMarkedWithValidStampsArt444_1
                    else
                      .needsEvidence
                  .value ⟨markSt, unusedSt, tolSt, customsDue, printerDue, usageDue, retDue, dispatchDue,
                    art444_1MissingFacts f markSt unusedSt tolSt⟩

/-!
## 5. Articles 448, 451 & 451^1 — Forced Execution Disposal, OG 2/2001 Contravention Regime & AVR Sanctions Register
Covers `Art. 448(1)-(2)`, `Art. 451`, `Art. 451^1`.
-/

inductive Art448And451Track where
  | art448ForcedExecutionOfNonHarmonizedGoods
      (holderHasOutstandingTaxArrearsArt448_1 : Option Bool)
      (buyerMeetsApplicableStatutoryConditionsArt448_2 : Option Bool)
  | art451And451_1ContraventionRegimeAndRegister
      (isArt449Contravention : Option Bool)
      (isArt449_2_kOrTsSanction : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art448And451Facts where
  track : Art448And451Track
  deriving Repr, DecidableEq

inductive Art448And451OutcomeStatus where
  | eligibleForcedExecutionDisposalArt448_1_2
  | blockedBuyerFailsStatutoryConditionsArt448_2
  | notApplicableNoOutstandingTaxArrearsArt448_1
  | og2_2001AppliesAndAvrRegisterEntryRequiredArt451_451_1
  | og2_2001AppliesNotInAvr451_1RegisterScope
  | outsideArt449ContraventionScope
  | needsEvidence
  deriving Repr, DecidableEq

structure Art448And451Result where
  outcomeStatus : Art448And451OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- `Art. 448(1)-(2), 451, 451^1`: Evaluates forced-execution disposal eligibility of Art. 439
    excisable goods held by delinquent operators and buyer statutory eligibility (Art. 448), plus
    applicability of the OG 2/2001 contravention regime (Art. 451) and AVR centralized electronic
    sanctions register for Art. 449(2)(k) and Art. 444^1 tobacco marking sanctions (Art. 451^1). -/
def evalArt448And451EnforcementSanctionsAndRegister (f : Art448And451Facts) :
    Verdict Art448And451Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, [.inputFact "f_track" []]⟩
  | .art448ForcedExecutionOfNonHarmonizedGoods arrOpt buyerOpt =>
      match arrOpt with
      | some false => .value ⟨.notApplicableNoOutstandingTaxArrearsArt448_1, []⟩
      | none =>
          .value ⟨.needsEvidence,
            [.inputFact "f_track_art448_forced_execution_of_non_harmonized_goods_holder_has_outstanding_tax_arrears_art448_1" []]⟩
      | some true =>
          match buyerOpt with
          | some true => .value ⟨.eligibleForcedExecutionDisposalArt448_1_2, []⟩
          | some false => .value ⟨.blockedBuyerFailsStatutoryConditionsArt448_2, []⟩
          | none =>
              .value ⟨.needsEvidence,
                [.inputFact "f_track_art448_forced_execution_of_non_harmonized_goods_buyer_meets_applicable_statutory_conditions_art448_2" []]⟩
  | .art451And451_1ContraventionRegimeAndRegister art449Opt kTsOpt =>
      if art449Opt == some false && kTsOpt == some true then .blocked (.conflict 45101 45101)
      else if kTsOpt == some true then .value ⟨.og2_2001AppliesAndAvrRegisterEntryRequiredArt451_451_1, []⟩
      else match art449Opt with
      | some false => .value ⟨.outsideArt449ContraventionScope, []⟩
      | none =>
          .value ⟨.needsEvidence,
            [.inputFact "f_track_art451_and451_1_contravention_regime_and_register_is_art449_contravention" []]⟩
      | some true =>
          if kTsOpt.isSome then .value ⟨.og2_2001AppliesNotInAvr451_1RegisterScope, []⟩
          else
            .value ⟨.needsEvidence,
              [.inputFact "f_track_art451_and451_1_contravention_regime_and_register_is_art449_2_k_or_ts_sanction" []]⟩

/-!
## 6. Article 452 — Excise Criminal Offences, Exact Thresholds, Imprisonment Bands, Sealing & Transitional Exception
Covers `Art. 452(1)(a)-(n)` (incl. `h^1`), `Art. 452(2)(a)-(c)`, `Art. 452(3)`, `Art. 452(4)`.
-/

inductive Art452_1_hProductAndQty where
  | cigarettesPieces (count : Option Nat)
  | cigarillos3gPieces (count : Option Nat)
  | cigarsOver3gPieces (count : Option Nat)
  | smokingTobaccoKg (kg : Option Rat)
  | ethylAlcoholLitres (litres : Option Rat)
  | spiritsLitres (litres : Option Rat)
  | intermediateProductsLitres (litres : Option Rat)
  | fermentedNonBeerWineLitres (litres : Option Rat)
  | unknown
  deriving Repr, DecidableEq

inductive Art452_1_mProductAndQty where
  | heatedTobaccoKgCn2404_11_00 (kg : Option Rat)
  | chewingTobaccoKgCn2403_99_10_00 (kg : Option Rat)
  | nasalTobaccoKgCn2403_99_10_00 (kg : Option Rat)
  | unknown
  deriving Repr, DecidableEq

-- Use one exact quantity/limit pair for the criminal test and the Art. 449 boundary.
private def harmonizedLimit : Art452_1_hProductAndQty → Option (Rat × Rat)
  | .cigarettesPieces (some n) => some (n, 10000)
  | .cigarillos3gPieces (some n) => some (n, 400)
  | .cigarsOver3gPieces (some n) => some (n, 200)
  | .smokingTobaccoKg (some q) => some (q, 1)
  | .ethylAlcoholLitres (some q) => some (q, 40)
  | .spiritsLitres (some q) => some (q, 200)
  | .intermediateProductsLitres (some q) | .fermentedNonBeerWineLitres (some q) => some (q, 300)
  | _ => none

private def tobaccoLimit : Art452_1_mProductAndQty → Option (Rat × Rat)
  | .heatedTobaccoKgCn2404_11_00 (some q) => some (q, 7)
  | .chewingTobaccoKgCn2403_99_10_00 (some q)
  | .nasalTobaccoKgCn2403_99_10_00 (some q) => some (q, 1)
  | _ => none

def hasNegativeArt452_1_hQty (p : Art452_1_hProductAndQty) : Bool :=
  (harmonizedLimit p).any fun (q, _) => decide (q < 0)

def hasNegativeArt452_1_mQty (p : Art452_1_mProductAndQty) : Bool :=
  (tobaccoLimit p).any fun (q, _) => decide (q < 0)

def exceedsArt452_1_hThreshold (p : Art452_1_hProductAndQty) : Option Bool :=
  (harmonizedLimit p).map fun (q, limit) => decide (q > limit)

def exceedsArt452_1_mThreshold (p : Art452_1_mProductAndQty) : Option Bool :=
  (tobaccoLimit p).map fun (q, limit) => decide (q > limit)

inductive Art452Conduct where
  | productionOutsideAuthorizedWarehouseArt452_1_a
  | bulkAlcoholPurchaseFromNonProducerOrNonRegConsignorArt452_1_b
  | breachArt345_3To3_3Or3_5Art452_1_c
  | counterfeitMarkingOrHoldingCounterfeitInWarehouseArt452_1_d
  | refusalOfUnannouncedWarehouseControlAccessArt452_1_e
  | unlawfulDeliveryOfEnergyResiduesForProcessingArt452_1_f
  | unlawfulPurchaseOfEnergyResiduesForProcessingArt452_1_g
  | unmarkedOrImproperHarmonizedGoodsArt452_1_h
      (heldInsideFiscalWarehouse : Option Bool)
      (productAndQty : Art452_1_hProductAndQty)
  | repeatedArt449_2_kCumulatedInCalendarYearArt452_1_h_1
      (offenceCountInCalendarYear : Option Nat)
      (cumulatedProductAndQty : Art452_1_hProductAndQty)
  | unauthorizedPipesUncalibratedTanksOrPreMeterTapsArt452_1_i
  | unmarkedOrImproperArt355_3_gFuelArt452_1_j
      (coveredByArt425_2Exception : Option Bool)
  | breachArt427_5OrArt430_4FuelMarkingSubstancesArt452_1_k
      (actDate : Option Day)
      (markedPerArt427_5_1Or430_4_1BeforeCutoff : Option Bool)
  | fuelMarkerOrDyeNeutralizationArt452_1_l
  | unmarkedOrImproperArt439_2_aOrGTobaccoArt452_1_m
      (productAndQty : Art452_1_mProductAndQty)
  | repeatedArt449_2_tsCumulatedInYearArt452_1_n
      (offenceCountInYear : Option Nat)
      (cumulatedProductAndQty : Art452_1_mProductAndQty)
  | unknown
  deriving Repr, DecidableEq

structure Art452CriminalFacts where
  conduct : Art452Conduct
  deriving Repr, DecidableEq

inductive Art452CriminalStatus where
  | criminalOffenceArt452_1
  | belowCriminalThresholdRemainsContraventionArt449
  | exactThresholdReviewArt449
  | cumulativeLimitNotExceededArt452
  | zeroQuantityNoThresholdOffence
  | noOffenceZeroActsCommitted
  | excludedHeldInFiscalWarehouseOrArt425_2Exception
  | decriminalizedTransitionalBefore1June2024Art452_4
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art452PenaltyBand where
  | imprisonment6MonthsTo3YearsArt452_2_a
  | imprisonment1To5YearsArt452_2_b
  | imprisonment2To7YearsArt452_2_c
  | noArt452CriminalPenalty
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art452ControlMeasureArt452_3 where
  | stopActivitySealInstallationAndProposeSuspensionOrRevocationArt452_3
  | notTriggeredByArt452_3List
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art452CriminalResult where
  criminalStatus : Art452CriminalStatus
  imprisonmentRange : Art452PenaltyBand
  controlMeasureArt452_3 : Art452ControlMeasureArt452_3
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art452HProductMissingFacts (isRepeated : Bool) (pq : Art452_1_hProductAndQty) : List FactKey :=
  if isRepeated then
    match pq with
    | .cigarettesPieces none =>
        [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_cumulated_product_and_qty_cigarettes_pieces_count" []]
    | .cigarillos3gPieces none =>
        [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_cumulated_product_and_qty_cigarillos3g_pieces_count" []]
    | .cigarsOver3gPieces none =>
        [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_cumulated_product_and_qty_cigars_over3g_pieces_count" []]
    | .smokingTobaccoKg none =>
        [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_cumulated_product_and_qty_smoking_tobacco_kg_kg" []]
    | .ethylAlcoholLitres none =>
        [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_cumulated_product_and_qty_ethyl_alcohol_litres_litres" []]
    | .spiritsLitres none =>
        [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_cumulated_product_and_qty_spirits_litres_litres" []]
    | .intermediateProductsLitres none =>
        [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_cumulated_product_and_qty_intermediate_products_litres_litres" []]
    | .fermentedNonBeerWineLitres none =>
        [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_cumulated_product_and_qty_fermented_non_beer_wine_litres_litres" []]
    | .unknown =>
        [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_cumulated_product_and_qty" []]
    | _ => []
  else
    match pq with
    | .cigarettesPieces none =>
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty_cigarettes_pieces_count" []]
    | .cigarillos3gPieces none =>
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty_cigarillos3g_pieces_count" []]
    | .cigarsOver3gPieces none =>
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty_cigars_over3g_pieces_count" []]
    | .smokingTobaccoKg none =>
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty_smoking_tobacco_kg_kg" []]
    | .ethylAlcoholLitres none =>
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty_ethyl_alcohol_litres_litres" []]
    | .spiritsLitres none =>
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty_spirits_litres_litres" []]
    | .intermediateProductsLitres none =>
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty_intermediate_products_litres_litres" []]
    | .fermentedNonBeerWineLitres none =>
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty_fermented_non_beer_wine_litres_litres" []]
    | .unknown =>
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty" []]
    | _ => []

private def art452MProductMissingFacts (isRepeated : Bool) (pq : Art452_1_mProductAndQty) : List FactKey :=
  if isRepeated then
    match pq with
    | .heatedTobaccoKgCn2404_11_00 none =>
        [.inputFact "f_conduct_repeated_art449_2_ts_cumulated_in_year_art452_1_n_cumulated_product_and_qty_heated_tobacco_kg_cn2404_11_00_kg" []]
    | .chewingTobaccoKgCn2403_99_10_00 none =>
        [.inputFact "f_conduct_repeated_art449_2_ts_cumulated_in_year_art452_1_n_cumulated_product_and_qty_chewing_tobacco_kg_cn2403_99_10_00_kg" []]
    | .nasalTobaccoKgCn2403_99_10_00 none =>
        [.inputFact "f_conduct_repeated_art449_2_ts_cumulated_in_year_art452_1_n_cumulated_product_and_qty_nasal_tobacco_kg_cn2403_99_10_00_kg" []]
    | .unknown =>
        [.inputFact "f_conduct_repeated_art449_2_ts_cumulated_in_year_art452_1_n_cumulated_product_and_qty" []]
    | _ => []
  else
    match pq with
    | .heatedTobaccoKgCn2404_11_00 none =>
        [.inputFact "f_conduct_unmarked_or_improper_art439_2_a_or_g_tobacco_art452_1_m_product_and_qty_heated_tobacco_kg_cn2404_11_00_kg" []]
    | .chewingTobaccoKgCn2403_99_10_00 none =>
        [.inputFact "f_conduct_unmarked_or_improper_art439_2_a_or_g_tobacco_art452_1_m_product_and_qty_chewing_tobacco_kg_cn2403_99_10_00_kg" []]
    | .nasalTobaccoKgCn2403_99_10_00 none =>
        [.inputFact "f_conduct_unmarked_or_improper_art439_2_a_or_g_tobacco_art452_1_m_product_and_qty_nasal_tobacco_kg_cn2403_99_10_00_kg" []]
    | .unknown =>
        [.inputFact "f_conduct_unmarked_or_improper_art439_2_a_or_g_tobacco_art452_1_m_product_and_qty" []]
    | _ => []

private def art452MissingFacts (f : Art452CriminalFacts) (status : Art452CriminalStatus) : List FactKey :=
  if status != .needsEvidence then []
  else
    match f.conduct with
    | .unmarkedOrImproperHarmonizedGoodsArt452_1_h inWhOpt prodQty =>
        if inWhOpt != some false then
          if inWhOpt.isNone then
            [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_held_inside_fiscal_warehouse" []]
          else []
        else art452HProductMissingFacts false prodQty
    | .repeatedArt449_2_kCumulatedInCalendarYearArt452_1_h_1 cntOpt prodQty =>
        (if cntOpt.isNone then
          [.inputFact "f_conduct_repeated_art449_2_k_cumulated_in_calendar_year_art452_1_h_1_offence_count_in_calendar_year" []]
        else []) ++
        art452HProductMissingFacts true prodQty
    | .unmarkedOrImproperArt355_3_gFuelArt452_1_j excOpt =>
        if excOpt.isNone then
          [.inputFact "f_conduct_unmarked_or_improper_art355_3_g_fuel_art452_1_j_covered_by_art425_2_exception" []]
        else []
    | .breachArt427_5OrArt430_4FuelMarkingSubstancesArt452_1_k dtOpt transOpt =>
        if dtOpt.isNone then
          [.inputFact "f_conduct_breach_art427_5_or_art430_4_fuel_marking_substances_art452_1_k_act_date" []]
        else if transOpt.isNone then
          [.inputFact "f_conduct_breach_art427_5_or_art430_4_fuel_marking_substances_art452_1_k_marked_per_art427_5_1_or430_4_1_before_cutoff" []]
        else []
    | .unmarkedOrImproperArt439_2_aOrGTobaccoArt452_1_m prodQty =>
        art452MProductMissingFacts false prodQty
    | .repeatedArt449_2_tsCumulatedInYearArt452_1_n cntOpt prodQty =>
        (if cntOpt.isNone then
          [.inputFact "f_conduct_repeated_art449_2_ts_cumulated_in_year_art452_1_n_offence_count_in_year" []]
        else []) ++
        art452MProductMissingFacts true prodQty
    | .unknown => [.inputFact "f_conduct" []]
    | _ => []

private def evalQuantity452 (count : Option Nat) (quantity : Option (Rat × Rat)) :
    Verdict Art452CriminalResult :=
  match count, quantity with
  | some 0, some (q, _) =>
      if q != 0 then .blocked (.conflict 45202 45202)
      else .value ⟨.noOffenceZeroActsCommitted, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩
  | some 0, none =>
      .value ⟨.noOffenceZeroActsCommitted, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩
  | some n, some (q, limit) =>
      if q == 0 then
        .value ⟨.zeroQuantityNoThresholdOffence, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩
      else if q > limit then
        .value ⟨.criminalOffenceArt452_1, .imprisonment2To7YearsArt452_2_c, .notTriggeredByArt452_3List, []⟩
      else if n > 1 then
        .value ⟨.cumulativeLimitNotExceededArt452, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩
      else if q == limit then
        -- Art. 449 uses strictly below, Art. 452 strictly above.
        .value ⟨.exactThresholdReviewArt449, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩
      else
        .value ⟨.belowCriminalThresholdRemainsContraventionArt449, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩
  | _, _ => .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .notTriggeredByArt452_3List, []⟩

/-- `Art. 452(1)-(4)`: Classifies all active excise criminal offences (letters a-n incl. h^1),
    evaluates exact quantitative thresholds for (h)/(h^1) and (m)/(n), assigns the three statutory
    imprisonment bands under Art. 452(2)(a)-(c), determines mandatory activity stoppage,
    installation sealing, and authorization suspension/revocation referral for letters (b)-(e),
    (g), and (i) under Art. 452(3), and applies the pre-1 June 2024 transitional decriminalization
    exception for Art. 452(1)(k) under Art. 452(4). -/
def evalArt452ExciseCriminalOffences (f : Art452CriminalFacts) : Verdict Art452CriminalResult :=
  let vRes : Verdict Art452CriminalResult :=
    match f.conduct with
    | .unknown =>
        .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
    | .productionOutsideAuthorizedWarehouseArt452_1_a =>
        .value ⟨.criminalOffenceArt452_1, .imprisonment2To7YearsArt452_2_c, .notTriggeredByArt452_3List, []⟩
    | .bulkAlcoholPurchaseFromNonProducerOrNonRegConsignorArt452_1_b
    | .refusalOfUnannouncedWarehouseControlAccessArt452_1_e
    | .unauthorizedPipesUncalibratedTanksOrPreMeterTapsArt452_1_i =>
        .value ⟨.criminalOffenceArt452_1, .imprisonment1To5YearsArt452_2_b,
                .stopActivitySealInstallationAndProposeSuspensionOrRevocationArt452_3, []⟩
    | .breachArt345_3To3_3Or3_5Art452_1_c
    | .counterfeitMarkingOrHoldingCounterfeitInWarehouseArt452_1_d =>
        .value ⟨.criminalOffenceArt452_1, .imprisonment2To7YearsArt452_2_c,
                .stopActivitySealInstallationAndProposeSuspensionOrRevocationArt452_3, []⟩
    | .unlawfulDeliveryOfEnergyResiduesForProcessingArt452_1_f =>
        .value ⟨.criminalOffenceArt452_1, .imprisonment6MonthsTo3YearsArt452_2_a, .notTriggeredByArt452_3List, []⟩
    | .unlawfulPurchaseOfEnergyResiduesForProcessingArt452_1_g =>
        .value ⟨.criminalOffenceArt452_1, .imprisonment6MonthsTo3YearsArt452_2_a,
                .stopActivitySealInstallationAndProposeSuspensionOrRevocationArt452_3, []⟩
    | .fuelMarkerOrDyeNeutralizationArt452_1_l =>
        .value ⟨.criminalOffenceArt452_1, .imprisonment2To7YearsArt452_2_c, .notTriggeredByArt452_3List, []⟩
    | .unmarkedOrImproperHarmonizedGoodsArt452_1_h inWhOpt prodQty =>
        if hasNegativeArt452_1_hQty prodQty then
          .blocked (.conflict 45201 45201)
        else
          match inWhOpt with
          | some true =>
              .value ⟨.excludedHeldInFiscalWarehouseOrArt425_2Exception, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩
          | none =>
              .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .notTriggeredByArt452_3List, []⟩
          | some false => evalQuantity452 (some 1) (harmonizedLimit prodQty)
    | .repeatedArt449_2_kCumulatedInCalendarYearArt452_1_h_1 cntOpt prodQty =>
        if hasNegativeArt452_1_hQty prodQty then .blocked (.conflict 45201 45201)
        else evalQuantity452 cntOpt (harmonizedLimit prodQty)
    | .unmarkedOrImproperArt355_3_gFuelArt452_1_j excOpt =>
        match excOpt with
        | some true =>
            .value ⟨.excludedHeldInFiscalWarehouseOrArt425_2Exception, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩
        | some false =>
            .value ⟨.criminalOffenceArt452_1, .imprisonment1To5YearsArt452_2_b, .notTriggeredByArt452_3List, []⟩
        | none =>
            .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .notTriggeredByArt452_3List, []⟩
    | .breachArt427_5OrArt430_4FuelMarkingSubstancesArt452_1_k dtOpt transOpt =>
        match dtOpt with
        | none => .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .notTriggeredByArt452_3List, []⟩
        | some dt =>
            if dt < ymd 2016 1 1 then .blocked (.outOfScope 45203)
            else if dt ≥ ymd 2024 6 1 then
              .value ⟨.criminalOffenceArt452_1, .imprisonment1To5YearsArt452_2_b, .notTriggeredByArt452_3List, []⟩
            else
              match transOpt with
              | some true =>
                  .value ⟨.decriminalizedTransitionalBefore1June2024Art452_4, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩
              | some false =>
                  .value ⟨.criminalOffenceArt452_1, .imprisonment1To5YearsArt452_2_b, .notTriggeredByArt452_3List, []⟩
              | none =>
                  .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .notTriggeredByArt452_3List, []⟩
    | .unmarkedOrImproperArt439_2_aOrGTobaccoArt452_1_m prodQty =>
        if hasNegativeArt452_1_mQty prodQty then .blocked (.conflict 45201 45201)
        else evalQuantity452 (some 1) (tobaccoLimit prodQty)
    | .repeatedArt449_2_tsCumulatedInYearArt452_1_n cntOpt prodQty =>
        if hasNegativeArt452_1_mQty prodQty then .blocked (.conflict 45201 45201)
        else evalQuantity452 cntOpt (tobaccoLimit prodQty)
  Core.Verdict.bind vRes fun res => .value { res with missingFacts := art452MissingFacts f res.criminalStatus }

/-!
## 7. Universal Lean Kernel Proofs (`∀`) & Concrete Regressions
-/

/-- **U1 (`HG pct. 165(3)`)**: Restaurant and catering service of Art. 439(2)(d)-(e) sugary drinks
    is universally excluded from Art. 440 production and Art. 441 domestic-sale exigibility, while
    non-sugary Art. 439 products (heated tobacco, e-liquids, pouches, etc.) are never excluded. -/
theorem pct165_3_restaurant_catering_excluded_art440_441 (saleOpt : Option Day)
    (current : saleOpt.any (fun d => decide (d < ymd 2025 1 1)) = false) :
    evalArt440And441NonHarmonizedTaxableEventAndChargeability
      ⟨.domesticProductionAndSaleInRomania (some true) (some true) saleOpt⟩ =
      .value ⟨.excludedRestaurantOrCateringServicePct165_3, .notExigibleExcludedOrOutsideArt440, []⟩ := by
  cases saleOpt with
  | none => rfl
  | some d =>
      simp [evalArt440And441NonHarmonizedTaxableEventAndChargeability, show ¬d < ymd 2025 1 1 by simpa using current]

theorem pct165_3_catering_never_excludes_non_sugary_products (cateringOpt : Option Bool) (saleDay : Day)
    (current : ¬saleDay < ymd 2025 1 1) :
    evalArt440And441NonHarmonizedTaxableEventAndChargeability
      ⟨.domesticProductionAndSaleInRomania (some false) cateringOpt (some saleDay)⟩ =
      .value ⟨.taxableEventOnProductionArt440, .exigibleOnDomesticSaleArt441_c saleDay, []⟩ := by
  simp [evalArt440And441NonHarmonizedTaxableEventAndChargeability, current]

/-- **U2 (`Art. 448^2(2)`)**: Every approved special refund for Romanian production warehouse goods
    is universally capped at the excise amount actually paid to the state budget. -/
theorem art448_2_2_refund_never_exceeds_excise_paid (paid claimed : Nat) :
    ∃ r, evalArt443And448_2NonHarmonizedExciseRefunds
      ⟨.art448_2RoProdWarehouseExportOrIntraEu (some true) (some paid) (some claimed) (some true) (some true) (some true) (some true) (some true), none⟩ =
      .value r ∧ (∃ cap, r.refundableAmountCapBani = some cap ∧ cap ≤ paid) := by
  by_cases empty : paid = 0 ∨ claimed = 0
  · refine ⟨⟨.noPositivePaidExciseOrClaim, some 0, none, []⟩, ?_, 0, rfl, Nat.zero_le _⟩
    simp [evalArt443And448_2NonHarmonizedExciseRefunds, art443RefundMissingFacts, empty]
  by_cases h : claimed ≤ paid
  · refine ⟨⟨.eligibleFullRefundClaimWithinPaidExcise, some claimed, none, [.inputFact "f_claim_filing_date" []]⟩, ?_, claimed, rfl, h⟩
    simp [evalArt443And448_2NonHarmonizedExciseRefunds, art443RefundMissingFacts, empty, h]
  · refine ⟨⟨.eligibleRefundCappedAtExciseActuallyPaidArt448_2_2, some paid, none, [.inputFact "f_claim_filing_date" []]⟩, ?_, paid, rfl, Nat.le_refl paid⟩
    simp [evalArt443And448_2NonHarmonizedExciseRefunds, art443RefundMissingFacts, empty, h]

/-- **U3 (`Art. 446`)**: Importers under Art. 444(1) are universally exempt from the monthly
    Art. 446 excise declaration obligation, regardless of reporting month. -/
theorem art446_importer_exempt_from_monthly_return
    (pg : Art444ProductAuthGroup) (valid : pg ≠ .art448_1RoProductionWarehouseHarmonizedRegime) (dom : Option Bool)
    (ann : Option Nat) (rm : Option Art446ReportingMonth) :
    ∃ r, evalArt444And446TaxpayerAuthorizationRepAndMonthlyReturn
      ⟨.importerArt444_1, pg, dom, ann, rm⟩ = .value r ∧
      r.monthlyDeclarationStatus = .exemptImporterNoMonthlyArt446Declaration := by
  cases pg <;> first | exact (valid rfl).elim | exact ⟨_, rfl, rfl⟩

/-- **U4 (`Art. 444^1(7)`)**: A damaged or non-compliant stamp on taxable Art. 439(2)(a) or (g)
    products is universally treated as unmarked under Art. 444^1(7). -/
theorem art444_1_7_damaged_stamp_treated_as_unmarked
    (vis ord unused : Option Bool) (used dest : Option Nat) :
    ∃ r, evalArt444s1NonHarmonizedStampMarking
      ⟨.heatedTobaccoArt439_2_a, .noneTaxableForRoMarket, vis, some false, ord,
       none, none, none, none, unused, used, dest, none⟩ = .value r ∧
      r.markingComplianceStatus = .treatedAsUnmarkedDamagedOrNonCompliantStampArt444_1_7 := by
  cases unused with
  | none =>
      cases vis with
      | none => refine ⟨_, rfl, rfl⟩
      | some b => cases b <;> refine ⟨_, rfl, rfl⟩
  | some u =>
      cases u <;> cases vis with
      | none => refine ⟨_, rfl, rfl⟩
      | some b => cases b <;> refine ⟨_, rfl, rfl⟩

/-- **U5 (`Art. 452(1)(h)` & `(m)`)**: Exact strict-excess boundaries for cigarettes (`10000` vs
    `10001`) and heated tobacco (`7` vs `7.1` kg) are kernel-verified. -/
theorem art452_1_h_m_exact_threshold_boundaries :
    exceedsArt452_1_hThreshold (.cigarettesPieces (some 10000)) = some false ∧
    exceedsArt452_1_hThreshold (.cigarettesPieces (some 10001)) = some true ∧
    exceedsArt452_1_mThreshold (.heatedTobaccoKgCn2404_11_00 (some (7 : Rat))) = some false ∧
    exceedsArt452_1_mThreshold (.heatedTobaccoKgCn2404_11_00 (some ((71 : Rat) / 10))) = some true := by
  decide +kernel

/-- **U6 (`Art. 452(4)`)**: Before 1 June 2024, noncompliance with Art. 427(5) or Art. 430(4) is
    universally decriminalized when marking complied with Art. 427(5^1) / Art. 430(4^1). -/
theorem art452_4_transitional_decriminalization (dt : Day) (start : ¬ dt < ymd 2016 1 1) (h : dt < ymd 2024 6 1) :
    evalArt452ExciseCriminalOffences
      ⟨.breachArt427_5OrArt430_4FuelMarkingSubstancesArt452_1_k (some dt) (some true)⟩ =
      .value ⟨.decriminalizedTransitionalBefore1June2024Art452_4, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩ := by
  have hnot : ¬(dt ≥ ymd 2024 6 1) := Int.not_le.mpr h
  simp [evalArt452ExciseCriminalOffences, art452MissingFacts, Core.Verdict.bind, start, hnot]

/-- Kernel-checked concrete regressions across Arts. 440-441, 443/448^2, 444/446, 444^1, 448/451, and 452. -/
theorem art440_452_checks :
    -- 1. Art. 441(a): intra-EU acquisition exigible on receipt date in Romania; non-sugary catering NOT excluded
    (evalArt440And441NonHarmonizedTaxableEventAndChargeability
      ⟨.icaInRomania (some (ymd 2026 6 10))⟩ =
      .value ⟨.taxableEventOnIcaArt440, .exigibleOnReceiptInRomaniaArt441_a (ymd 2026 6 10), []⟩) ∧
    (evalArt440And441NonHarmonizedTaxableEventAndChargeability
      ⟨.domesticProductionAndSaleInRomania (some false) (some true) (some (ymd 2026 6 15))⟩ =
      .value ⟨.taxableEventOnProductionArt440, .exigibleOnDomesticSaleArt441_c (ymd 2026 6 15), []⟩) ∧
    -- 2. Art. 448^2(1)-(2): 30 free days (2026-06-02 + 31 -> 2026-07-03); ineligible Art. 443(2) with 2024 date does NOT crash; unmarked sugary drink export eligible
    (evalArt443And448_2NonHarmonizedExciseRefunds
      ⟨.art448_2RoProdWarehouseExportOrIntraEu (some true) (some 200000) (some 250000)
         (some true) (some true) (some true) (some true) (some true), some (ymd 2026 6 2)⟩ =
      .value ⟨.eligibleRefundCappedAtExciseActuallyPaidArt448_2_2, some 200000, some (ymd 2026 7 3), []⟩) ∧
    (evalArt443And448_2NonHarmonizedExciseRefunds
      ⟨.art443_2WithdrawnUnfitOrNonMarketable (some 100000) (some 100000) (some false) (some true) (some true),
         some (ymd 2024 6 1)⟩ =
      .value ⟨.ineligibleNotUnfitOrNonMarketableArt443_2, none, none, []⟩) ∧
    (evalArt443And448_2NonHarmonizedExciseRefunds
      ⟨.art443_1DirectEuOrImportThenDispatchExportOrReturn (some 100000) (some 100000) .exportOutsideEuPct166
         (some 7) (some true) (some false) (some false) none, none⟩ =
      .value ⟨.eligibleFullRefundClaimWithinPaidExcise, some 100000, none, [.inputFact "f_claim_filing_date" []]⟩) ∧
    -- 3. Art. 444 & 446: exact Rat 3% guarantee (333 -> 999/100); invalid month 15 blocked; Nov 2026 due 2026-12-21
    (evalArt444And446TaxpayerAuthorizationRepAndMonthlyReturn
      ⟨.intraEuAcquirerArt444_1, .groupA_C_F_G_RequiresAuthorizationArt444_3,
       some false, some 333, some ⟨2026, 11⟩⟩ =
      .value ⟨.art444ExcisePayer, .mustAuthorizeAtTerritorialCustomsWith3PctGuaranteeArt444_3,
              some ((999 : Rat) / 100), .mustAppointRomanianFiscalRepresentativeArt444_4,
              .mandatoryMonthlyDeclarationIncludingNilReturnArt446, some (ymd 2026 12 21), []⟩) ∧
    (evalArt444And446TaxpayerAuthorizationRepAndMonthlyReturn
      ⟨.intraEuAcquirerArt444_1, .groupA_C_F_G_RequiresAuthorizationArt444_3,
       some true, some 1000000, some ⟨2026, 15⟩⟩ =
      .blocked (.conflict 44601 44601)) ∧
    -- 4. Art. 444^1(13) & pct. 170^3(21),(24): Saturday 2026-07-18 rolls to Monday 2026-07-20; Sunday 2026-07-19 still within usage; non-subject with 2024 date does NOT crash; 0/0 not within 0.5%
    (evalArt444s1NonHarmonizedStampMarking
      ⟨.heatedTobaccoArt439_2_a, .noneTaxableForRoMarket, some true, some true, some true,
       none, none, some (ymd 2026 1 18), some (ymd 2026 7 19), some true, some 0, some 0, some .domesticProduction⟩ =
      .value ⟨.compliantMarkedWithValidStampsArt444_1,
              .withinSixMonthUsageWindowArt444_1_13,
              .noStampsUsedZeroDestroyed,
              none, none, some (ymd 2026 7 20), some (ymd 2027 1 20), none, []⟩) ∧
    (evalArt444s1NonHarmonizedStampMarking
      ⟨.otherArt439ProductNotSubjectToArt444_1, .unknown, none, none, none,
       some (ymd 2024 6 1), none, none, none, none, none, none, none⟩ =
      .value ⟨.notSubjectOtherArt439Product, .notApplicableNotSubjectOrExempt,
              .notApplicableNotSubjectOrExempt, none, none, none, none, none, []⟩) ∧
    -- 5. Art. 451 & 451^1: Art. 449(2) marking sanction -> OG 2/2001 + AVR centralized register
    (evalArt448And451EnforcementSanctionsAndRegister
      ⟨.art451And451_1ContraventionRegimeAndRegister (some true) (some true)⟩ =
      .value ⟨.og2_2001AppliesAndAvrRegisterEntryRequiredArt451_451_1, []⟩) ∧
    -- 6. Art. 452: single over-threshold act under (h^1) is criminal; negative kg blocked; 0 acts -> noOffence
    (evalArt452ExciseCriminalOffences
      ⟨.repeatedArt449_2_kCumulatedInCalendarYearArt452_1_h_1 (some 1) (.cigarettesPieces (some 50000))⟩ =
      .value ⟨.criminalOffenceArt452_1, .imprisonment2To7YearsArt452_2_c, .notTriggeredByArt452_3List, []⟩) ∧
    (evalArt452ExciseCriminalOffences
      ⟨.unmarkedOrImproperHarmonizedGoodsArt452_1_h (some false) (.smokingTobaccoKg (some (-5 : Rat)))⟩ =
      .blocked (.conflict 45201 45201)) ∧
    (evalArt452ExciseCriminalOffences
      ⟨.repeatedArt449_2_tsCumulatedInYearArt452_1_n (some 0) (.heatedTobaccoKgCn2404_11_00 (some (0 : Rat)))⟩ =
      .value ⟨.noOffenceZeroActsCommitted, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩) := by
  decide +kernel

theorem art444_production_before_marketing_requires_notice :
    evalArt444And446TaxpayerAuthorizationRepAndMonthlyReturn
      ⟨.producerOwningRawMaterialOwnOrOutsourcedArt444_1_2 (some false),
       .groupD_E_SugaryDrinksRequiresCustomsNoticeArt444_3_1, none, none, none⟩ =
      .value ⟨.notArt444ExcisePayer, .mustNotifyTerritorialCustomsAnnex45_1Art444_3_1, none,
              .notRequiredNonPayer, .notRequiredNonPayer, none, []⟩ := by
  decide +kernel

theorem art452_exact_boundary_does_not_decide_art449 :
    evalArt452ExciseCriminalOffences
      ⟨.unmarkedOrImproperHarmonizedGoodsArt452_1_h (some false) (.cigarettesPieces (some 10000))⟩ =
      .value ⟨.exactThresholdReviewArt449, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩ ∧
    evalArt452ExciseCriminalOffences
      ⟨.unmarkedOrImproperArt439_2_aOrGTobaccoArt452_1_m (.heatedTobaccoKgCn2404_11_00 (some 7))⟩ =
      .value ⟨.exactThresholdReviewArt449, .noArt452CriminalPenalty, .notTriggeredByArt452_3List, []⟩ := by
  decide +kernel

theorem art448_2_unmarked_goods_no_minutes_required (minutes : Option Bool) :
    evalArt443And448_2NonHarmonizedExciseRefunds
      ⟨.art448_2RoProdWarehouseExportOrIntraEu (some true) (some 100) (some 100)
         (some true) (some true) minutes (some true) (some false), none⟩ =
      .value ⟨.eligibleFullRefundClaimWithinPaidExcise, some 100, none, [.inputFact "f_claim_filing_date" []]⟩ := by
  rfl

theorem art440_452_missing_facts_checks :
    (match evalArt440And441NonHarmonizedTaxableEventAndChargeability
      ⟨.icaInRomania none⟩ with
    | .value r => r.missingFacts == [.inputFact "f_channel_ica_in_romania_receipt_date_in_romania_date" []]
    | _ => false) = true ∧
    (match evalArt444And446TaxpayerAuthorizationRepAndMonthlyReturn
      ⟨.intraEuAcquirerArt444_1, .groupA_C_F_G_RequiresAuthorizationArt444_3, none, none, none⟩ with
    | .value r => r.missingFacts ==
        [.inputFact "f_annual_prior_or_estimated_excise_lei" [],
         .inputFact "f_has_romanian_fiscal_domicile" [],
         .inputFact "f_reporting_month_year" [],
         .inputFact "f_reporting_month_month" []]
    | _ => false) = true ∧
    (match evalArt452ExciseCriminalOffences
      ⟨.unmarkedOrImproperHarmonizedGoodsArt452_1_h (some false) (.cigarettesPieces none)⟩ with
    | .value r => r.missingFacts ==
        [.inputFact "f_conduct_unmarked_or_improper_harmonized_goods_art452_1_h_product_and_qty_cigarettes_pieces_count" []]
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art440_452
