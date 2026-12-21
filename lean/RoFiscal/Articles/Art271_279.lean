-- ABOUTME: Verified Fiscal Code Title VII VAT Chapters III-V rules: services, ICAs, vouchers, place of goods/ICA/import/services, EU 10k threshold, and Calafat-Vidin bridge override (Arts. 271-279).
-- ABOUTME: Preserves all 11 protected supported rows (275(2)-(5), 276(1)-(2),(4), 277(1), 278^1(2), 279(2)-(3)) and existing VatResidual / TitleVII / VatSpecial paths intact.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.CF.T08

namespace RoFiscal.Articles.Art271_279

open RoFiscal.Core

/-- Corpus leaf pins for Title VII VAT Articles 271, 273, 274^1, 275, 276, 277, 278, 278^1, and 279. -/
def art271_279CorpusPins : List RoFiscal.Corpus.ArtRec :=
  [ RoFiscal.Generated.CF.T08.a_27100
  , RoFiscal.Generated.CF.T08.a_27300
  , RoFiscal.Generated.CF.T08.a_27401
  , RoFiscal.Generated.CF.T08.a_27500
  , RoFiscal.Generated.CF.T08.a_27600
  , RoFiscal.Generated.CF.T08.a_27700
  , RoFiscal.Generated.CF.T08.a_27800
  , RoFiscal.Generated.CF.T08.a_27801
  , RoFiscal.Generated.CF.T08.a_27900 ]

/-!
## 1. Article 271(1)-(6) — Supply of Services, Commissionaire, Named Categories, Deemed-Paid Private Use & Carve-Outs
-/

inductive Art271NamedCategory where
  | rentalOrLeasingArt271_3_a
  | intangibleRightsAssignmentArt271_3_b
  | nonCompeteOrTolerationArt271_3_c
  | publicAuthorityOrderOrLawArt271_3_d
  | disclosedIntermediationInNameOfAnotherArt271_3_e
  | otherNonGoodsOperationArt271_1
  | privateCopyCompensationHg8_12
  | unknown
  deriving Repr, DecidableEq

inductive Art271Track where
  | generalAndNamedServiceArt271_1_3
      (constitutesSupplyOfGoodsArt270 : Option Bool)
      (category : Art271NamedCategory)
  | undisclosedCommissionaireArt271_2
      (intermediaryIsTaxablePerson : Option Bool)
      (actingInOwnNameForAnother : Option Bool)
      (takesPartInServiceSupply : Option Bool)
  | deemedPaidFreeOrPrivateUseArt271_4_5
      (isCapitalGood : Option Bool)
      (vatDeductedTotallyOrPartially : Option Bool)
      (subjectToArt298FiftyPctCap : Option Bool)
      (isNonBusinessPurpose : Option Bool)
      (coveredByArt271_5_aSponsorshipProtocolOrPatronage : Option Bool)
      (coveredByArt271_5_b_cPromoOrWarrantyFreeServiceOnly : Option Bool)
      (isFreeServiceNotAssetUse : Option Bool)
      (taxablePersonAndBusinessAssetIfUsed : Option Bool)
  | shareholderOrBusinessTransferArt271_6
      (qualifiesAsArt270_7BusinessTransferSuccession : Option Bool)
      (distributedFreeToShareholdersWithPriorDeductionArt270_5 : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art271Facts where
  track : Art271Track
  deriving Repr, DecidableEq

inductive Art271OutcomeStatus where
  | supplyOfGoodsArt270NotServiceArt271_1
  | supplyOfServicesUnderArt271_1_3
  | commissionaireDeemedReceivedAndSuppliedOwnNameArt271_2
  | notOwnNameCommissionaireArt271_2
  | deemedSupplyOfServicesForConsiderationArt271_4
  | excludedFromDeemedPaidByArt271_5OrCapitalOrArt298OrBusinessUse
  | businessTransferSuccessionNotSupplyArt271_6_270_7
  | deemedPaidShareholderDistributionArt271_6_270_5
  | ordinarySupplyOutsideArt271_6SpecialRules
  | privateCopyLevyOutsideServicesHg8_12
  | outsideTaxablePersonOrBusinessAssetsArt271_4
  | needsEvidence
  deriving Repr, DecidableEq

structure Art271Result where
  outcomeStatus : Art271OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art271MissingFacts (track : Art271Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .generalAndNamedServiceArt271_1_3 isGoodsOpt cat =>
      if isGoodsOpt.isNone then [.inputFact "f_track_general_and_named_service_art271_1_3_constitutes_supply_of_goods_art270" []]
      else if isGoodsOpt == some false && cat == .unknown then [.inputFact "f_track_general_and_named_service_art271_1_3_category" []]
      else []
  | .undisclosedCommissionaireArt271_2 taxOpt ownOpt takesOpt =>
      (if taxOpt.isNone then [.inputFact "f_track_undisclosed_commissionaire_art271_2_intermediary_is_taxable_person" []] else []) ++
      (if ownOpt.isNone then [.inputFact "f_track_undisclosed_commissionaire_art271_2_acting_in_own_name_for_another" []] else []) ++
      (if takesOpt.isNone then [.inputFact "f_track_undisclosed_commissionaire_art271_2_takes_part_in_service_supply" []] else [])
  | .deemedPaidFreeOrPrivateUseArt271_4_5 capOpt dedOpt cap50Opt nonBizOpt exc5aOpt exc5bcOpt freeSvcOpt scopeOpt =>
      (if nonBizOpt.isNone then [.inputFact "f_track_deemed_paid_free_or_private_use_art271_4_5_is_non_business_purpose" []] else []) ++
      (if exc5aOpt.isNone then [.inputFact "f_track_deemed_paid_free_or_private_use_art271_4_5_covered_by_art271_5_a_sponsorship_protocol_or_patronage" []] else []) ++
      (if freeSvcOpt.isNone then [.inputFact "f_track_deemed_paid_free_or_private_use_art271_4_5_is_free_service_not_asset_use" []] else []) ++
      (if scopeOpt.isNone then [.inputFact "f_track_deemed_paid_free_or_private_use_art271_4_5_taxable_person_and_business_asset_if_used" []] else []) ++
      (match freeSvcOpt with
       | some true =>
           if exc5bcOpt.isNone then [.inputFact "f_track_deemed_paid_free_or_private_use_art271_4_5_covered_by_art271_5_b_c_promo_or_warranty_free_service_only" []] else []
       | some false =>
           (if capOpt.isNone then [.inputFact "f_track_deemed_paid_free_or_private_use_art271_4_5_is_capital_good" []] else []) ++
           (if dedOpt.isNone then [.inputFact "f_track_deemed_paid_free_or_private_use_art271_4_5_vat_deducted_totally_or_partially" []] else []) ++
           (if cap50Opt.isNone then [.inputFact "f_track_deemed_paid_free_or_private_use_art271_4_5_subject_to_art298_fifty_pct_cap" []] else [])
       | none => [])
  | .shareholderOrBusinessTransferArt271_6 xferOpt shOpt =>
      if xferOpt.isNone then [.inputFact "f_track_shareholder_or_business_transfer_art271_6_qualifies_as_art270_7_business_transfer_succession" []]
      else if xferOpt == some false && shOpt.isNone then
        [.inputFact "f_track_shareholder_or_business_transfer_art271_6_distributed_free_to_shareholders_with_prior_deduction_art270_5" []]
      else []

/-- Evaluates Art. 271(1)-(6): non-goods residual service rule (271(1)), taxable-person own-name
    commissionaire fiction (271(2)), five named service categories (271(3)(a)-(e)), deemed-paid
    private asset use and free services with capital-good, Art. 298 50%-cap, Art. 271(5)(a)
    sponsorship/protocol/patronage (asset use or free service) vs Art. 271(5)(b)-(c) promo/warranty
    (free service only), and Art. 270(5)/(7) alignment (271(6)). -/
def evalArt271SupplyOfServicesClassification (f : Art271Facts) :
    Verdict Art271Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, art271MissingFacts f.track⟩
  | .generalAndNamedServiceArt271_1_3 isGoodsOpt cat =>
      match isGoodsOpt, cat with
      | some true, .unknown => .value ⟨.supplyOfGoodsArt270NotServiceArt271_1, []⟩
      | some true, _ => .blocked (.conflict 271001 271001)
      | some false, .unknown => .value ⟨.needsEvidence, art271MissingFacts f.track⟩
      | some false, .privateCopyCompensationHg8_12 => .value ⟨.privateCopyLevyOutsideServicesHg8_12, []⟩
      | some false, _ => .value ⟨.supplyOfServicesUnderArt271_1_3, []⟩
      | none, _ => .value ⟨.needsEvidence, art271MissingFacts f.track⟩
  | .undisclosedCommissionaireArt271_2 taxOpt ownOpt takesOpt =>
      match taxOpt, ownOpt, takesOpt with
      | some true, some true, some true =>
          .value ⟨.commissionaireDeemedReceivedAndSuppliedOwnNameArt271_2, []⟩
      | some false, _, _ | _, some false, _ | _, _, some false =>
          .value ⟨.notOwnNameCommissionaireArt271_2, []⟩
      | _, _, _ => .value ⟨.needsEvidence, art271MissingFacts f.track⟩
  | .deemedPaidFreeOrPrivateUseArt271_4_5 capOpt dedOpt cap50Opt nonBizOpt exc5aOpt exc5bcOpt freeSvcOpt scopeOpt =>
      if freeSvcOpt == some false && exc5bcOpt == some true then
        .blocked (.conflict 271003 271003)
      else if scopeOpt == some false then
        .value ⟨.outsideTaxablePersonOrBusinessAssetsArt271_4, []⟩
      else if nonBizOpt == some false || exc5aOpt == some true ||
          (freeSvcOpt == some false && (capOpt == some true || dedOpt == some false || cap50Opt == some true)) then
        .value ⟨.excludedFromDeemedPaidByArt271_5OrCapitalOrArt298OrBusinessUse, []⟩
      else
        match freeSvcOpt with
        | some true =>
            if exc5bcOpt == some true then
              .value ⟨.excludedFromDeemedPaidByArt271_5OrCapitalOrArt298OrBusinessUse, []⟩
            else
              match scopeOpt, nonBizOpt, exc5aOpt, exc5bcOpt with
              | some true, some true, some false, some false =>
                  .value ⟨.deemedSupplyOfServicesForConsiderationArt271_4, []⟩
              | _, _, _, _ => .value ⟨.needsEvidence, art271MissingFacts f.track⟩
        | some false =>
            match scopeOpt, nonBizOpt, exc5aOpt, capOpt, dedOpt, cap50Opt with
            | some true, some true, some false, some false, some true, some false =>
                .value ⟨.deemedSupplyOfServicesForConsiderationArt271_4, []⟩
            | _, _, _, _, _, _ => .value ⟨.needsEvidence, art271MissingFacts f.track⟩
        | none => .value ⟨.needsEvidence, art271MissingFacts f.track⟩
  | .shareholderOrBusinessTransferArt271_6 xferOpt shOpt =>
      if xferOpt == some true && shOpt == some true then
        .blocked (.conflict 271002 271002)
      else if xferOpt == some true then
        .value ⟨.businessTransferSuccessionNotSupplyArt271_6_270_7, []⟩
      else
        match xferOpt, shOpt with
        | some false, some true => .value ⟨.deemedPaidShareholderDistributionArt271_6_270_5, []⟩
        | some false, some false => .value ⟨.ordinarySupplyOutsideArt271_6SpecialRules, []⟩
        | _, _ => .value ⟨.needsEvidence, art271MissingFacts f.track⟩

/-!
## 2. Article 273(1)-(4) — Intra-Community Acquisitions, Deemed ICAs (Own Business / NATO / EU CSDP) & Non-Taxable Legal Person Import Refund
Note: `Art. 273(5)` (MF simplification order delegation) stays honestly unimplemented.
-/

inductive Art273Track where
  | standardIcaArt273_1
      (isTangibleMovableGoods : Option Bool)
      (obtainsRightToDisposeAsOwner : Option Bool)
      (transportArrangedBySupplierBuyerOrBehalf : Option Bool)
      (differentMemberStatesToBuyerDestination : Option Bool)
  | ownBusinessMovementArt273_2_a
      (taxablePersonUsesInRoForEconomicActivity : Option Bool)
      (reverseMovementWouldBeArt270_10_11Transfer : Option Bool)
      (ownGoodsMovedFromAcquisitionOrProductionMs : Option Bool)
      (exciseDistanceSaleExcludedHg10_6 : Option Bool)
  | roArmedForcesNatoArt273_2_b
      (acquiredInOtherNatoMemberState : Option Bool)
      (originGeneralTaxationNotApplied : Option Bool)
      (importExemptUnderArt293_1_h : Option Bool)
      (sentToRomaniaAfterArmedForcesUseHg10_3 : Option Bool)
  | roArmedForcesEuCsdpArt273_2_c
      (euCsdpDefenceActionUse : Option Bool)
      (originGeneralTaxationNotApplied : Option Bool)
      (importExemptUnderArt293_1_g_1 : Option Bool)
      (acquiredInAnotherEuMs : Option Bool)
  | deemedPaidDomesticEquivalenceArt273_3
      (domesticSupplyInRoWouldBeForConsideration : Option Bool)
      (underlyingIcaEstablished : Option Bool)
  | nonTaxableLegalPersonImportAndRefundArt273_4
      (importerIsNonTaxableLegalPerson : Option Bool)
      (importedInRoAndDispatchedToOtherMs : Option Bool)
      (provesIcaTaxedInDestinationMs : Option Bool)
      (importedOutsideRoAndSentToDifferentMs : Option Bool)
      (importVatPaid : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art273Facts where
  track : Art273Track
  deriving Repr, DecidableEq

inductive Art273OutcomeStatus where
  | qualifiesAsStandardIcaArt273_1
  | qualifiesAsDeemedPaidIcaArt273_2_3
  | deemedIcaAndEligibleForRoImportVatRefundArt273_4
  | deemedIcaNoRefundYetPendingDestinationTaxProofArt273_4
  | deemedIcaNoPaidImportVatArt273_4
  | deemedIcaForeignImportRefundRouteHg10_5
  | deemedIcaPendingRefundEvidenceArt273_4
  | icaNoDeemedConsiderationUnderArt273_3
  | excludedExciseDistanceSaleHg10_6
  | notAnIcaArt273
  | needsEvidence
  deriving Repr, DecidableEq

structure Art273Result where
  outcomeStatus : Art273OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art273MissingFacts (track : Art273Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .standardIcaArt273_1 tangOpt ownOpt trOpt crossOpt =>
      (if tangOpt.isNone then [.inputFact "f_track_standard_ica_art273_1_is_tangible_movable_goods" []] else []) ++
      (if ownOpt.isNone then [.inputFact "f_track_standard_ica_art273_1_obtains_right_to_dispose_as_owner" []] else []) ++
      (if trOpt.isNone then [.inputFact "f_track_standard_ica_art273_1_transport_arranged_by_supplier_buyer_or_behalf" []] else []) ++
      (if crossOpt.isNone then [.inputFact "f_track_standard_ica_art273_1_different_member_states_to_buyer_destination" []] else [])
  | .ownBusinessMovementArt273_2_a useOpt revOpt ownOpt distanceOpt =>
      (if useOpt.isNone then [.inputFact "f_track_own_business_movement_art273_2_a_taxable_person_uses_in_ro_for_economic_activity" []] else []) ++
      (if ownOpt.isNone then [.inputFact "f_track_own_business_movement_art273_2_a_own_goods_moved_from_acquisition_or_production_ms" []] else []) ++
      (if distanceOpt.isNone then [.inputFact "f_track_own_business_movement_art273_2_a_excise_distance_sale_excluded_hg10_6" []] else []) ++
      (if revOpt.isNone then [.inputFact "f_track_own_business_movement_art273_2_a_reverse_movement_would_be_art270_10_11_transfer" []] else [])
  | .roArmedForcesNatoArt273_2_b acqOpt noOrigOpt exOpt sentOpt =>
      (if acqOpt.isNone then [.inputFact "f_track_ro_armed_forces_nato_art273_2_b_acquired_in_other_nato_member_state" []] else []) ++
      (if noOrigOpt.isNone then [.inputFact "f_track_ro_armed_forces_nato_art273_2_b_origin_general_taxation_not_applied" []] else []) ++
      (if exOpt.isNone then [.inputFact "f_track_ro_armed_forces_nato_art273_2_b_import_exempt_under_art293_1_h" []] else []) ++
      (if sentOpt.isNone then [.inputFact "f_track_ro_armed_forces_nato_art273_2_b_sent_to_romania_after_armed_forces_use_hg10_3" []] else [])
  | .roArmedForcesEuCsdpArt273_2_c csdpOpt noOrigOpt exOpt acqOpt =>
      (if csdpOpt.isNone then [.inputFact "f_track_ro_armed_forces_eu_csdp_art273_2_c_eu_csdp_defence_action_use" []] else []) ++
      (if noOrigOpt.isNone then [.inputFact "f_track_ro_armed_forces_eu_csdp_art273_2_c_origin_general_taxation_not_applied" []] else []) ++
      (if exOpt.isNone then [.inputFact "f_track_ro_armed_forces_eu_csdp_art273_2_c_import_exempt_under_art293_1_g_1" []] else []) ++
      (if acqOpt.isNone then [.inputFact "f_track_ro_armed_forces_eu_csdp_art273_2_c_acquired_in_another_eu_ms" []] else [])
  | .deemedPaidDomesticEquivalenceArt273_3 domOpt icaOpt =>
      (if icaOpt.isNone then [.inputFact "f_track_deemed_paid_domestic_equivalence_art273_3_underlying_ica_established" []] else []) ++
      (if icaOpt == some true && domOpt.isNone then [.inputFact "f_track_deemed_paid_domestic_equivalence_art273_3_domestic_supply_in_ro_would_be_for_consideration" []] else [])
  | .nonTaxableLegalPersonImportAndRefundArt273_4 ntOpt roOpt proofOpt foreignOpt paidOpt =>
      (if ntOpt.isNone then [.inputFact "f_track_non_taxable_legal_person_import_and_refund_art273_4_importer_is_non_taxable_legal_person" []] else []) ++
      (if foreignOpt != some true && roOpt.isNone then [.inputFact "f_track_non_taxable_legal_person_import_and_refund_art273_4_imported_in_ro_and_dispatched_to_other_ms" []] else []) ++
      (if roOpt == some false && foreignOpt.isNone then [.inputFact "f_track_non_taxable_legal_person_import_and_refund_art273_4_imported_outside_ro_and_sent_to_different_ms" []] else []) ++
      (if ntOpt == some true && (roOpt == some true || foreignOpt == some true) then
         (if paidOpt.isNone then [.inputFact "f_track_non_taxable_legal_person_import_and_refund_art273_4_import_vat_paid" []] else []) ++
         (if proofOpt.isNone then [.inputFact "f_track_non_taxable_legal_person_import_and_refund_art273_4_proves_ica_taxed_in_destination_ms" []] else [])
       else [])

/-- Evaluates Art. 273(1)-(4): standard ICA (tangible movable goods, ownership disposal right,
    transport arrangement, cross-border arrival), separate deemed-ICA tracks for own-business
    movements (273(2)(a)), NATO armed forces (273(2)(b)), EU CSDP armed forces (273(2)(c)),
    domestic consideration equivalence (273(3)), and non-taxable legal person import + refund (273(4)). -/
def evalArt273IcaAndImportRefund (f : Art273Facts) :
    Verdict Art273Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, art273MissingFacts f.track⟩
  | .standardIcaArt273_1 tangOpt ownOpt trOpt crossOpt =>
      match tangOpt, ownOpt, trOpt, crossOpt with
      | some true, some true, some true, some true => .value ⟨.qualifiesAsStandardIcaArt273_1, []⟩
      | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false =>
          .value ⟨.notAnIcaArt273, []⟩
      | _, _, _, _ => .value ⟨.needsEvidence, art273MissingFacts f.track⟩
  | .ownBusinessMovementArt273_2_a useOpt revOpt ownOpt distanceOpt =>
      if distanceOpt == some true then .value ⟨.excludedExciseDistanceSaleHg10_6, []⟩
      else if [useOpt, revOpt, ownOpt].contains (some false) then .value ⟨.notAnIcaArt273, []⟩
      else if [useOpt, revOpt, ownOpt].all (· == some true) && distanceOpt == some false then
        .value ⟨.qualifiesAsDeemedPaidIcaArt273_2_3, []⟩
      else .value ⟨.needsEvidence, art273MissingFacts f.track⟩
  | .roArmedForcesNatoArt273_2_b qualifyingUse noOrigOpt exOpt movement
  | .roArmedForcesEuCsdpArt273_2_c qualifyingUse noOrigOpt exOpt movement =>
      match qualifyingUse, noOrigOpt, exOpt, movement with
      | some true, some true, some false, some true => .value ⟨.qualifiesAsDeemedPaidIcaArt273_2_3, []⟩
      | some false, _, _, _ | _, some false, _, _ | _, _, some true, _ | _, _, _, some false =>
          .value ⟨.notAnIcaArt273, []⟩
      | _, _, _, _ => .value ⟨.needsEvidence, art273MissingFacts f.track⟩
  | .deemedPaidDomesticEquivalenceArt273_3 domOpt icaOpt =>
      -- Paragraph (3) deals with consideration, not the existence of the acquisition.
      match icaOpt, domOpt with
      | some false, _ => .value ⟨.notAnIcaArt273, []⟩
      | some true, some true => .value ⟨.qualifiesAsDeemedPaidIcaArt273_2_3, []⟩
      | some true, some false => .value ⟨.icaNoDeemedConsiderationUnderArt273_3, []⟩
      | _, _ => .value ⟨.needsEvidence, art273MissingFacts f.track⟩
  | .nonTaxableLegalPersonImportAndRefundArt273_4 ntOpt roOpt proofOpt foreignOpt paidOpt =>
      -- HG 10(5): the acquisition follows the movement. Repayment belongs to the import state.
      if roOpt == some true && foreignOpt == some true then .blocked (.conflict 273004 273004)
      else if ntOpt == some false || (roOpt == some false && foreignOpt == some false) then
        .value ⟨.notAnIcaArt273, []⟩
      else if ntOpt != some true || (roOpt != some true && foreignOpt != some true) then
        .value ⟨.needsEvidence, art273MissingFacts f.track⟩
      else if paidOpt == some false then .value ⟨.deemedIcaNoPaidImportVatArt273_4, []⟩
      else if proofOpt == some false then .value ⟨.deemedIcaNoRefundYetPendingDestinationTaxProofArt273_4, []⟩
      else if paidOpt.isNone || proofOpt.isNone then .value ⟨.deemedIcaPendingRefundEvidenceArt273_4, art273MissingFacts f.track⟩
      else if foreignOpt == some true then .value ⟨.deemedIcaForeignImportRefundRouteHg10_5, []⟩
      else .value ⟨.deemedIcaAndEligibleForRoImportVatRefundArt273_4, []⟩

/-!
## 3. Article 274^1(1)-(6) — Single-Purpose & Multi-Purpose Vouchers (SPV/MPV), Taxable-Person Checks & Redemption Date
-/

inductive Art274_1Track where
  | classifyVoucherArt274_1_1
      (obligesAcceptanceAsConsideration : Option Bool)
      (indicatesGoodsServicesOrPotentialSuppliers : Option Bool)
      (placeOfSupplyKnownAtIssuance : Option Bool)
      (vatDueKnownAtIssuance : Option Bool)
      (discountOnlyWithoutRightToSupplyHg10_1_2 : Option Bool)
  | spvTransferOrIntermediaryArt274_1_2_4
      (transferorIsTaxablePerson : Option Bool)
      (actingInOwnName : Option Bool)
      (principalIsTaxablePerson : Option Bool)
  | spvRedemptionArt274_1_2_3
      (supplierDiffersFromOwnNameTaxableIssuer : Option Bool)
      (redemptionDate : Option Day)
      (totalPriceBani : Option Nat)
      (voucherFaceValueBani : Option Nat)
      (amountActuallyRedeemedBani : Option Nat)
  | mpvTransferOrRedemptionArt274_1_5_6
      (isActualHandoverRedemption : Option Bool)
      (differentTaxableDistributorIdentifiableService : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art274_1Facts where
  track : Art274_1Track
  deriving Repr, DecidableEq

inductive Art274_1OutcomeStatus where
  | singlePurposeVoucherSpvArt274_1_1_b
  | multiPurposeVoucherMpvArt274_1_1_c
  | notAVoucherArt274_1_1_a
  | spvOwnNameTransferDeemedSupplyByTransferorArt274_1_2
  | spvDisclosedIntermediarySupplyAttributedToPrincipalArt274_1_4
  | spvNotTaxablePersonOutsideArt274_1_2_4
  | spvRedemptionDeemedSupplyToIssuerOnRedemptionDateArt274_1_3
  | spvRedemptionDeemedSupplyToIssuerFullyCoveredArt274_1_3
  | spvRedemptionDeemedSupplyToIssuerWithUnredeemedBalanceArt274_1_3
  | spvRedemptionSameIssuerOnlyUncoveredBalanceTaxableArt274_1_2
  | spvRedemptionSameIssuerFullyCoveredNoExtraVatArt274_1_2
  | spvRedemptionSameIssuerFullyCoveredWithUnredeemedBalanceArt274_1_2
  | mpvRedemptionInVatScopeArt268Art274_1_5
  | mpvRedemptionInVatScopePlusIdentifiableServiceTaxableArt274_1_5_6
  | mpvPriorTransferOutsideVatScopeIdentifiableServiceTaxableArt274_1_5_6
  | mpvPriorTransferOutsideVatScopeNoIdentifiableServiceArt274_1_5
  | needsEvidence
  deriving Repr, DecidableEq

structure Art274_1Result where
  outcomeStatus : Art274_1OutcomeStatus
  uncoveredTaxableBalanceBani : Option Nat
  deemedSupplyToIssuerDate : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art274s1MissingFacts (track : Art274_1Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .classifyVoucherArt274_1_1 accOpt indOpt placeOpt vatOpt discountOpt =>
      let base :=
        (if accOpt.isNone then [.inputFact "f_track_classify_voucher_art274_1_1_obliges_acceptance_as_consideration" []] else []) ++
        (if indOpt.isNone then [.inputFact "f_track_classify_voucher_art274_1_1_indicates_goods_services_or_potential_suppliers" []] else [])
      if accOpt == some true && indOpt == some true then
        if discountOpt.isNone then
          [.inputFact "f_track_classify_voucher_art274_1_1_discount_only_without_right_to_supply_hg10_1_2" []]
        else
          (if placeOpt.isNone then [.inputFact "f_track_classify_voucher_art274_1_1_place_of_supply_known_at_issuance" []] else []) ++
          (if vatOpt.isNone then [.inputFact "f_track_classify_voucher_art274_1_1_vat_due_known_at_issuance" []] else [])
      else base
  | .spvTransferOrIntermediaryArt274_1_2_4 taxOpt ownOpt princOpt =>
      if taxOpt.isNone then [.inputFact "f_track_spv_transfer_or_intermediary_art274_1_2_4_transferor_is_taxable_person" []]
      else if taxOpt == some true then
        if ownOpt.isNone then [.inputFact "f_track_spv_transfer_or_intermediary_art274_1_2_4_acting_in_own_name" []]
        else if ownOpt == some false && princOpt.isNone then
          [.inputFact "f_track_spv_transfer_or_intermediary_art274_1_2_4_principal_is_taxable_person" []]
        else []
      else []
  | .spvRedemptionArt274_1_2_3 diffOpt rDayOpt priceOpt faceOpt usedOpt =>
      (if diffOpt.isNone then [.inputFact "f_track_spv_redemption_art274_1_2_3_supplier_differs_from_own_name_taxable_issuer" []] else []) ++
      (if priceOpt.isNone then [.inputFact "f_track_spv_redemption_art274_1_2_3_total_price_lei" []] else []) ++
      (if faceOpt.isNone then [.inputFact "f_track_spv_redemption_art274_1_2_3_voucher_face_value_lei" []] else []) ++
      (if usedOpt.isNone then [.inputFact "f_track_spv_redemption_art274_1_2_3_amount_actually_redeemed_lei" []] else []) ++
      (if diffOpt == some true && rDayOpt.isNone then [.inputFact "f_track_spv_redemption_art274_1_2_3_redemption_date" []] else [])
  | .mpvTransferOrRedemptionArt274_1_5_6 redOpt svcOpt =>
      if redOpt.isNone then [.inputFact "f_track_mpv_transfer_or_redemption_art274_1_5_6_is_actual_handover_redemption" []]
      else if svcOpt.isNone then [.inputFact "f_track_mpv_transfer_or_redemption_art274_1_5_6_different_taxable_distributor_identifiable_service" []]
      else []

/-- Evaluates Art. 274^1(1)-(6): SPV/MPV classification, taxable-person verification on SPV own-name
    and intermediary transfers, SPV redemption uncovered/covered/unredeemed balances and supplier-to-issuer
    deemed supply on the redemption date, and MPV Art. 268 scope + identifiable distributor services. -/
def evalArt274s1VouchersSpvMpvAndIntermediaries (f : Art274_1Facts) :
    Verdict Art274_1Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, art274s1MissingFacts f.track⟩
  | .classifyVoucherArt274_1_1 accOpt indOpt placeOpt vatOpt discountOpt =>
      if accOpt == some false || indOpt == some false || discountOpt == some true then
        .value ⟨.notAVoucherArt274_1_1_a, none, none, []⟩
      else if discountOpt.isNone then .value ⟨.needsEvidence, none, none, art274s1MissingFacts f.track⟩
      else
        match accOpt, indOpt, placeOpt, vatOpt with
        | some true, some true, some true, some true =>
            .value ⟨.singlePurposeVoucherSpvArt274_1_1_b, none, none, []⟩
        | some true, some true, some false, _ | some true, some true, _, some false =>
            .value ⟨.multiPurposeVoucherMpvArt274_1_1_c, none, none, []⟩
        | _, _, _, _ => .value ⟨.needsEvidence, none, none, art274s1MissingFacts f.track⟩
  | .spvTransferOrIntermediaryArt274_1_2_4 taxOpt ownOpt princOpt =>
      if ownOpt == some true && princOpt == some false then
        .blocked (.conflict 274101 274101)
      else if taxOpt == some false then
        .value ⟨.spvNotTaxablePersonOutsideArt274_1_2_4, none, none, []⟩
      else
        match taxOpt, ownOpt with
        | some true, some true =>
            .value ⟨.spvOwnNameTransferDeemedSupplyByTransferorArt274_1_2, none, none, []⟩
        | some true, some false =>
            match princOpt with
            | some true =>
                .value ⟨.spvDisclosedIntermediarySupplyAttributedToPrincipalArt274_1_4, none, none, []⟩
            | some false =>
                .value ⟨.spvNotTaxablePersonOutsideArt274_1_2_4, none, none, []⟩
            | none => .value ⟨.needsEvidence, none, none, art274s1MissingFacts f.track⟩
        | _, _ => .value ⟨.needsEvidence, none, none, art274s1MissingFacts f.track⟩
  | .spvRedemptionArt274_1_2_3 diffOpt rDayOpt priceOpt faceOpt usedOpt =>
      if priceOpt == some 0 || faceOpt == some 0 || usedOpt == some 0 ||
          usedOpt.any (fun used => priceOpt.any (· < used) || faceOpt.any (· < used)) then
        .blocked (.conflict 274102 274102)
      else
        match diffOpt, priceOpt, faceOpt, usedOpt with
        | some different, some price, some face, some used =>
            if different && rDayOpt.isNone then
              .value ⟨.needsEvidence, if price > used then some (price - used) else none, none, art274s1MissingFacts f.track⟩
            else
              let status : Art274_1OutcomeStatus :=
                if different then
                  if price > used then .spvRedemptionDeemedSupplyToIssuerOnRedemptionDateArt274_1_3
                  else if used == face then .spvRedemptionDeemedSupplyToIssuerFullyCoveredArt274_1_3
                  else .spvRedemptionDeemedSupplyToIssuerWithUnredeemedBalanceArt274_1_3
                else
                  if price > used then .spvRedemptionSameIssuerOnlyUncoveredBalanceTaxableArt274_1_2
                  else if used == face then .spvRedemptionSameIssuerFullyCoveredNoExtraVatArt274_1_2
                  else .spvRedemptionSameIssuerFullyCoveredWithUnredeemedBalanceArt274_1_2
              .value ⟨status, if price > used then some (price - used) else none,
                      if different then rDayOpt else none, []⟩
        | _, _, _, _ => .value ⟨.needsEvidence, none, none, art274s1MissingFacts f.track⟩
  | .mpvTransferOrRedemptionArt274_1_5_6 redOpt svcOpt =>
      match redOpt, svcOpt with
      | some true, some true =>
          .value ⟨.mpvRedemptionInVatScopePlusIdentifiableServiceTaxableArt274_1_5_6, none, none, []⟩
      | some true, some false =>
          .value ⟨.mpvRedemptionInVatScopeArt268Art274_1_5, none, none, []⟩
      | some false, some true =>
          .value ⟨.mpvPriorTransferOutsideVatScopeIdentifiableServiceTaxableArt274_1_5_6, none, none, []⟩
      | some false, some false =>
          .value ⟨.mpvPriorTransferOutsideVatScopeNoIdentifiableServiceArt274_1_5, none, none, []⟩
      | _, _ => .value ⟨.needsEvidence, none, none, art274s1MissingFacts f.track⟩

/-!
## 4. Articles 275(1),(6),(9)-(12), 276(3),(5) & 277(2)-(3) — Goods Place, Chain/Platform Allocation, ICA Safety-Net Reduction/Triangulation & Import Suspensive Regimes
Preserves all 8 protected supported rows `275(2)-(5), 276(1)-(2),(4), 277(1)` untouched.
-/

inductive Art275GoodsScenario where
  | dispatchedInsideEuArt275_1_a
  | dispatchedFromOutsideEuByImporterArt275_1_a
  | installationOrAssemblyBySupplierArt275_1_b
  | stationaryNoTransportArt275_1_c
  | onboardEuPassengerLegNoNonEuStopArt275_1_d
  | networkEnergyToTaxableDealerArt275_1_e
  | networkEnergyEndUserConsumedArt275_1_f
  | networkEnergyEndUserUnconsumedPortionFallbackArt275_1_f
  | unknown
  deriving Repr, DecidableEq

inductive Art275To277Track where
  | goodsPlaceArt275_1
      (scenario : Art275GoodsScenario)
      (buyerOptedToImportForInstallationHg82_1_b : Option Bool)
  | chainAndPlatformAllocationArt275_6_9_10_11_12
      (isDeemedPlatformSupplierArt270_15_16 : Option Bool)
      (isSuccessiveChainDirectCrossBorderTransport : Option Bool)
      (operatorIsNonFirstSupplierArrangingTransportArt275_11 : Option Bool)
      (intermediaryCommunicatedDepartureMsVatIdArt275_10 : Option Bool)
  | icaSafetyNetReductionAndTriangulationArt276_3_5
      (isRoArt316TriangularResellerWithExemptArrivalProofArt276_5 : Option Bool)
      (doubleTaxedInArrivalMsAndRoArt276_3 : Option Bool)
      (roIcaTaxableBaseBani : Option Nat)
      (arrivalMsTaxedBaseBani : Option Nat)
  | importSuspensiveRegimeArt277_2_3
      (isArt274_aNonFreeCirculationInArt295Regime : Option Bool)
      (isArt274_bFreeCirculationInArt295OrInternalTransit : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art275To277Facts where
  track : Art275To277Track
  deriving Repr, DecidableEq

inductive Art275To277OutcomeStatus where
  | placeAtDispatchStartArt275_1_a
  | placeInMemberStateOfImportArt275_1_a
  | placeWhereInstallationOrAssemblyOccursArt275_1_b
  | buyerImporterExcludesInstallationPlaceHg11_2
  | placeWhereGoodsPutAtDisposalArt275_1_c
  | placeAtEuPassengerDeparturePointArt275_1_d
  | placeAtTaxableDealerSeatFixedEstOrDomicileArt275_1_e
  | placeOfEffectiveConsumptionArt275_1_f
  | unconsumedPortionAtBuyerSeatFixedEstOrDomicileArt275_1_f
  | transportAttributedToSupplyMadeByPlatformArt275_6_12
  | transportAttributedToSupplyToIntermediaryArt275_9
  | transportAttributedToSupplyByIntermediaryDepartureVatIdArt275_10
  | outsideChainRuleNotIntermediaryOrNotDirectCrossBorderArt275_9_11
  | triangularSimplificationDisappliesArt276_2SafetyNetArt276_5
  | roTaxableBaseReducedProportionallyArt276_3
  | noArt276_3ReductionApplicable
  | importPlaceWhereSuspensiveRegimeOrInternalTransitEndsArt277_2_3
  | generalImportPlaceAtEuEntryMemberStateArt277_1
  | needsEvidence
  deriving Repr, DecidableEq

structure Art275To277Result where
  outcomeStatus : Art275To277OutcomeStatus
  reducedRoTaxableBaseBani : Option Nat
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art275To277MissingFacts (track : Art275To277Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .goodsPlaceArt275_1 sc buyerImport =>
      if sc == .installationOrAssemblyBySupplierArt275_1_b then
        if buyerImport.isNone then [.inputFact "f_track_goods_place_art275_1_buyer_opted_to_import_for_installation_hg82_1_b" []] else []
      else if sc == .unknown then [.inputFact "f_track_goods_place_art275_1_scenario" []]
      else []
  | .chainAndPlatformAllocationArt275_6_9_10_11_12 platOpt chainOpt interOpt depVatOpt =>
      if platOpt.isNone then [.inputFact "f_track_chain_and_platform_allocation_art275_6_9_10_11_12_is_deemed_platform_supplier_art270_15_16" []]
      else if platOpt == some false then
        (if chainOpt.isNone then [.inputFact "f_track_chain_and_platform_allocation_art275_6_9_10_11_12_is_successive_chain_direct_cross_border_transport" []] else []) ++
        (if interOpt.isNone then [.inputFact "f_track_chain_and_platform_allocation_art275_6_9_10_11_12_operator_is_non_first_supplier_arranging_transport_art275_11" []] else []) ++
        (if chainOpt == some true && interOpt == some true && depVatOpt.isNone then
           [.inputFact "f_track_chain_and_platform_allocation_art275_6_9_10_11_12_intermediary_communicated_departure_ms_vat_id_art275_10" []]
         else [])
      else []
  | .icaSafetyNetReductionAndTriangulationArt276_3_5 triOpt dblOpt roBaseOpt arrBaseOpt =>
      if triOpt.isNone then [.inputFact "f_track_ica_safety_net_reduction_and_triangulation_art276_3_5_is_ro_art316_triangular_reseller_with_exempt_arrival_proof_art276_5" []]
      else if triOpt == some false then
        if dblOpt.isNone then [.inputFact "f_track_ica_safety_net_reduction_and_triangulation_art276_3_5_double_taxed_in_arrival_ms_and_ro_art276_3" []]
        else if dblOpt == some true then
          (if roBaseOpt.isNone then [.inputFact "f_track_ica_safety_net_reduction_and_triangulation_art276_3_5_ro_ica_taxable_base_lei" []] else []) ++
          (if arrBaseOpt.isNone then [.inputFact "f_track_ica_safety_net_reduction_and_triangulation_art276_3_5_arrival_ms_taxed_base_lei" []] else [])
        else []
      else []
  | .importSuspensiveRegimeArt277_2_3 nonFreeOpt freeOpt =>
      (if nonFreeOpt.isNone then [.inputFact "f_track_import_suspensive_regime_art277_2_3_is_art274_a_non_free_circulation_in_art295_regime" []] else []) ++
      (if freeOpt.isNone then [.inputFact "f_track_import_suspensive_regime_art277_2_3_is_art274_b_free_circulation_in_art295_or_internal_transit" []] else [])

/-- Evaluates Art. 275(1) (incl. extra-EU import override, onboard EU leg, network energy dealer &
    unconsumed fallback), Art. 275(6),(9)-(12) (platform supply-made-by override, intermediary
    definition, default vs departure-MS VAT ID leg), Art. 276(3),(5) (safety-net base reduction &
    triangulation), and Art. 277(2)-(3) (non-free-circulation and free-circulation suspensive/internal-transit import place). -/
def evalArt275To277GoodsChainIcaAndImportPlace (f : Art275To277Facts) :
    Verdict Art275To277Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, art275To277MissingFacts f.track⟩
  | .goodsPlaceArt275_1 sc buyerImport =>
      if buyerImport == some true && sc != .unknown && sc != .installationOrAssemblyBySupplierArt275_1_b then
        .blocked (.conflict 275001 275001)
      else match sc with
      | .unknown => .value ⟨.needsEvidence, none, art275To277MissingFacts f.track⟩
      | .dispatchedInsideEuArt275_1_a => .value ⟨.placeAtDispatchStartArt275_1_a, none, []⟩
      | .dispatchedFromOutsideEuByImporterArt275_1_a => .value ⟨.placeInMemberStateOfImportArt275_1_a, none, []⟩
      | .installationOrAssemblyBySupplierArt275_1_b =>
          match buyerImport with
          | none => .value ⟨.needsEvidence, none, art275To277MissingFacts f.track⟩
          | some true => .value ⟨.buyerImporterExcludesInstallationPlaceHg11_2, none, []⟩
          | some false => .value ⟨.placeWhereInstallationOrAssemblyOccursArt275_1_b, none, []⟩
      | .stationaryNoTransportArt275_1_c => .value ⟨.placeWhereGoodsPutAtDisposalArt275_1_c, none, []⟩
      | .onboardEuPassengerLegNoNonEuStopArt275_1_d => .value ⟨.placeAtEuPassengerDeparturePointArt275_1_d, none, []⟩
      | .networkEnergyToTaxableDealerArt275_1_e => .value ⟨.placeAtTaxableDealerSeatFixedEstOrDomicileArt275_1_e, none, []⟩
      | .networkEnergyEndUserConsumedArt275_1_f => .value ⟨.placeOfEffectiveConsumptionArt275_1_f, none, []⟩
      | .networkEnergyEndUserUnconsumedPortionFallbackArt275_1_f =>
          .value ⟨.unconsumedPortionAtBuyerSeatFixedEstOrDomicileArt275_1_f, none, []⟩
  | .chainAndPlatformAllocationArt275_6_9_10_11_12 platOpt chainOpt interOpt depVatOpt =>
      if platOpt == some true then
        .value ⟨.transportAttributedToSupplyMadeByPlatformArt275_6_12, none, []⟩
      else
        match platOpt, chainOpt, interOpt with
        | some false, some false, _ | some false, _, some false =>
            .value ⟨.outsideChainRuleNotIntermediaryOrNotDirectCrossBorderArt275_9_11, none, []⟩
        | some false, some true, some true =>
            match depVatOpt with
            | some true => .value ⟨.transportAttributedToSupplyByIntermediaryDepartureVatIdArt275_10, none, []⟩
            | some false => .value ⟨.transportAttributedToSupplyToIntermediaryArt275_9, none, []⟩
            | none => .value ⟨.needsEvidence, none, art275To277MissingFacts f.track⟩
        | _, _, _ => .value ⟨.needsEvidence, none, art275To277MissingFacts f.track⟩
  | .icaSafetyNetReductionAndTriangulationArt276_3_5 triOpt dblOpt roBaseOpt arrBaseOpt =>
      if triOpt == some true && (dblOpt == some true || arrBaseOpt.any (· > 0)) then
        .blocked (.conflict 276002 276002)
      else if dblOpt == some false && arrBaseOpt.any (· > 0) then
        -- The arrival amount is the proven overlap with the Romanian assessment.
        .blocked (.conflict 276003 276003)
      else match triOpt with
      | none => .value ⟨.needsEvidence, none, art275To277MissingFacts f.track⟩
      | some true =>
          .value ⟨.triangularSimplificationDisappliesArt276_2SafetyNetArt276_5, some 0, []⟩
      | some false =>
          match dblOpt with
          | none => .value ⟨.needsEvidence, none, art275To277MissingFacts f.track⟩
          | some false => .value ⟨.noArt276_3ReductionApplicable, roBaseOpt, []⟩
          | some true =>
              match roBaseOpt, arrBaseOpt with
              | some roB, some arrB =>
                  if arrB > roB then
                    .blocked (.conflict 276001 276001)
                  else if arrB == 0 then
                    .value ⟨.noArt276_3ReductionApplicable, some roB, []⟩
                  else
                    .value ⟨.roTaxableBaseReducedProportionallyArt276_3, some (roB - arrB), []⟩
              | _, _ => .value ⟨.needsEvidence, none, art275To277MissingFacts f.track⟩
  | .importSuspensiveRegimeArt277_2_3 nonFreeOpt freeOpt =>
      match nonFreeOpt, freeOpt with
      | some true, some true => .blocked (.conflict 277001 277001)
      | some true, some false | some false, some true =>
          .value ⟨.importPlaceWhereSuspensiveRegimeOrInternalTransitEndsArt277_2_3, none, []⟩
      | some false, some false =>
          .value ⟨.generalImportPlaceAtEuEntryMemberStateArt277_1, none, []⟩
      | _, _ => .value ⟨.needsEvidence, none, art275To277MissingFacts f.track⟩

/-!
## 5. Article 278(1)-(7) — Service Place of Supply: Establishment Hierarchy, Maritime Hire, B2C Freight/Intermediary/TBE/Virtual & Effective Use and Enjoyment
-/

inductive Art278EstablishmentLevel where
  | distinctFixedEstablishmentForService
  | mainSeatOfEconomicActivityOnly
  | noSeatOrFixedEstUsePermanentAddressOrHabitualResidence
  | unknown
  deriving Repr, DecidableEq

inductive Art278SpecificService where
  | immovablePropertyArt278_4_a
  | passengerTransportProportionalDistanceArt278_4_b
  | restaurantCateringNonOnboardArt278_4_c
  | restaurantCateringOnboardEuLegArt278_4_e
  | transportHireShortOrLongTermArt278_4_d_5_g
  | b2cDisclosedIntermediaryArt278_5_a
  | b2cNonIntraEuFreightProportionalDistanceArt278_5_b
  | b2cIntraEuFreightDepartureArt278_5_c
  | b2cAncillaryTransportOrMovableWorkValuationArt278_5_d
  | b2cNonEuIntangibleConsultingOrNetworkArt278_5_e
  | b2cPhysicalEventOrActivityArt278_5_f
  | b2cTbeServiceArt278_5_h
  | b2cVirtualEventArt278_5_i
  | unknown
  deriving Repr, DecidableEq

inductive Art278Track where
  | generalB2bOrB2cHierarchyArt278_1_2_3
      (recipientIsTaxableOrMixedOrVatRegisteredNonTaxableArt278_1 : Option Bool)
      (relevantPartyEstablishmentLevel : Art278EstablishmentLevel)
      (exclusivelyPrivateUseHg15_10 : Option Bool)
  | specificExceptionArt278_4_5
      (service : Art278SpecificService)
      (isMaritimeVessel : Option Bool)
      (hireDurationDays : Option Nat)
      (recipientIsNonTaxableB2c : Option Bool)
      (isPleasureBoatProvidedFromSupplierSeat : Option Bool)
  | effectiveUseAndEnjoymentAndB2bEventArt278_6_7
      (isRoAncillaryWorkOrFreightForNonEuTaxableUsedInRoArt278_6_a : Option Bool)
      (isB2bPhysicalEventAdmissionNotVirtualArt278_6_b : Option Bool)
      (isFreightOutsideEuBothEndsForRoTaxableArt278_7 : Option Bool)
      (euVatIdAndReceivingFixedEstablishmentCommunicatedHg22_3 : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art278Facts where
  track : Art278Track
  deriving Repr, DecidableEq

inductive Art278OutcomeStatus where
  | b2bPlaceAtRecipientFixedEstablishmentArt278_2
  | b2bPlaceAtRecipientMainSeatArt278_2
  | b2bPlaceAtRecipientDomicileOrResidenceArt278_2
  | b2cPlaceAtSupplierFixedEstablishmentArt278_3
  | b2cPlaceAtSupplierMainSeatArt278_3
  | b2cPlaceAtSupplierDomicileOrResidenceArt278_3
  | placeWhereImmovablePropertyLocatedArt278_4_a
  | placeWhereTransportOccursProportionalToDistanceArt278_4_b_5_b
  | placeWherePhysicallyPerformedArt278_4_c_5_d_5_f
  | placeAtEuPassengerOrIntraEuFreightDepartureArt278_4_e_5_c
  | shortTermHirePlaceWhereTransportPutAtDisposalArt278_4_d
  | b2bLongTermHireGeneralRuleArt278_2
  | longTermPleasureBoatPlaceOfDisposalFromSupplierSeatArt278_5_g
  | b2cLongTermHireOrNonEuIntangibleAtCustomerLocationArt278_5_e_g
  | b2cTbeAtCustomerLocationSubjectToArt278_1Art278_5_h
  | b2cVirtualEventAtCustomerLocationNoArt278_1ThresholdArt278_5_i
  | b2cIntermediaryPlaceOfMainTransactionArt278_5_a
  | effectiveUseInRomaniaForNonEuTaxableArt278_6_a
  | b2bPhysicalEventLocationArt278_6_b
  | outsideEuFreightForRoTaxableArt278_7
  | fallbackToGeneralArt278_2B2bRule
  | needsEvidence
  deriving Repr, DecidableEq

structure Art278Result where
  outcomeStatus : Art278OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art278MissingFacts (track : Art278Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .generalB2bOrB2cHierarchyArt278_1_2_3 taxableOpt lvl privateOpt =>
      let base :=
        if privateOpt != some true then
          (if taxableOpt.isNone then [.inputFact "f_track_general_b2b_or_b2c_hierarchy_art278_1_2_3_recipient_is_taxable_or_mixed_or_vat_registered_non_taxable_art278_1" []] else []) ++
          (if taxableOpt == some true && privateOpt.isNone then [.inputFact "f_track_general_b2b_or_b2c_hierarchy_art278_1_2_3_exclusively_private_use_hg15_10" []] else [])
        else []
      if base.isEmpty && lvl == .unknown then
        [.inputFact "f_track_general_b2b_or_b2c_hierarchy_art278_1_2_3_relevant_party_establishment_level" []]
      else base
  | .specificExceptionArt278_4_5 svc marOpt daysOpt b2cOpt pleasureOpt =>
      if svc == .transportHireShortOrLongTermArt278_4_d_5_g then
        match marOpt, daysOpt with
        | some isMar, some days =>
            let maxShort : Nat := if isMar then 90 else 30
            if days > maxShort then
              if b2cOpt.isNone then [.inputFact "f_track_specific_exception_art278_4_5_recipient_is_non_taxable_b2c" []]
              else if b2cOpt == some true && pleasureOpt.isNone then
                [.inputFact "f_track_specific_exception_art278_4_5_is_pleasure_boat_provided_from_supplier_seat" []]
              else []
            else []
        | _, _ =>
            (if marOpt.isNone then [.inputFact "f_track_specific_exception_art278_4_5_is_maritime_vessel" []] else []) ++
            (if daysOpt.isNone then [.inputFact "f_track_specific_exception_art278_4_5_hire_duration_days" []] else [])
      else if svc == .unknown then [.inputFact "f_track_specific_exception_art278_4_5_service" []]
      else []
  | .effectiveUseAndEnjoymentAndB2bEventArt278_6_7 roUseOpt evOpt nonEuFrOpt euFixedOpt =>
      (if roUseOpt.isNone then [.inputFact "f_track_effective_use_and_enjoyment_and_b2b_event_art278_6_7_is_ro_ancillary_work_or_freight_for_non_eu_taxable_used_in_ro_art278_6_a" []] else []) ++
      (if evOpt.isNone then [.inputFact "f_track_effective_use_and_enjoyment_and_b2b_event_art278_6_7_is_b2b_physical_event_admission_not_virtual_art278_6_b" []] else []) ++
      (if nonEuFrOpt.isNone then [.inputFact "f_track_effective_use_and_enjoyment_and_b2b_event_art278_6_7_is_freight_outside_eu_both_ends_for_ro_taxable_art278_7" []] else []) ++
      (if roUseOpt == some true && euFixedOpt.isNone then
         [.inputFact "f_track_effective_use_and_enjoyment_and_b2b_event_art278_6_7_eu_vat_id_and_receiving_fixed_establishment_communicated_hg22_3" []]
       else [])

private def isConsumerOnly : Art278SpecificService → Bool
  | .b2cDisclosedIntermediaryArt278_5_a | .b2cNonIntraEuFreightProportionalDistanceArt278_5_b
  | .b2cIntraEuFreightDepartureArt278_5_c | .b2cAncillaryTransportOrMovableWorkValuationArt278_5_d
  | .b2cNonEuIntangibleConsultingOrNetworkArt278_5_e | .b2cPhysicalEventOrActivityArt278_5_f
  | .b2cTbeServiceArt278_5_h | .b2cVirtualEventArt278_5_i => true
  | _ => false

/-- Evaluates Art. 278(1)-(7): full B2B/B2C establishment hierarchy (fixed establishment > main seat >
    permanent address/habitual residence), maritime (1..90d) vs non-maritime (1..30d) short-term hire,
    B2B vs B2C long-term hire and B2C-only pleasure-boat rule (278(5)(g)), separate B2C TBE (278(5)(h))
    and virtual-event (278(5)(i)) rules, and mutually exclusive Art. 278(6)(a), 278(6)(b), and 278(7) overrides. -/
def evalArt278ServicePlaceAndUseAndEnjoyment (f : Art278Facts) :
    Verdict Art278Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, art278MissingFacts f.track⟩
  | .generalB2bOrB2cHierarchyArt278_1_2_3 taxableOpt lvl privateOpt =>
      -- HG 15(10): exclusive private use includes staff. Mixed use stays B2B absent abuse.
      let b2b := if taxableOpt == some false || privateOpt == some true then some false
                 else if privateOpt == some false then taxableOpt else none
      match b2b, lvl with
      | _, .unknown | none, _ => .value ⟨.needsEvidence, art278MissingFacts f.track⟩
      | some true, .distinctFixedEstablishmentForService =>
          .value ⟨.b2bPlaceAtRecipientFixedEstablishmentArt278_2, []⟩
      | some true, .mainSeatOfEconomicActivityOnly =>
          .value ⟨.b2bPlaceAtRecipientMainSeatArt278_2, []⟩
      | some true, .noSeatOrFixedEstUsePermanentAddressOrHabitualResidence =>
          .value ⟨.b2bPlaceAtRecipientDomicileOrResidenceArt278_2, []⟩
      | some false, .distinctFixedEstablishmentForService =>
          .value ⟨.b2cPlaceAtSupplierFixedEstablishmentArt278_3, []⟩
      | some false, .mainSeatOfEconomicActivityOnly =>
          .value ⟨.b2cPlaceAtSupplierMainSeatArt278_3, []⟩
      | some false, .noSeatOrFixedEstUsePermanentAddressOrHabitualResidence =>
          .value ⟨.b2cPlaceAtSupplierDomicileOrResidenceArt278_3, []⟩
  | .specificExceptionArt278_4_5 svc marOpt daysOpt b2cOpt pleasureOpt =>
      if isConsumerOnly svc && b2cOpt == some false then .blocked (.conflict 278003 278003)
      else match svc with
      | .unknown => .value ⟨.needsEvidence, art278MissingFacts f.track⟩
      | .immovablePropertyArt278_4_a => .value ⟨.placeWhereImmovablePropertyLocatedArt278_4_a, []⟩
      | .passengerTransportProportionalDistanceArt278_4_b
      | .b2cNonIntraEuFreightProportionalDistanceArt278_5_b =>
          .value ⟨.placeWhereTransportOccursProportionalToDistanceArt278_4_b_5_b, []⟩
      | .restaurantCateringNonOnboardArt278_4_c
      | .b2cAncillaryTransportOrMovableWorkValuationArt278_5_d
      | .b2cPhysicalEventOrActivityArt278_5_f =>
          .value ⟨.placeWherePhysicallyPerformedArt278_4_c_5_d_5_f, []⟩
      | .restaurantCateringOnboardEuLegArt278_4_e
      | .b2cIntraEuFreightDepartureArt278_5_c =>
          .value ⟨.placeAtEuPassengerOrIntraEuFreightDepartureArt278_4_e_5_c, []⟩
      | .b2cDisclosedIntermediaryArt278_5_a =>
          .value ⟨.b2cIntermediaryPlaceOfMainTransactionArt278_5_a, []⟩
      | .b2cNonEuIntangibleConsultingOrNetworkArt278_5_e =>
          .value ⟨.b2cLongTermHireOrNonEuIntangibleAtCustomerLocationArt278_5_e_g, []⟩
      | .b2cTbeServiceArt278_5_h =>
          .value ⟨.b2cTbeAtCustomerLocationSubjectToArt278_1Art278_5_h, []⟩
      | .b2cVirtualEventArt278_5_i =>
          .value ⟨.b2cVirtualEventAtCustomerLocationNoArt278_1ThresholdArt278_5_i, []⟩
      | .transportHireShortOrLongTermArt278_4_d_5_g =>
          if daysOpt == some 0 then
            .blocked (.conflict 278001 278001)
          else
            match marOpt, daysOpt with
            | some isMar, some days =>
                let maxShort : Nat := if isMar then 90 else 30
                if days ≤ maxShort then
                  .value ⟨.shortTermHirePlaceWhereTransportPutAtDisposalArt278_4_d, []⟩
                else
                  match b2cOpt with
                  | none => .value ⟨.needsEvidence, art278MissingFacts f.track⟩
                  | some false => .value ⟨.b2bLongTermHireGeneralRuleArt278_2, []⟩
                  | some true =>
                      match pleasureOpt with
                      | some true =>
                          .value ⟨.longTermPleasureBoatPlaceOfDisposalFromSupplierSeatArt278_5_g, []⟩
                      | some false =>
                          .value ⟨.b2cLongTermHireOrNonEuIntangibleAtCustomerLocationArt278_5_e_g, []⟩
                      | none => .value ⟨.needsEvidence, art278MissingFacts f.track⟩
            | _, _ => .value ⟨.needsEvidence, art278MissingFacts f.track⟩
  | .effectiveUseAndEnjoymentAndB2bEventArt278_6_7 roUseOpt evOpt nonEuFrOpt euFixedOpt =>
      let trueCount : Nat :=
        (if roUseOpt == some true then 1 else 0) +
        (if evOpt == some true then 1 else 0) +
        (if nonEuFrOpt == some true then 1 else 0)
      if trueCount ≥ 2 then
        .blocked (.conflict 278002 278002)
      else
        match roUseOpt, evOpt, nonEuFrOpt with
        | some true, some false, some false =>
            match euFixedOpt with
            | some true => .value ⟨.b2bPlaceAtRecipientFixedEstablishmentArt278_2, []⟩
            | some false => .value ⟨.effectiveUseInRomaniaForNonEuTaxableArt278_6_a, []⟩
            | none => .value ⟨.needsEvidence, art278MissingFacts f.track⟩
        | some false, some true, some false =>
            .value ⟨.b2bPhysicalEventLocationArt278_6_b, []⟩
        | some false, some false, some true =>
            .value ⟨.outsideEuFreightForRoTaxableArt278_7, []⟩
        | some false, some false, some false =>
            .value ⟨.fallbackToGeneralArt278_2B2bRule, []⟩
        | _, _, _ => .value ⟨.needsEvidence, art278MissingFacts f.track⟩

/-!
## 6. Articles 278^1(1),(3),(5) & 279(1) — EU 10,000 EUR Threshold (RO 46,337 lei / ECB Dec 5, 2017 Rate & 2-Year Option) + Calafat-Vidin Lex Specialis Override
Preserves protected supported `278^1(2)`, `279(2)`, and `279(3)` untouched; keeps `278^1(4)` honestly unimplemented.
-/

inductive Art279BridgeOperation where
  | maintenanceOrRepairOnRoHalfArt279_2
  | maintenanceOrRepairOnBgHalfArt279_2
  | tollJourneyRoToBgArt279_3_a
  | tollJourneyBgToRoArt279_3_b
  | notCalafatVidinBridgeOperation
  | unknown
  deriving Repr, DecidableEq

inductive Art278_1And279Track where
  | euMicroThresholdAndElectionArt278_1_1_3_5
      (establishedOrDomiciledInSingleMsOnly : Option Bool)
      (establishedOrDomiciledInRomania : Option Bool)
      (crossBorderB2cTbeOrDistanceSales : Option Bool)
      (ecbDec5_2017NationalCurrencyPerEurRate : Option Rat)
      (priorYearTurnoverInMsCurrency : Option Rat)
      (currentYearTurnoverInMsCurrency : Option Rat)
      (electedDestinationTaxationInRo : Option Bool)
      (electionStartYear : Option Nat)
      (supplyDate : Option Day)
      (foreignDestinationOptionApplies : Option Bool)
  | calafatVidinLexSpecialisOverrideArt279_1
      (operation : Art279BridgeOperation)
  | unknown
  deriving Repr, DecidableEq

structure Art278_1And279Facts where
  track : Art278_1And279Track
  deriving Repr, DecidableEq

inductive Art278_1And279OutcomeStatus where
  | outsideArt278_1NoCrossBorderB2cTbeOrDistanceSales
  | originMsTaxationAppliesWithin10kThresholdArt278_1_1
  | destinationMsTaxationAppliesByRoTwoYearOptionArt278_1_3
  | destinationByOtherMemberStateOption
  | destinationMsTaxationMandatoryThresholdExceededOrMultiMsArt278_1_1_2
  | calafatVidinOverrideAppliesRomaniaTerritoryArt279_1_2_3
  | calafatVidinOverrideAppliesBulgariaTerritoryArt279_1_2_3
  | generalArts275To278RulesApplyNotBridgeOpArt279_1
  | needsEvidence
  deriving Repr, DecidableEq

structure Art278_1And279Result where
  outcomeStatus : Art278_1And279OutcomeStatus
  roThresholdBani : Option Nat
  nonRoThresholdInMsCurrency : Option Rat
  optionBindsThroughYear : Option Nat
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art278s1_279MissingFacts (track : Art278_1And279Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .euMicroThresholdAndElectionArt278_1_1_3_5 singleOpt roOpt crossOpt ecbOpt prevOpt currOpt optOpt yrOpt supplyOpt foreignOpt =>
      if crossOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_cross_border_b2c_tbe_or_distance_sales" []]
      else if singleOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_established_or_domiciled_in_single_ms_only" []]
      else if roOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_established_or_domiciled_in_romania" []]
      else if roOpt == some true then
        if prevOpt.isNone || currOpt.isNone then
          (if prevOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_prior_year_turnover_in_ms_currency" []] else []) ++
          (if currOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_current_year_turnover_in_ms_currency" []] else [])
        else
          (if optOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_elected_destination_taxation_in_ro" []]
           else if optOpt == some true && yrOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_election_start_year" []]
           else []) ++
          (if (optOpt == some true || yrOpt.isSome) && supplyOpt.isNone then
             [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_supply_date" []]
           else [])
      else
        if ecbOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_ecb_dec5_2017_national_currency_per_eur_rate" []]
        else if prevOpt.isNone || currOpt.isNone then
          (if prevOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_prior_year_turnover_in_ms_currency" []] else []) ++
          (if currOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_current_year_turnover_in_ms_currency" []] else [])
        else if foreignOpt.isNone then [.inputFact "f_track_eu_micro_threshold_and_election_art278_1_1_3_5_foreign_destination_option_applies" []]
        else []
  | .calafatVidinLexSpecialisOverrideArt279_1 op =>
      if op == .unknown then [.inputFact "f_track_calafat_vidin_lex_specialis_override_art279_1_operation" []] else []

/-- Evaluates Art. 278^1(1),(3),(5) (cross-border scope, single-MS establishment or permanent
    address/habitual residence, Romania's fixed 46,337 lei threshold without requiring an ECB rate vs
    exact 10,000 EUR * ECB 5 Dec 2017 rate in non-RO MS currency without truncating or labeling as lei,
    and Romania's 2-calendar-year destination-taxation option under the regime from 1 July 2021) and Art. 279(1) lex
    specialis priority for Calafat-Vidin bridge maintenance/repair and tolls over Arts. 275-278. -/
def evalArt278s1EuThresholdAndArt279CalafatVidinOverride (f : Art278_1And279Facts) :
    Verdict Art278_1And279Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, none, art278s1_279MissingFacts f.track⟩
  | .euMicroThresholdAndElectionArt278_1_1_3_5 singleOpt roOpt crossOpt ecbOpt prevOpt currOpt optOpt yrOpt supplyOpt foreignOpt =>
      if (match ecbOpt with | some r => decide (r ≤ (0 : Rat)) | none => false) then
        .blocked (.conflict 278101 278101)
      else if roOpt == some true &&
          (match ecbOpt with | some r => decide (r ≠ (46337 / 10000 : Rat)) | none => false) then
        .blocked (.conflict 278102 278102)
      else if (match prevOpt with | some p => decide (p < (0 : Rat)) | none => false) ||
          (match currOpt with | some c => decide (c < (0 : Rat)) | none => false) then
        .blocked (.conflict 278103 278103)
      else if (roOpt == some false && (optOpt == some true || yrOpt.isSome)) ||
              (roOpt == some true && foreignOpt == some true) then
        .blocked (.conflict 278104 278104)
      else if supplyOpt.any (· < ymd 2025 1 1) then
        .blocked (.beforeCoverage (ymd 2025 1 1))
      else if yrOpt.any (· < 2021) then
        .blocked (.outOfScope 278101)
      else if yrOpt.any (fun y => supplyOpt.any (fun d =>
          d < ymd y 1 1 || (optOpt == some false && d < ymd (y + 2) 1 1))) then
        .blocked (.conflict 278105 278105)
      else
        match crossOpt with
        | some false =>
            .value ⟨.outsideArt278_1NoCrossBorderB2cTbeOrDistanceSales, none, none, none, []⟩
        | none => .value ⟨.needsEvidence, none, none, none, art278s1_279MissingFacts f.track⟩
        | some true =>
            match singleOpt with
            | some false =>
                .value ⟨.destinationMsTaxationMandatoryThresholdExceededOrMultiMsArt278_1_1_2,
                        none, none, none, []⟩
            | none => .value ⟨.needsEvidence, none, none, none, art278s1_279MissingFacts f.track⟩
            | some true =>
                match roOpt with
                | none => .value ⟨.needsEvidence, none, none, none, art278s1_279MissingFacts f.track⟩
                | some isRo =>
                    let threshold := if isRo then some (46337 : Rat)
                                     else ecbOpt.map (fun r => 10000 * r)
                    let roBani := if isRo then some 4633700 else none
                    let other := if isRo then none else threshold
                    let answer := fun status bound =>
                      Verdict.value (Art278_1And279Result.mk status roBani other bound
                        (if status == .needsEvidence then art278s1_279MissingFacts f.track else []))
                    let pending := answer .needsEvidence none
                    match threshold with
                    | none => pending
                    | some limit =>
                        -- Either year's excess independently defeats the derogation.
                        if prevOpt.any (· > limit) || currOpt.any (· > limit) then
                          answer .destinationMsTaxationMandatoryThresholdExceededOrMultiMsArt278_1_1_2 none
                        else if prevOpt.isNone || currOpt.isNone then pending
                        else if !isRo then
                          match foreignOpt with
                          | some true => answer .destinationByOtherMemberStateOption none
                          | some false => answer .originMsTaxationAppliesWithin10kThresholdArt278_1_1 none
                          | none => pending
                        else if yrOpt.isSome && supplyOpt.isNone then pending
                        else
                          match optOpt, yrOpt with
                          | some true, some yr =>
                              answer .destinationMsTaxationAppliesByRoTwoYearOptionArt278_1_3 (some (yr + 1))
                          | some false, _ => answer .originMsTaxationAppliesWithin10kThresholdArt278_1_1 none
                          | _, _ => pending
  | .calafatVidinLexSpecialisOverrideArt279_1 op =>
      match op with
      | .unknown => .value ⟨.needsEvidence, none, none, none, art278s1_279MissingFacts f.track⟩
      | .maintenanceOrRepairOnRoHalfArt279_2 | .tollJourneyRoToBgArt279_3_a =>
          .value ⟨.calafatVidinOverrideAppliesRomaniaTerritoryArt279_1_2_3, none, none, none, []⟩
      | .maintenanceOrRepairOnBgHalfArt279_2 | .tollJourneyBgToRoArt279_3_b =>
          .value ⟨.calafatVidinOverrideAppliesBulgariaTerritoryArt279_1_2_3, none, none, none, []⟩
      | .notCalafatVidinBridgeOperation =>
          .value ⟨.generalArts275To278RulesApplyNotBridgeOpArt279_1, none, none, none, []⟩

/-!
## Kernel-verified invariants and boundary cases
-/

/-- **U1 (`Art. 271(1)`)**: A supply of goods under Art. 270 with no conflicting service category is
    universally classified as not a supply of services under Art. 271(1). -/
theorem art271_1_supply_of_goods_never_service :
    evalArt271SupplyOfServicesClassification
      ⟨.generalAndNamedServiceArt271_1_3 (some true) .unknown⟩ =
      .value ⟨.supplyOfGoodsArt270NotServiceArt271_1, []⟩ := by
  rfl

/-- **U2 (`Art. 274^1(1)`)**: An instrument that does not oblige acceptance as consideration
    is universally not a VAT voucher under Art. 274^1(1)(a) and emits no redemption date. -/
theorem art274_1_no_acceptance_obligation_never_voucher
    (ind place vat discount : Option Bool) :
    evalArt274s1VouchersSpvMpvAndIntermediaries
      ⟨.classifyVoucherArt274_1_1 (some false) ind place vat discount⟩ =
      .value ⟨.notAVoucherArt274_1_1_a, none, none, []⟩ := by
  rfl

/-- **U3 (`Art. 275(6) & (12)`)**: Deemed-supplier platform operations under Art. 270(15)-(16)
    universally override Art. 275(9)-(11) chain-allocation rules and attribute transport to the
    supply made BY the platform. -/
theorem art275_6_12_platform_overrides_chain (ch inter dep : Option Bool) :
    evalArt275To277GoodsChainIcaAndImportPlace
      ⟨.chainAndPlatformAllocationArt275_6_9_10_11_12 (some true) ch inter dep⟩ =
      .value ⟨.transportAttributedToSupplyMadeByPlatformArt275_6_12, none, []⟩ := by
  rfl

theorem art275_buyer_importer_excludes_installation_place :
    evalArt275To277GoodsChainIcaAndImportPlace
      ⟨.goodsPlaceArt275_1 .installationOrAssemblyBySupplierArt275_1_b (some true)⟩ =
      .value ⟨.buyerImporterExcludesInstallationPlaceHg11_2, none, []⟩ := by
  decide +kernel

/-- A documented, non-taxable triangular acquisition disapplies the safety net.
    The same arrival cannot also have been taxed under paragraph (3). -/
theorem art276_5_triangulation_disapplies_safety_net (roB : Option Nat) :
    evalArt275To277GoodsChainIcaAndImportPlace
      ⟨.icaSafetyNetReductionAndTriangulationArt276_3_5 (some true) none roB none⟩ =
      .value ⟨.triangularSimplificationDisappliesArt276_2SafetyNetArt276_5, some 0, []⟩ := by
  rfl

theorem art276_triangular_arrival_not_double_taxed (roB arrB : Option Nat) :
    evalArt275To277GoodsChainIcaAndImportPlace
      ⟨.icaSafetyNetReductionAndTriangulationArt276_3_5 (some true) (some true) roB arrB⟩ =
      .blocked (.conflict 276002 276002) := by
  rfl

theorem art276_3_proven_overlap_requires_consistent_evidence (roB : Option Nat) (n : Nat) :
    evalArt275To277GoodsChainIcaAndImportPlace
      ⟨.icaSafetyNetReductionAndTriangulationArt276_3_5
        (some false) (some false) roB (some (n + 1))⟩ =
      .blocked (.conflict 276003 276003) := by
  simp [evalArt275To277GoodsChainIcaAndImportPlace]

/-- **U5 (`Art. 278(4)(d)`)**: Hire of a maritime vessel for `1 ≤ d ≤ 90` days is universally
    short-term hire taxed where the vessel is put at disposal, regardless of B2C or pleasure-boat status. -/
theorem art278_4_d_maritime_up_to_90_days_short_term
    (d : Nat) (hdPos : d ≠ 0) (hd : d ≤ 90) (b2c pl : Option Bool) :
    evalArt278ServicePlaceAndUseAndEnjoyment
      ⟨.specificExceptionArt278_4_5 .transportHireShortOrLongTermArt278_4_d_5_g
        (some true) (some d) b2c pl⟩ =
      .value ⟨.shortTermHirePlaceWhereTransportPutAtDisposalArt278_4_d, []⟩ := by
  simp [evalArt278ServicePlaceAndUseAndEnjoyment, isConsumerOnly, hdPos, hd]

/-- **U5b (`Art. 278(2)` vs `Art. 278(5)(g)`)**: Long-term hire (`d > 90` maritime) supplied to a
    taxable person (B2B) universally follows the general B2B rule under Art. 278(2) regardless of
    pleasure-boat status (no B2C Art. 278(5)(g) pleasure-boat exception). -/
theorem art278_2_b2b_long_term_maritime_no_pleasure_boat_exception
    (d : Nat) (hd : 90 < d) (pl : Option Bool) :
    evalArt278ServicePlaceAndUseAndEnjoyment
      ⟨.specificExceptionArt278_4_5 .transportHireShortOrLongTermArt278_4_d_5_g
        (some true) (some d) (some false) pl⟩ =
      .value ⟨.b2bLongTermHireGeneralRuleArt278_2, []⟩ := by
  have hne : d ≠ 0 := by omega
  have hnotle : ¬ d ≤ 90 := by omega
  simp [evalArt278ServicePlaceAndUseAndEnjoyment, isConsumerOnly, hne, hnotle]

/-- **U6 (`Art. 278(7)`)**: Freight transport with both departure and arrival outside the EU supplied
    to a Romanian taxable person (and not falling under Art. 278(6)) is universally located outside the EU. -/
theorem art278_7_non_eu_freight_for_ro_taxable :
    evalArt278ServicePlaceAndUseAndEnjoyment
      ⟨.effectiveUseAndEnjoymentAndB2bEventArt278_6_7 (some false) (some false) (some true) none⟩ =
      .value ⟨.outsideEuFreightForRoTaxableArt278_7, []⟩ := by
  rfl

/-- **U7 (`Art. 278^1(1)`)**: A supplier with no cross-border B2C TBE or intra-EU distance sales
    (with no conflicting rate/turnover/year flags) is universally outside Art. 278^1 rather than
    forced into destination Member State taxation. -/
theorem art278_1_domestic_only_outside_threshold (singleOpt roOpt : Option Bool) :
    evalArt278s1EuThresholdAndArt279CalafatVidinOverride
      ⟨.euMicroThresholdAndElectionArt278_1_1_3_5
        singleOpt roOpt (some false) none none none none none none none⟩ =
      .value ⟨.outsideArt278_1NoCrossBorderB2cTbeOrDistanceSales, none, none, none, []⟩ := by
  cases roOpt with
  | none => rfl
  | some b => cases b <;> rfl

-- Kernel regressions for individual statutory branches

theorem art271_commissionaire_own_name :
    evalArt271SupplyOfServicesClassification
      ⟨.undisclosedCommissionaireArt271_2 (some true) (some true) (some true)⟩ =
      .value ⟨.commissionaireDeemedReceivedAndSuppliedOwnNameArt271_2, []⟩ := by
  decide +kernel

theorem art271_6_ordinary_supply_not_art271_5 :
    evalArt271SupplyOfServicesClassification
      ⟨.shareholderOrBusinessTransferArt271_6 (some false) (some false)⟩ =
      .value ⟨.ordinarySupplyOutsideArt271_6SpecialRules, []⟩ := by
  decide +kernel

theorem art271_5_b_c_promo_rejected_for_asset_use :
    evalArt271SupplyOfServicesClassification
      ⟨.deemedPaidFreeOrPrivateUseArt271_4_5
        (some false) (some true) (some false) (some true) (some false) (some true) (some false) none⟩ =
      .blocked (.conflict 271003 271003) := by
  decide +kernel

theorem art271_1_goods_with_service_category_conflict :
    evalArt271SupplyOfServicesClassification
      ⟨.generalAndNamedServiceArt271_1_3 (some true) .rentalOrLeasingArt271_3_a⟩ =
      .blocked (.conflict 271001 271001) := by
  decide +kernel

theorem art273_eu_csdp_deemed_ica :
    evalArt273IcaAndImportRefund
      ⟨.roArmedForcesEuCsdpArt273_2_c (some true) (some true) (some false) (some true)⟩ =
      .value ⟨.qualifiesAsDeemedPaidIcaArt273_2_3, []⟩ := by
  decide +kernel

theorem art274_1_spv_redemption_diff_issuer_uncovered :
    evalArt274s1VouchersSpvMpvAndIntermediaries
      ⟨.spvRedemptionArt274_1_2_3 (some true) (some (ymd 2026 5 10)) (some 15000) (some 10000) (some 10000)⟩ =
      .value ⟨.spvRedemptionDeemedSupplyToIssuerOnRedemptionDateArt274_1_3,
              some 5000, some (ymd 2026 5 10), []⟩ := by
  decide +kernel

theorem art274_1_mpv_redemption_with_identifiable_service :
    evalArt274s1VouchersSpvMpvAndIntermediaries
      ⟨.mpvTransferOrRedemptionArt274_1_5_6 (some true) (some true)⟩ =
      .value ⟨.mpvRedemptionInVatScopePlusIdentifiableServiceTaxableArt274_1_5_6, none, none, []⟩ := by
  decide +kernel

theorem art275_10_intermediary_departure_vat_id :
    evalArt275To277GoodsChainIcaAndImportPlace
      ⟨.chainAndPlatformAllocationArt275_6_9_10_11_12 (some false) (some true) (some true) (some true)⟩ =
      .value ⟨.transportAttributedToSupplyByIntermediaryDepartureVatIdArt275_10, none, []⟩ := by
  decide +kernel

theorem art276_3_arrival_exceeds_ro_blocked :
    evalArt275To277GoodsChainIcaAndImportPlace
      ⟨.icaSafetyNetReductionAndTriangulationArt276_3_5
        (some false) (some true) (some 10000) (some 50000)⟩ =
      .blocked (.conflict 276001 276001) := by
  decide +kernel

theorem art276_3_omitted_triangulation_needs_evidence :
    evalArt275To277GoodsChainIcaAndImportPlace
      ⟨.icaSafetyNetReductionAndTriangulationArt276_3_5
        none (some false) (some 100000) none⟩ =
      .value ⟨.needsEvidence, none,
        [.inputFact "f_track_ica_safety_net_reduction_and_triangulation_art276_3_5_is_ro_art316_triangular_reseller_with_exempt_arrival_proof_art276_5" []]⟩ := by
  decide +kernel

theorem art277_2_3_both_free_and_nonfree_blocked :
    evalArt275To277GoodsChainIcaAndImportPlace
      ⟨.importSuspensiveRegimeArt277_2_3 (some true) (some true)⟩ =
      .blocked (.conflict 277001 277001) := by
  decide +kernel

theorem art278_6_a_effective_use_in_ro :
    evalArt278ServicePlaceAndUseAndEnjoyment
      ⟨.effectiveUseAndEnjoymentAndB2bEventArt278_6_7 (some true) (some false) (some false) (some false)⟩ =
      .value ⟨.effectiveUseInRomaniaForNonEuTaxableArt278_6_a, []⟩ := by
  decide +kernel

theorem art278_6_7_mutually_exclusive_blocked :
    evalArt278ServicePlaceAndUseAndEnjoyment
      ⟨.effectiveUseAndEnjoymentAndB2bEventArt278_6_7 (some true) (some true) (some true) none⟩ =
      .blocked (.conflict 278002 278002) := by
  decide +kernel

theorem art278_1_ro_two_year_option_no_ecb_needed :
    evalArt278s1EuThresholdAndArt279CalafatVidinOverride
      ⟨.euMicroThresholdAndElectionArt278_1_1_3_5
        (some true) (some true) (some true) none
        (some (20000 : Rat)) (some (30000 : Rat)) (some true) (some 2026) (some (ymd 2026 9 10)) none⟩ =
      .value ⟨.destinationMsTaxationAppliesByRoTwoYearOptionArt278_1_3,
              some 4633700, none, some 2027, []⟩ := by
  decide +kernel

theorem art273_no_refund_without_paid_vat (proof : Option Bool) :
    evalArt273IcaAndImportRefund
      ⟨.nonTaxableLegalPersonImportAndRefundArt273_4
        (some true) (some true) proof none (some false)⟩ =
      .value ⟨.deemedIcaNoPaidImportVatArt273_4, []⟩ := by
  rfl

theorem art274_1_only_actual_coverage :
    evalArt274s1VouchersSpvMpvAndIntermediaries
      ⟨.spvRedemptionArt274_1_2_3 (some false) none (some 15000) (some 10000) (some 6000)⟩ =
      .value ⟨.spvRedemptionSameIssuerOnlyUncoveredBalanceTaxableArt274_1_2, some 9000, none, []⟩ := by
  decide +kernel

theorem art278_private_use_supplier_seat :
    evalArt278ServicePlaceAndUseAndEnjoyment
      ⟨.generalB2bOrB2cHierarchyArt278_1_2_3 (some true) .mainSeatOfEconomicActivityOnly (some true)⟩ =
      .value ⟨.b2cPlaceAtSupplierMainSeatArt278_3, []⟩ := by
  decide +kernel

theorem art278_1_prior_excess_alone :
    evalArt278s1EuThresholdAndArt279CalafatVidinOverride
      ⟨.euMicroThresholdAndElectionArt278_1_1_3_5
        (some true) (some true) (some true) none (some (4633701 / 100 : Rat)) none none none none none⟩ =
      .value ⟨.destinationMsTaxationMandatoryThresholdExceededOrMultiMsArt278_1_1_2,
              some 4633700, none, none, []⟩ := by
  decide +kernel

example :
    (match evalArt273IcaAndImportRefund
        ⟨.nonTaxableLegalPersonImportAndRefundArt273_4 (some true) (some true) none none (some true)⟩ with
     | .value r => r.missingFacts == [.inputFact "f_track_non_taxable_legal_person_import_and_refund_art273_4_proves_ica_taxed_in_destination_ms" []]
     | _ => false) = true ∧
    (match evalArt274s1VouchersSpvMpvAndIntermediaries
        ⟨.spvRedemptionArt274_1_2_3 (some true) none (some 15000) (some 10000) (some 10000)⟩ with
     | .value r => r.missingFacts == [.inputFact "f_track_spv_redemption_art274_1_2_3_redemption_date" []]
     | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art271_279
