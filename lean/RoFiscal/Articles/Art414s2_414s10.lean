-- ABOUTME: Implements Fiscal Code Arts. 414^2 through 414^10 (Title VIII certified consignee registration, issuance, obligations, non-transferability, and revocation).
-- ABOUTME: Incorporates HG 1/2016 Title VIII pct. 136^1-136^5, CPF Art. 75 / CPC Art. 181 free-day terms (2025-2032 holiday guard), CPF Art. 47(8)-(10) service, and universal Lean kernel proofs.

import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art414s2_414s10

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-!
## Statutory Text Pins (10 December 2026 snapshot)
-/

private def art414s2_414s10_cites : List Cite := [
  { art := 41402, para :=  100, textSha := 0xebe831673b52edcb0a8a43310f38418589d3993510f4122867dbab44bca10250 }, -- Art. 414^2(1)
  { art := 41402, para :=  200, textSha := 0x1d1dcc0950ebcb0ba8849251c670a449c1d5bd6d484877c076ba841f0f51d1c7 }, -- Art. 414^2(2)
  { art := 41403, para :=  100, textSha := 0x39cbc21ed17aa9d89389080f7a43d4a1145a8bf69365f5f9278e68128458c9dc }, -- Art. 414^3(1)
  { art := 41403, para :=  200, textSha := 0x6df8cfdcd1c8755673ff7a62111332916b56ee8902f273e6000574b18a299d23 }, -- Art. 414^3(2)
  { art := 41404, para :=  100, textSha := 0xe6c18469020d6e56b6bbc11d15bf3bb3d8a32860b05cc6756fefd2ea3b1d7f2c }, -- Art. 414^4(1)
  { art := 41404, para :=  200, textSha := 0x4d3a065cd65d303a174894ff7889ce4f9cbd854c559b9a866b896a71f0a04dc9 }, -- Art. 414^4(2)
  { art := 41404, para :=  300, textSha := 0xafb03749704dd7120a1b27a4293c27b57aa9049de6f1ab6eb493dbb7ebc7ed59 }, -- Art. 414^4(3)
  { art := 41405, para :=  100, textSha := 0x38b9c5706fa70b6b25f7b2cccd4b5092b0c9c30ae78f5c3d3deecec0b03dee15 }, -- Art. 414^5(1)
  { art := 41405, para :=  200, textSha := 0x96cf5e3d5c388ede21c212f406582302b297fd739699ca6fee9b124351aab553 }, -- Art. 414^5(2)
  { art := 41405, para :=  300, textSha := 0x11e92b532deedd845168996b6f1741a520e730a67028d5c5a52f87ff95ce038c }, -- Art. 414^5(3)
  { art := 41405, para :=  400, textSha := 0x029311cc951c7131dea920644502bdfeaf8f71d44088d0cb90e3c2f7c1488ce3 }, -- Art. 414^5(4)
  { art := 41406, para :=  100, textSha := 0xe20638ffbc0ea030d39e9a8f981c29bb648510710c634297a9361a6c1b395304 }, -- Art. 414^6(1)
  { art := 41406, para :=  200, textSha := 0x206245f35eecc6c684c3777a574aace49da20a7dd080b3bc807101f4a06177bd }, -- Art. 414^6(2)
  { art := 41406, para :=  300, textSha := 0x94b0bef1dd39829ac7eed2f8e449d007520383d1bac77df1eaaeaeed123410c4 }, -- Art. 414^6(3)
  { art := 41406, para :=  400, textSha := 0xd8fb9a91f22cc4e1a9bd8cee62c0b1e8239c153bf9bee98494a578800f76897a }, -- Art. 414^6(4)
  { art := 41406, para :=  500, textSha := 0x8830e62c9f0fa05de67589a7e60f9f699cc9178e3d1d95a15632dfcaa81f3db3 }, -- Art. 414^6(5)
  { art := 41406, para :=  600, textSha := 0x44a36ad367ba865e30282b0901c3ea1b1c2bd906be3d9739f7498e7b8588b9ab }, -- Art. 414^6(6)
  { art := 41406, para :=  700, textSha := 0xf394282351d6b0f99dfba8688b397564dfc3f83dc4ea68150d3231cecb841707 }, -- Art. 414^6(7)
  { art := 41406, para :=  800, textSha := 0x0f912a460373c8889f6e6f9dfd6153387ad78c8c41824427ec74aadbb675b4a5 }, -- Art. 414^6(8)
  { art := 41407, para :=  100, textSha := 0x1849a49288b425111ecb5d8fbfbccf62c1d5dfdd7decbf6ffd213c201cf51db0 }, -- Art. 414^7(1)
  { art := 41407, para :=  200, textSha := 0xadb55983007e599ec71582a62096e73ddd41948170fadd9e0b4ce9b62e3c2bbd }, -- Art. 414^7(2)
  { art := 41408, para :=  100, textSha := 0x382c334ec221c1d9f0c72fa2b431a0359596fd825cf4276ec69dc5f67fa26e1a }, -- Art. 414^8(1)
  { art := 41408, para :=  200, textSha := 0xa8a644968c288e4c4305845a300e0c619e24cb151fbff42fdb573e78d81057e2 }, -- Art. 414^8(2)
  { art := 41408, para :=  300, textSha := 0x2162da9bfd0d62cc28f762c09ab4a2ccb9a6e67554d738b19c1ab6d4477e178d }, -- Art. 414^8(3)
  { art := 41409, para :=  100, textSha := 0x5e467cbcc1459f9bde90f49c5413792f81d2ad5aecef8ba978f8d109944f10c0 }, -- Art. 414^9(1)
  { art := 41409, para :=  200, textSha := 0x49caa79c15486d54b1f353b7b788659f7853d11e8f172186a5a3078693e40d03 }, -- Art. 414^9(2)
  { art := 41410, para :=  100, textSha := 0x1afa76a0d4ee651386e9a77e26214996e280e882475748976241162f09e89a99 }, -- Art. 414^10(1)
  { art := 41410, para :=  200, textSha := 0x360adc5706d3eac6e571cc4233a66fe67f34f21364441345d6c61f3bc4a6dee5 }, -- Art. 414^10(2)
  { art := 41410, para :=  400, textSha := 0xaf2b9bdb0db5a66564cf8ca4bfc905296064c7e561a3d620b2f28bd979f13387 }, -- Art. 414^10(4)
  { art := 41410, para :=  401, textSha := 0xadea4179c7d66d4ca3a88d0e282332975eba61b6cda9b554768f609a7b59cb2d }  -- Art. 414^10(4^1)
]

/-- Every covered paragraph is live, unrepealed and byte-identical (after `normalize_v1`) to the pinned corpus. -/
theorem art414s2_414s10_cites_fresh :
    art414s2_414s10_cites.length = 30 ∧
    art414s2_414s10_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

/-- Negative control: a changed digest for Art. 414^6(1) fails `citeFresh`. -/
theorem art414s2_414s10_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree { art := 41406, para := 100, textSha := 1 } = false := by
  decide +kernel

/-!
## Statutory Days (CPF Art. 75 + CPC Art. 181 + 2025-2032 Holiday Guard)
-/

/-- End of a term of `calendarDays` days starting from `baseDay`, counted as free days under CPF Art. 75 and
    CPC Art. 181(1) pct. 2 (neither the start day nor the end day is counted), then rolled forward to the next
    working day under CPC Art. 181(2). -/
def addCalendarDaysRolledVerdict (baseDay : Day) (calendarDays : Int) : Verdict Day :=
  evalNextWorkingDayVerdict (baseDay + calendarDays + 1)

inductive Art414StatutoryDay where
  | determined (day : Day)
  | notApplicable
  | undeterminedNeedsDates
  | outsideHolidayCalendar2025_2032
  deriving Repr, DecidableEq

private def statutoryDay : Verdict Day → Art414StatutoryDay
  | .value d => .determined d
  | _ => .outsideHolidayCalendar2025_2032

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

/-!
## 1. Articles 414^2(1), 414^3, 414^4, 414^5 — Certified Consignee Registration, Conditions & Pre-Dispatch Payment Gate
Covers `Art. 414^2(1)`, `Art. 414^3(1)-(2)`, `Art. 414^4(1)-(3)`, `Art. 414^5(1)-(4)` + `HG 1/2016 pct. 136^1`, `pct. 136^2`.
(`Art. 414^2(2)` is a pure AVR presidential order delegation.)
-/

/-- Applicant track. Each track carries the facts that only its own rules ask for. -/
inductive Art414_4ApplicantCategory where
  | regularCommercialOperatorArt414_4_1 (estimatedAnnualQtyDeclaredArt414_5_3_c : Option Bool)
  | occasionalCommercialOperatorArt414_4_2
      (limitQuantityStatedPct136_1_4 : Option Bool)
      (singleConsignorNamedPct136_1_4 : Option Bool)
      (clearlyDelimitedPeriod : Option Bool)
  | occasionalNaturalPersonCommercialDeliveryArt414_4_2
      (limitQuantityStatedPct136_1_4 : Option Bool)
      (singleConsignorNamedPct136_1_4 : Option Bool)
      (clearlyDelimitedPeriod : Option Bool)
  | endUserAuthorizationHolderPct136_1_3
      (estimatedAnnualQtyDeclaredArt414_5_3_c : Option Bool)
      (authorizationValidAtFilingPct136_1_3_b : Option Bool)
      (onlyAuthorizedProductTypesAndQuantities : Option Bool)
      (documentsAttachedPct136_1_3_a_c_d_e : Option Bool)
  | privateIndividualOwnUseArt413
  | unknown
  deriving Repr, DecidableEq

inductive Art414_5LocationsEvidence where
  | singleLocationWithTradeRegisterOrCompliantHqArt414_5_1
  | multipleLocationsWithDeclarationAndTradeRegisterProofArt414_5_2
  | missingLocationDeclarationOrTradeRegisterProof
  | unknown
  deriving Repr, DecidableEq

structure Art414_2To5RegistrationFacts where
  applicantCategory : Art414_4ApplicantCategory
  applicationFiledAtTerritorialCustomsArt414_4_3 : Option Bool
  holdsValidAttestationArt414_4_1 : Option Bool
  locationsEvidence : Art414_5LocationsEvidence
  receivesBulkEnergyProducts : Option Bool
  calibratedFixedTanksProofPct136_2_4 : Option Bool
  noOverdueExciseArrearsArt414_5_3_b : Option Bool
  proofOfGuaranteePostedArt414_5_3_d : Option Bool
  hasComputerizedInventorySystemArt414_5_3_e : Option Bool
  intendsToDispatchGoods : Option Bool
  holdsStateBudgetExcisePaymentDocForDispatchQtyArt414_3_2 : Option Bool
  deriving Repr, DecidableEq

inductive Art414_2To5RegistrationStatus where
  | eligibleForRegistrationByTerritorialCustomsArt414_5_3
  | eligibleOccasionalRegistrationLimitedScopeArt414_4_2
  | eligibleEndUserHolderRegistrationPct136_1_3
  | naturalPersonPremisesOrSystemConditionsUnsettledArt414_5
  | notRequiredPrivateIndividualOwnUseArt413
  | mustRejectApplicationMissingArt414_5ConditionsArt414_5_4
  | occasionalTrackLimitsUnmetArt414_4_2
  | endUserTrackConditionsUnmetPct136_1_3
  | blockedMissingApplicationAtTerritorialCustomsArt414_4_3
  | blockedBulkEnergyMissingCalibratedTanksPct136_2_4
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art414_4OperationStatus where
  | authorizedToOperateValidAttestationArt414_4_1
  | cannotOperateWithoutValidAttestationArt414_4_1
  | notApplicableOutsideCertifiedConsigneeRegime
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art414_3DispatchRightStatus where
  | dispatchPermittedExcisePaymentDocumentHeldArt414_3_2
  | dispatchForbiddenNoStateBudgetPaymentDocArt414_3_2
  | dispatchForbiddenNoValidAttestationArt414_4_1
  | privateIndividualDispatchOutsideArt414_3_2
  | noDispatchIntended
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art414_2To5RegistrationResult where
  registrationStatus : Art414_2To5RegistrationStatus
  operationAuthorizationStatus : Art414_4OperationStatus
  dispatchRightStatus : Art414_3DispatchRightStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- Dispatching as a certified consignee needs both the payment document (`Art. 414^3(2)`) and a valid attestation
    (`Art. 414^4(1)-(2)`). An unidentified applicant without a confirmed attestation stays undetermined. -/
private def resolveArt414_3Dispatch (f : Art414_2To5RegistrationFacts) : Art414_3DispatchRightStatus :=
  if f.intendsToDispatchGoods == some false then .noDispatchIntended
  else match f.applicantCategory with
    | .privateIndividualOwnUseArt413 => .privateIndividualDispatchOutsideArt414_3_2
    | category =>
        if f.intendsToDispatchGoods == none then .undeterminedNeedsEvidence
        else if category == .unknown && f.holdsValidAttestationArt414_4_1 != some true then .undeterminedNeedsEvidence
        else match f.holdsStateBudgetExcisePaymentDocForDispatchQtyArt414_3_2, f.holdsValidAttestationArt414_4_1 with
          | some false, _ => .dispatchForbiddenNoStateBudgetPaymentDocArt414_3_2
          | _, some false => .dispatchForbiddenNoValidAttestationArt414_4_1
          | some true, some true => .dispatchPermittedExcisePaymentDocumentHeldArt414_3_2
          | _, _ => .undeterminedNeedsEvidence

private def resolveArt414_4Operation (f : Art414_2To5RegistrationFacts) : Art414_4OperationStatus :=
  match f.applicantCategory, f.holdsValidAttestationArt414_4_1 with
  | .privateIndividualOwnUseArt413, _ => .notApplicableOutsideCertifiedConsigneeRegime
  | _, some true => .authorizedToOperateValidAttestationArt414_4_1
  | _, some false => .cannotOperateWithoutValidAttestationArt414_4_1
  | _, none => .undeterminedNeedsEvidence

/-- The quantity declaration of `Art. 414^5(3)(c)`. For the occasional tracks it is the limit quantity agreed with
    the consignor and written in the application (`HG pct. 136^1(4)`). -/
private def quantityDeclared : Art414_4ApplicantCategory → Option Bool
  | .regularCommercialOperatorArt414_4_1 q => q
  | .occasionalCommercialOperatorArt414_4_2 q _ _ => q
  | .occasionalNaturalPersonCommercialDeliveryArt414_4_2 q _ _ => q
  | .endUserAuthorizationHolderPct136_1_3 q _ _ _ => q
  | _ => none

private def isNaturalPerson : Art414_4ApplicantCategory → Bool
  | .occasionalNaturalPersonCommercialDeliveryArt414_4_2 _ _ _ => true
  | _ => false

/-- The further conditions that belong to one track only. -/
private def trackConditions : Art414_4ApplicantCategory → List (Option Bool)
  | .occasionalCommercialOperatorArt414_4_2 _ consignor period
  | .occasionalNaturalPersonCommercialDeliveryArt414_4_2 _ consignor period => [consignor, period]
  | .endUserAuthorizationHolderPct136_1_3 _ valid within docs => [valid, within, docs]
  | _ => []

private def trackUnmet : Art414_4ApplicantCategory → Art414_2To5RegistrationStatus
  | .endUserAuthorizationHolderPct136_1_3 _ _ _ _ => .endUserTrackConditionsUnmetPct136_1_3
  | _ => .occasionalTrackLimitsUnmetArt414_4_2

private def trackEligible : Art414_4ApplicantCategory → Art414_2To5RegistrationStatus
  | .regularCommercialOperatorArt414_4_1 _ => .eligibleForRegistrationByTerritorialCustomsArt414_5_3
  | .occasionalCommercialOperatorArt414_4_2 _ _ _
  | .occasionalNaturalPersonCommercialDeliveryArt414_4_2 _ _ _ => .eligibleOccasionalRegistrationLimitedScopeArt414_4_2
  | .endUserAuthorizationHolderPct136_1_3 _ _ _ _ => .eligibleEndUserHolderRegistrationPct136_1_3
  | _ => .needsEvidence

/-- Registration outcome. `Art. 414^4(2)` admits natural persons as an exception to the Art. 336 pct. 7^1 business
    requirement, and such a person has no economic activity (`HG pct. 136^1(5)`), but the law does not say whether the
    Trade Register workpoint and the computerised stock system of `Art. 414^5` still apply. A natural person who lacks
    either is therefore neither rejected nor declared eligible. -/
private def resolveRegistration (f : Art414_2To5RegistrationFacts) : Art414_2To5RegistrationStatus :=
  let category := f.applicantCategory
  let natural := isNaturalPerson category
  let locationsMissing := f.locationsEvidence == .missingLocationDeclarationOrTradeRegisterProof
  let systemMissing := f.hasComputerizedInventorySystemArt414_5_3_e == some false
  if category == .privateIndividualOwnUseArt413 then .notRequiredPrivateIndividualOwnUseArt413
  else if category == .unknown then .needsEvidence
  else if f.applicationFiledAtTerritorialCustomsArt414_4_3 == some false then
    .blockedMissingApplicationAtTerritorialCustomsArt414_4_3
  else if f.noOverdueExciseArrearsArt414_5_3_b == some false ||
          quantityDeclared category == some false ||
          f.proofOfGuaranteePostedArt414_5_3_d == some false ||
          (!natural && (locationsMissing || systemMissing)) then
    .mustRejectApplicationMissingArt414_5ConditionsArt414_5_4
  else if (trackConditions category).contains (some false) then trackUnmet category
  else if f.receivesBulkEnergyProducts == some true && f.calibratedFixedTanksProofPct136_2_4 == some false then
    .blockedBulkEnergyMissingCalibratedTanksPct136_2_4
  else if f.applicationFiledAtTerritorialCustomsArt414_4_3 == none ||
          f.noOverdueExciseArrearsArt414_5_3_b == none ||
          quantityDeclared category == none ||
          f.proofOfGuaranteePostedArt414_5_3_d == none ||
          f.locationsEvidence == .unknown ||
          f.hasComputerizedInventorySystemArt414_5_3_e == none ||
          (trackConditions category).contains none ||
          f.receivesBulkEnergyProducts == none ||
          (f.receivesBulkEnergyProducts == some true && f.calibratedFixedTanksProofPct136_2_4 == none) then
    .needsEvidence
  else if natural && (locationsMissing || systemMissing) then
    .naturalPersonPremisesOrSystemConditionsUnsettledArt414_5
  else trackEligible category

/-- `Art. 414^2(1), 414^3(1)-(2), 414^4(1)-(3), 414^5(1)-(4)` & `HG 1/2016 pct. 136^1-136^2`:
    Evaluates certified consignee registration at territorial customs for the regular, occasional and end-user tracks,
    the five cumulative Art. 414^5(3) conditions and Art. 414^5(4) mandatory rejection, the limits of each special
    track, the valid-attestation operation gate, and the right to dispatch. The three results are independent: an
    applicant can be eligible for registration before holding an attestation. -/
def evalArt414s2To414s5RegistrationAndDispatch (f : Art414_2To5RegistrationFacts) :
    Verdict Art414_2To5RegistrationResult :=
  let reg := resolveRegistration f
  let op := resolveArt414_4Operation f
  let disp := resolveArt414_3Dispatch f
  let regMissing : List FactKey :=
    if reg == .needsEvidence then
      let catMissing : List FactKey :=
        match f.applicantCategory with
        | .unknown => [FactKey.inputFact "f_applicant_category" []]
        | .regularCommercialOperatorArt414_4_1 q =>
            missingIfNone (.inputFact "f_applicant_category_regular_commercial_operator_art414_4_1_estimated_annual_qty_declared_art414_5_3_c" []) q
        | .occasionalCommercialOperatorArt414_4_2 q c p =>
            missingIfNone (.inputFact "f_applicant_category_occasional_commercial_operator_art414_4_2_limit_quantity_stated_pct136_1_4" []) q ++
            missingIfNone (.inputFact "f_applicant_category_occasional_commercial_operator_art414_4_2_single_consignor_named_pct136_1_4" []) c ++
            missingIfNone (.inputFact "f_applicant_category_occasional_commercial_operator_art414_4_2_clearly_delimited_period" []) p
        | .occasionalNaturalPersonCommercialDeliveryArt414_4_2 q c p =>
            missingIfNone (.inputFact "f_applicant_category_occasional_natural_person_commercial_delivery_art414_4_2_limit_quantity_stated_pct136_1_4" []) q ++
            missingIfNone (.inputFact "f_applicant_category_occasional_natural_person_commercial_delivery_art414_4_2_single_consignor_named_pct136_1_4" []) c ++
            missingIfNone (.inputFact "f_applicant_category_occasional_natural_person_commercial_delivery_art414_4_2_clearly_delimited_period" []) p
        | .endUserAuthorizationHolderPct136_1_3 q v w d =>
            missingIfNone (.inputFact "f_applicant_category_end_user_authorization_holder_pct136_1_3_estimated_annual_qty_declared_art414_5_3_c" []) q ++
            missingIfNone (.inputFact "f_applicant_category_end_user_authorization_holder_pct136_1_3_authorization_valid_at_filing_pct136_1_3_b" []) v ++
            missingIfNone (.inputFact "f_applicant_category_end_user_authorization_holder_pct136_1_3_only_authorized_product_types_and_quantities" []) w ++
            missingIfNone (.inputFact "f_applicant_category_end_user_authorization_holder_pct136_1_3_documents_attached_pct136_1_3_a_c_d_e" []) d
        | .privateIndividualOwnUseArt413 => []
      catMissing ++
      missingIfNone (.inputFact "f_application_filed_at_territorial_customs_art414_4_3" []) f.applicationFiledAtTerritorialCustomsArt414_4_3 ++
      (if f.locationsEvidence == .unknown then [FactKey.inputFact "f_locations_evidence" []] else []) ++
      missingIfNone (.inputFact "f_no_overdue_excise_arrears_art414_5_3_b" []) f.noOverdueExciseArrearsArt414_5_3_b ++
      missingIfNone (.inputFact "f_proof_of_guarantee_posted_art414_5_3_d" []) f.proofOfGuaranteePostedArt414_5_3_d ++
      missingIfNone (.inputFact "f_has_computerized_inventory_system_art414_5_3_e" []) f.hasComputerizedInventorySystemArt414_5_3_e ++
      missingIfNone (.inputFact "f_receives_bulk_energy_products" []) f.receivesBulkEnergyProducts ++
      (if f.receivesBulkEnergyProducts == some true then
        missingIfNone (.inputFact "f_calibrated_fixed_tanks_proof_pct136_2_4" []) f.calibratedFixedTanksProofPct136_2_4
      else [])
    else []
  let opMissing : List FactKey :=
    if op == .undeterminedNeedsEvidence then
      missingIfNone (.inputFact "f_holds_valid_attestation_art414_4_1" []) f.holdsValidAttestationArt414_4_1
    else []
  let dispMissing : List FactKey :=
    if disp == .undeterminedNeedsEvidence then
      (if f.applicantCategory == .unknown then [FactKey.inputFact "f_applicant_category" []] else []) ++
      missingIfNone (.inputFact "f_intends_to_dispatch_goods" []) f.intendsToDispatchGoods ++
      (if f.intendsToDispatchGoods == some true then
        missingIfNone (.inputFact "f_holds_valid_attestation_art414_4_1" []) f.holdsValidAttestationArt414_4_1 ++
        missingIfNone (.inputFact "f_holds_state_budget_excise_payment_doc_for_dispatch_qty_art414_3_2" []) f.holdsStateBudgetExcisePaymentDocForDispatchQtyArt414_3_2
      else [])
    else []
  .value ⟨reg, op, disp, (regMissing ++ opMissing ++ dispMissing).eraseDups⟩

/-!
## 2. Articles 414^6 & 414^7 — Attestation Issuance, Validity, Amendment & Rejection Appeal
Covers `Art. 414^6(1)-(8)`, `Art. 414^7(1)-(2)` + `HG 1/2016 pct. 136^3`, `pct. 136^4` + `CPF Art. 75`.
-/

inductive Art414_6HolderKind where
  | regularCertifiedConsigneeUnlimitedPct136_3_2
  | occasionalCertifiedConsignee12MonthsArt414_6_5
  | endUserAuthorizationHolderPct136_3_3
  | unknown
  deriving Repr, DecidableEq

inductive Art414_6AmendmentRequestKind where
  | draftingErrorCorrectionPct136_3_6
  | newReceptionLocationPct136_3_6_a (hasTitleAndTradeRegisterProof : Option Bool)
  | holderIdentificationChangePct136_3_6_b
      (changeRegistrationDate : Option Day)
      (requestFilingDate : Option Day)
      (hasAddendumAndTradeRegisterCertificates : Option Bool)
  | productTypeChangePct136_3_6_c
      (plannedReceiptDate : Option Day)
      (requestFilingDate : Option Day)
      (hasProductListWithCodesAndAnnualEstimate : Option Bool)
  | unknown
  deriving Repr, DecidableEq

inductive Art414_6ProcedureAction where
  | initialIssuanceArt414_6_1_to_5
      (holderKind : Art414_6HolderKind)
      (completeDossierDate : Option Day)
      (issuanceDate : Option Day)
      (relyingOnTacitApprovalArt414_6_2 : Option Bool)
      (allSixMandatoryElementsPresentArt414_6_3 : Option Bool)
  | exOfficioAmendmentArt414_6_6_7
      (priorNoticeWithReasonsGivenArt414_6_7 : Option Bool)
  | amendmentOnRequestArt414_6_6_8
      (requestKind : Art414_6AmendmentRequestKind)
  | rejectionDecisionArt414_7
      (writtenReasonedDecisionCommunicatedArt414_7_1 : Option Bool)
  deriving Repr, DecidableEq

structure Art414_6To7ProcedureFacts where
  action : Art414_6ProcedureAction
  deriving Repr, DecidableEq

inductive Art414_6To7OutcomeStatus where
  | issuedValidUnlimitedFromIssuanceDateArt414_6_4
  | issuedValid12MonthsFromIssuanceDateArt414_6_5
  | issuedValidWhileEndUserAuthActivePct136_3_3
  | awaitingExpressIssuanceArt414_6_1_2
  | rejectedNoTacitApprovalArt414_6_2
  | deficientMissingArt414_6_3MandatoryElements
  | exOfficioAmendmentPermittedPreservesInitialValidityDatePct136_3_5
  | blockedExOfficioRequiresPriorNoticeAndReasonsArt414_6_7
  | amendmentRequestCompliantValidFromNewIssuanceDatePct136_3_8
  | amendmentRequestLatePct136_3_6
  | amendmentRequestMissingDocumentsPct136_3_6
  | rejectionCommunicatedAppealableUnderTitleViiiCpfArt414_7_2
  | rejectionDefectiveMustCommunicateInWritingWithReasonsArt414_7_1
  | conflictingFacts
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art414_6IssuanceTimeliness where
  | issuedWithin30DayTermArt414_6_1
  | issuedAfter30DayTermArt414_6_1
  | notApplicable
  | undeterminedNeedsDates
  | outsideHolidayCalendar2025_2032
  deriving Repr, DecidableEq

structure Art414_6To7ProcedureResult where
  outcomeStatus : Art414_6To7OutcomeStatus
  issuanceTimeliness : Art414_6IssuanceTimeliness
  issuanceDeadline : Art414StatutoryDay
  occasionalTwelveMonthAnniversary : Art414StatutoryDay
  amendmentFilingDeadline : Art414StatutoryDay
  missingFacts : List FactKey
  deriving Repr, DecidableEq

structure Art414_6AmendmentResult where
  outcomeStatus : Art414_6To7OutcomeStatus
  filingDeadline : Art414StatutoryDay
  deriving Repr, DecidableEq

/-- Latest day for a step that must precede `targetDay` by at least `days` days. The days are free days
    (CPC Art. 181(1) pct. 2), so `days` full days lie between the two dates. -/
def latestDayBefore (targetDay : Day) (days : Int) : Day :=
  targetDay - days - 1

/-- `Art. 414^6(8)` & `HG pct. 136^3(6)`: time limit and mandatory enclosures of an amendment request. -/
def evalAmendmentRequest : Art414_6AmendmentRequestKind → Verdict Art414_6AmendmentResult
  | .draftingErrorCorrectionPct136_3_6 =>
      .value ⟨.amendmentRequestCompliantValidFromNewIssuanceDatePct136_3_8, .notApplicable⟩
  | .newReceptionLocationPct136_3_6_a docs =>
      .value ⟨match docs with
        | some true => .amendmentRequestCompliantValidFromNewIssuanceDatePct136_3_8
        | some false => .amendmentRequestMissingDocumentsPct136_3_6
        | none => .needsEvidence, .notApplicable⟩
  | .holderIdentificationChangePct136_3_6_b registered filed docs =>
      match registered with
      | none =>
          .value ⟨if docs == some false then .amendmentRequestMissingDocumentsPct136_3_6 else .needsEvidence,
            .undeterminedNeedsDates⟩
      | some registeredDay =>
          let dueVerdict := addCalendarDaysRolledVerdict registeredDay 30
          let due := statutoryDay dueVerdict
          if (filed.map (fun filedDay => decide (filedDay < registeredDay))) == some true then
            .value ⟨.conflictingFacts, .undeterminedNeedsDates⟩
          else if docs == some false then .value ⟨.amendmentRequestMissingDocumentsPct136_3_6, due⟩
          else match filed with
            | none => .value ⟨.needsEvidence, due⟩
            | some filedDay =>
                Core.Verdict.bind dueVerdict fun dueDay =>
                  .value ⟨if filedDay > dueDay then .amendmentRequestLatePct136_3_6
                    else if docs == none then .needsEvidence
                    else .amendmentRequestCompliantValidFromNewIssuanceDatePct136_3_8, due⟩
  | .productTypeChangePct136_3_6_c receipt filed docs =>
      match receipt with
      | none =>
          .value ⟨if docs == some false then .amendmentRequestMissingDocumentsPct136_3_6 else .needsEvidence,
            .undeterminedNeedsDates⟩
      | some receiptDay =>
          let latest := latestDayBefore receiptDay 30
          .value ⟨if docs == some false then .amendmentRequestMissingDocumentsPct136_3_6
            else match filed with
              | none => .needsEvidence
              | some filedDay =>
                  if filedDay > latest then .amendmentRequestLatePct136_3_6
                  else if docs == none then .needsEvidence
                  else .amendmentRequestCompliantValidFromNewIssuanceDatePct136_3_8, .determined latest⟩
  | .unknown => .value ⟨.needsEvidence, .undeterminedNeedsDates⟩

private def issuedStatus : Art414_6HolderKind → Art414_6To7OutcomeStatus
  | .regularCertifiedConsigneeUnlimitedPct136_3_2 => .issuedValidUnlimitedFromIssuanceDateArt414_6_4
  | .occasionalCertifiedConsignee12MonthsArt414_6_5 => .issuedValid12MonthsFromIssuanceDateArt414_6_5
  | .endUserAuthorizationHolderPct136_3_3 => .issuedValidWhileEndUserAuthActivePct136_3_3
  | .unknown => .needsEvidence

/-- `Art. 414^6(1)-(5)`. Customs must issue expressly within 30 days of the complete dossier; silence approves nothing.
    A late attestation is still valid from its issuance date, so lateness is reported beside validity. -/
private def evalInitialIssuance (holderKind : Art414_6HolderKind) (dossier issued : Option Day)
    (tacit elements : Option Bool) : Verdict Art414_6To7ProcedureResult :=
  let dueVerdict := dossier.map (addCalendarDaysRolledVerdict · 30)
  let due := match dueVerdict with
    | none => .undeterminedNeedsDates
    | some v => statutoryDay v
  match issued with
  | none =>
      if elements == some false then
        .value ⟨.deficientMissingArt414_6_3MandatoryElements, .undeterminedNeedsDates, due, .notApplicable, .notApplicable, []⟩
      else if tacit == some true then
        .value ⟨.rejectedNoTacitApprovalArt414_6_2, .notApplicable, due, .notApplicable, .notApplicable, []⟩
      else match dueVerdict with
        | none => .value ⟨.needsEvidence, .undeterminedNeedsDates, due, .notApplicable, .notApplicable, []⟩
        | some v => Core.Verdict.bind v fun dueDay =>
            .value ⟨.awaitingExpressIssuanceArt414_6_1_2, .notApplicable, .determined dueDay, .notApplicable, .notApplicable, []⟩
  | some issuedDay =>
      if tacit == some true || (dossier.map (fun d => decide (issuedDay < d))) == some true then
        .value ⟨.conflictingFacts, .undeterminedNeedsDates, .undeterminedNeedsDates, .notApplicable, .notApplicable, []⟩
      else
        let timeliness := match due with
          | .determined dueDay =>
              if issuedDay ≤ dueDay then .issuedWithin30DayTermArt414_6_1 else .issuedAfter30DayTermArt414_6_1
          | .outsideHolidayCalendar2025_2032 => .outsideHolidayCalendar2025_2032
          | _ => .undeterminedNeedsDates
        let outcome :=
          if elements == some false then .deficientMissingArt414_6_3MandatoryElements
          else if tacit == none || elements == none then .needsEvidence
          else issuedStatus holderKind
        let anniversary := if outcome == .issuedValid12MonthsFromIssuanceDateArt414_6_5
          then .determined (addMonthsToDay issuedDay 12) else .notApplicable
        .value ⟨outcome, timeliness, due, anniversary, .notApplicable, []⟩

private def withoutDates (status : Art414_6To7OutcomeStatus) : Art414_6To7ProcedureResult :=
  ⟨status, .notApplicable, .notApplicable, .notApplicable, .notApplicable, []⟩

/-- `Art. 414^6(1)-(8), 414^7(1)-(2)` & `HG 1/2016 pct. 136^3-136^4`: Evaluates the 30-day issuance term
    without tacit approval, mandatory Art. 414^6(3) elements, regular vs 12-month occasional vs
    end-user validity, ex officio prior-notice amendments, on-request amendment terms and enclosures,
    and written reasoned rejection appealable under Title VIII CPF. -/
def evalArt414s6To414s7IssuanceAmendmentAndRejection (f : Art414_6To7ProcedureFacts) :
    Verdict Art414_6To7ProcedureResult :=
  let vRes : Verdict Art414_6To7ProcedureResult :=
    match f.action with
    | .initialIssuanceArt414_6_1_to_5 holderKind dossier issued tacit elements =>
        evalInitialIssuance holderKind dossier issued tacit elements
    | .exOfficioAmendmentArt414_6_6_7 noticeGiven =>
        .value (withoutDates (match noticeGiven with
          | some true => .exOfficioAmendmentPermittedPreservesInitialValidityDatePct136_3_5
          | some false => .blockedExOfficioRequiresPriorNoticeAndReasonsArt414_6_7
          | none => .needsEvidence))
    | .amendmentOnRequestArt414_6_6_8 request =>
        Core.Verdict.bind (evalAmendmentRequest request) fun a =>
          .value { withoutDates a.outcomeStatus with amendmentFilingDeadline := a.filingDeadline }
    | .rejectionDecisionArt414_7 writtenWithReasons =>
        .value (withoutDates (match writtenWithReasons with
          | some true => .rejectionCommunicatedAppealableUnderTitleViiiCpfArt414_7_2
          | some false => .rejectionDefectiveMustCommunicateInWritingWithReasonsArt414_7_1
          | none => .needsEvidence))
  Core.Verdict.bind vRes fun res =>
    .value { res with
      missingFacts :=
        match f.action with
        | .initialIssuanceArt414_6_1_to_5 holderKind dossier issued tacit elements =>
            let bodyMissing : List FactKey :=
              if issued.isNone then
                if res.outcomeStatus == .needsEvidence || elements == some true then
                  [FactKey.inputFact "f_action_initial_issuance_art414_6_1_to_5_issuance_date" []]
                else []
              else if res.outcomeStatus == .needsEvidence then
                (if holderKind == .unknown then [FactKey.inputFact "f_action_initial_issuance_art414_6_1_to_5_holder_kind" []] else []) ++
                missingIfNone (.inputFact "f_action_initial_issuance_art414_6_1_to_5_relying_on_tacit_approval_art414_6_2" []) tacit ++
                missingIfNone (.inputFact "f_action_initial_issuance_art414_6_1_to_5_all_six_mandatory_elements_present_art414_6_3" []) elements
              else []
            let dossierMissing : List FactKey :=
              if res.issuanceDeadline == .undeterminedNeedsDates then
                missingIfNone (.inputFact "f_action_initial_issuance_art414_6_1_to_5_complete_dossier_date" []) dossier
              else []
            bodyMissing ++ dossierMissing
        | .exOfficioAmendmentArt414_6_6_7 noticeGiven =>
            if res.outcomeStatus == .needsEvidence then
              missingIfNone (.inputFact "f_action_ex_officio_amendment_art414_6_6_7_prior_notice_with_reasons_given_art414_6_7" []) noticeGiven
            else []
        | .amendmentOnRequestArt414_6_6_8 request =>
            if res.outcomeStatus == .needsEvidence then
              match request with
              | .unknown => [FactKey.inputFact "f_action_amendment_on_request_art414_6_6_8_request_kind" []]
              | .draftingErrorCorrectionPct136_3_6 => []
              | .newReceptionLocationPct136_3_6_a proof =>
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_6_6_8_request_kind_new_reception_location_pct136_3_6_a_has_title_and_trade_register_proof" []) proof
              | .holderIdentificationChangePct136_3_6_b reg filed docs =>
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_6_6_8_request_kind_holder_identification_change_pct136_3_6_b_change_registration_date" []) reg ++
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_6_6_8_request_kind_holder_identification_change_pct136_3_6_b_request_filing_date" []) filed ++
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_6_6_8_request_kind_holder_identification_change_pct136_3_6_b_has_addendum_and_trade_register_certificates" []) docs
              | .productTypeChangePct136_3_6_c rec filed docs =>
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_6_6_8_request_kind_product_type_change_pct136_3_6_c_planned_receipt_date" []) rec ++
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_6_6_8_request_kind_product_type_change_pct136_3_6_c_request_filing_date" []) filed ++
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_6_6_8_request_kind_product_type_change_pct136_3_6_c_has_product_list_with_codes_and_annual_estimate" []) docs
            else []
        | .rejectionDecisionArt414_7 writtenWithReasons =>
            if res.outcomeStatus == .needsEvidence then
              missingIfNone (.inputFact "f_action_rejection_decision_art414_7_written_reasoned_decision_communicated_art414_7_1" []) writtenWithReasons
            else [] }

/-!
## 3. Article 414^8 — Ongoing Certified Consignee Obligations, 24h Control Hold & Undeclared-Location Ban
Covers `Art. 414^8(1)-(3)` + `HG 1/2016 pct. 136^5` + `CPF Art. 75`.
-/

inductive Art414_8ParticularsChange where
  | unchanged
  | changedNoApplicationFiled
  | changedApplicationFiled (request : Art414_6AmendmentRequestKind)
  | unknown
  deriving Repr, DecidableEq

structure Art414_8ObligationsFacts where
  guaranteePostedBeforeDispatchArt414_8_1_a : Option Bool
  receivedGoodsRecordedInAccountsArt414_8_1_b : Option Bool
  movementEndDate : Option Day
  excisePaymentDate : Option Day
  customsNotifiedAndGoodsRetained24hForControlArt414_8_1_d : Option Bool
  continuousArt414_5ComplianceArt414_8_1_e : Option Bool
  attestationParticularsArt414_8_2 : Art414_8ParticularsChange
  receivingAtUndeclaredNewLocationArt414_8_3 : Option Bool
  deriving Repr, DecidableEq

inductive Art414_8ComplianceStatus where
  | compliantArt414_8
  | breachReceivingAtUndeclaredNewLocationArt414_8_3
  | breachMissingPreDispatchGuaranteeOrRecordsArt414_8_1_a_b
  | breachLateExcisePaymentArt414_8_1_c
  | breachRefusedControlOrUnder24hHoldArt414_8_1_d
  | breachLostArt414_5ConditionsArt414_8_1_e
  | breachMissingAmendmentApplicationOnDataChangeArt414_8_2
  | breachAmendmentApplicationLateOrIncompletePct136_5_4
  | conflictingAmendmentDates
  | needsEvidence
  deriving Repr, DecidableEq

structure Art414_8ObligationsResult where
  complianceStatus : Art414_8ComplianceStatus
  excisePaymentDeadline : Art414StatutoryDay
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- `Art. 414^8(2)` & `HG pct. 136^5(4)`: a change in the attestation data needs a request that meets `pct. 136^3(6)`.
    Correcting a drafting error is a different request and does not report a change. -/
private def evalArt414_8_2 : Art414_8ParticularsChange → Verdict Art414_8ComplianceStatus
  | .unchanged => .value .compliantArt414_8
  | .changedNoApplicationFiled
  | .changedApplicationFiled .draftingErrorCorrectionPct136_3_6 =>
      .value .breachMissingAmendmentApplicationOnDataChangeArt414_8_2
  | .changedApplicationFiled request =>
      Core.Verdict.bind (evalAmendmentRequest request) fun a => .value (match a.outcomeStatus with
        | .amendmentRequestCompliantValidFromNewIssuanceDatePct136_3_8 => .compliantArt414_8
        | .amendmentRequestLatePct136_3_6
        | .amendmentRequestMissingDocumentsPct136_3_6 => .breachAmendmentApplicationLateOrIncompletePct136_5_4
        | .conflictingFacts => .conflictingAmendmentDates
        | _ => .needsEvidence)
  | .unknown => .value .needsEvidence

/-- First breach that the stated facts prove. None of these needs a date outside the holiday table. -/
private def provenBreachArt414_8 (f : Art414_8ObligationsFacts) (due : Art414StatutoryDay) :
    Option Art414_8ComplianceStatus :=
  if f.receivingAtUndeclaredNewLocationArt414_8_3 == some true then
    some .breachReceivingAtUndeclaredNewLocationArt414_8_3
  else if f.guaranteePostedBeforeDispatchArt414_8_1_a == some false ||
          f.receivedGoodsRecordedInAccountsArt414_8_1_b == some false then
    some .breachMissingPreDispatchGuaranteeOrRecordsArt414_8_1_a_b
  else if (match due, f.excisePaymentDate with
           | .determined dueDay, some paidDay => decide (paidDay > dueDay)
           | _, _ => false) then
    some .breachLateExcisePaymentArt414_8_1_c
  else if f.customsNotifiedAndGoodsRetained24hForControlArt414_8_1_d == some false then
    some .breachRefusedControlOrUnder24hHoldArt414_8_1_d
  else if f.continuousArt414_5ComplianceArt414_8_1_e == some false then
    some .breachLostArt414_5ConditionsArt414_8_1_e
  else match evalArt414_8_2 f.attestationParticularsArt414_8_2 with
    | .value .compliantArt414_8 | .value .needsEvidence => none
    | .value status => some status
    | _ => none

private def missingEvidenceArt414_8 (f : Art414_8ObligationsFacts) : Bool :=
  f.receivingAtUndeclaredNewLocationArt414_8_3 == none ||
  f.guaranteePostedBeforeDispatchArt414_8_1_a == none ||
  f.receivedGoodsRecordedInAccountsArt414_8_1_b == none ||
  f.customsNotifiedAndGoodsRetained24hForControlArt414_8_1_d == none ||
  f.continuousArt414_5ComplianceArt414_8_1_e == none ||
  f.movementEndDate == none || f.excisePaymentDate == none ||
  (match evalArt414_8_2 f.attestationParticularsArt414_8_2 with
    | .value .needsEvidence => true
    | _ => false)

/-- `Art. 414^8(1)-(3)` & `HG 1/2016 pct. 136^5`: Evaluates all five cumulative certified consignee
    duties (pre-dispatch guarantee, receipt booking, next-working-day payment, customs notice + 24-hour
    retention for control, and ongoing Art. 414^5 compliance), the Art. 414^8(2) amendment duty with its
    pct. 136^3(6) terms and enclosures, and the Art. 414^8(3) ban on receiving at undeclared locations.
    Only a finding of full compliance depends on the holiday table. -/
def evalArt414s8OngoingObligationsAndLocations (f : Art414_8ObligationsFacts) :
    Verdict Art414_8ObligationsResult :=
  let dueVerdict := f.movementEndDate.map (fun endDay => evalNextWorkingDayVerdict (endDay + 1))
  let due := match dueVerdict with
    | none => .undeterminedNeedsDates
    | some v => statutoryDay v
  let vRes : Verdict Art414_8ObligationsResult :=
    match provenBreachArt414_8 f due with
    | some breach => .value ⟨breach, due, []⟩
    | none =>
        if missingEvidenceArt414_8 f then .value ⟨.needsEvidence, due, []⟩
        else
          Core.Verdict.bind (evalArt414_8_2 f.attestationParticularsArt414_8_2) fun _ =>
            Core.Verdict.bind (dueVerdict.getD (.blocked (.missing [.historicalText 139 1]))) fun dueDay =>
              .value ⟨.compliantArt414_8, .determined dueDay, []⟩
  Core.Verdict.bind vRes fun res =>
    .value { res with
      missingFacts :=
        if res.complianceStatus == .needsEvidence then
          let changeMissing : List FactKey :=
            match f.attestationParticularsArt414_8_2 with
            | .unknown => [FactKey.inputFact "f_attestation_particulars_art414_8_2" []]
            | .unchanged | .changedNoApplicationFiled => []
            | .changedApplicationFiled req =>
                match req with
                | .unknown => [FactKey.inputFact "f_attestation_particulars_art414_8_2_changed_application_filed_request" []]
                | .draftingErrorCorrectionPct136_3_6 => []
                | .newReceptionLocationPct136_3_6_a proof =>
                    missingIfNone (.inputFact "f_attestation_particulars_art414_8_2_changed_application_filed_request_new_reception_location_pct136_3_6_a_has_title_and_trade_register_proof" []) proof
                | .holderIdentificationChangePct136_3_6_b reg filed docs =>
                    missingIfNone (.inputFact "f_attestation_particulars_art414_8_2_changed_application_filed_request_holder_identification_change_pct136_3_6_b_change_registration_date" []) reg ++
                    missingIfNone (.inputFact "f_attestation_particulars_art414_8_2_changed_application_filed_request_holder_identification_change_pct136_3_6_b_request_filing_date" []) filed ++
                    missingIfNone (.inputFact "f_attestation_particulars_art414_8_2_changed_application_filed_request_holder_identification_change_pct136_3_6_b_has_addendum_and_trade_register_certificates" []) docs
                | .productTypeChangePct136_3_6_c rec filed docs =>
                    missingIfNone (.inputFact "f_attestation_particulars_art414_8_2_changed_application_filed_request_product_type_change_pct136_3_6_c_planned_receipt_date" []) rec ++
                    missingIfNone (.inputFact "f_attestation_particulars_art414_8_2_changed_application_filed_request_product_type_change_pct136_3_6_c_request_filing_date" []) filed ++
                    missingIfNone (.inputFact "f_attestation_particulars_art414_8_2_changed_application_filed_request_product_type_change_pct136_3_6_c_has_product_list_with_codes_and_annual_estimate" []) docs
          missingIfNone (.inputFact "f_receiving_at_undeclared_new_location_art414_8_3" []) f.receivingAtUndeclaredNewLocationArt414_8_3 ++
          missingIfNone (.inputFact "f_guarantee_posted_before_dispatch_art414_8_1_a" []) f.guaranteePostedBeforeDispatchArt414_8_1_a ++
          missingIfNone (.inputFact "f_received_goods_recorded_in_accounts_art414_8_1_b" []) f.receivedGoodsRecordedInAccountsArt414_8_1_b ++
          missingIfNone (.inputFact "f_movement_end_date" []) f.movementEndDate ++
          missingIfNone (.inputFact "f_excise_payment_date" []) f.excisePaymentDate ++
          missingIfNone (.inputFact "f_customs_notified_and_goods_retained24h_for_control_art414_8_1_d" []) f.customsNotifiedAndGoodsRetained24hForControlArt414_8_1_d ++
          missingIfNone (.inputFact "f_continuous_art414_5_compliance_art414_8_1_e" []) f.continuousArt414_5ComplianceArt414_8_1_e ++
          changeMissing
        else [] }

/-!
## 4. Article 414^9 — Non-Transferability of Certified Consignee Attestations (`supported`)
Covers `Art. 414^9(1)-(2)`. Purely self-contained statutory prohibition with zero external assumptions.
-/

inductive Art414_9TransferScenario where
  | sameNamedHolderRetainsAttestation
  | transferToAnotherPersonArt414_9_1
  | saleOfReceptionSiteToNewOwnerArt414_9_2
  deriving Repr, DecidableEq

structure Art414_9TransferFacts where
  scenario : Art414_9TransferScenario
  deriving Repr, DecidableEq

inductive Art414_9TransferStatus where
  | validOnlyForNamedHolderArt414_9_1
  | transferProhibitedAttestationsNonTransferableArt414_9_1
  | transferProhibitedUponSiteSaleNewOwnerMustRegisterArt414_9_2
  deriving Repr, DecidableEq

structure Art414_9TransferResult where
  transferStatus : Art414_9TransferStatus
  deriving Repr, DecidableEq

/-- `Art. 414^9(1)-(2)`: Deterministic statutory rule enforcing that certified consignee attestations
    are issued strictly to named holders, are non-transferable, and do not transfer to the new owner
    when the reception site is sold. -/
def evalArt414s9NonTransferability (f : Art414_9TransferFacts) : Verdict Art414_9TransferResult :=
  match f.scenario with
  | .sameNamedHolderRetainsAttestation => .value ⟨.validOnlyForNamedHolderArt414_9_1⟩
  | .transferToAnotherPersonArt414_9_1 => .value ⟨.transferProhibitedAttestationsNonTransferableArt414_9_1⟩
  | .saleOfReceptionSiteToNewOwnerArt414_9_2 => .value ⟨.transferProhibitedUponSiteSaleNewOwnerMustRegisterArt414_9_2⟩

/-!
## 5. Article 414^10 — Revocation Grounds, 60-Day Voluntary Surrender Notice, Service & Appeal
Covers `Art. 414^10(1), (2), (4), (4^1)` + `CPF Art. 47(8)-(10)`, `Title VIII CPF`. (`(3),(5)` repealed.)
-/

inductive Art414_10RevocationGround where
  | breachOfArt414_8RequirementsArt414_10_1_a
  | exciseArrearsOverdueArt414_10_1_b (daysOverdue : Option Nat)
  | voluntarySurrenderArt414_10_1_c (noticeDate : Option Day) (intendedSurrenderDate : Option Day)
  | noRevocationGroundPresent
  | unknown
  deriving Repr, DecidableEq

inductive Art414_10ServiceMethod where
  | anafSpvElectronicService (communicationDate : Option Day)
  | fiscalDomicileDeliveryCpf47 (communicationDate : Option Day)
  | refusedOrAbsentDoorPostingCpf47_9 (postingDate : Option Day)
  | notYetCommunicated
  | unknown
  deriving Repr, DecidableEq

structure Art414_10RevocationFacts where
  ground : Art414_10RevocationGround
  serviceMethod : Art414_10ServiceMethod
  deriving Repr, DecidableEq

inductive Art414_10RevocationStatus where
  | revocableBreachArt414_8Art414_10_1_a
  | revocableExciseArrearsOver30DaysArt414_10_1_b
  | notRevocableArrearsNotOver30DaysArt414_10_1_b
  | voluntarySurrenderNoticeTimelyAtLeast60DaysArt414_10_2
  | voluntarySurrenderNoticeShortOf60DaysArt414_10_2
  | noRevocationGround
  | conflictingDates
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art414_10EffectiveDay where
  | determined (day : Day)
  | notEffectiveUntilCommunicatedArt414_10_4_1
  | undeterminedNeedsServiceDate
  deriving Repr, DecidableEq

inductive Art414_10AppealRightStatus where
  | appealableUnderTitleViiiCpfArt414_10_4
  | noDecisionCommunicatedYet
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art414_10RevocationResult where
  revocationStatus : Art414_10RevocationStatus
  revocationEffectiveDay : Art414_10EffectiveDay
  appealRight : Art414_10AppealRightStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- `Art. 414^10(4^1)`: the communication day. A notice posted on the door counts on the posting day after either a
    refusal or an absence, which displaces the 15-day term of CPF Art. 47(11). -/
private def serviceDay : Art414_10ServiceMethod → Option Day
  | .anafSpvElectronicService d | .fiscalDomicileDeliveryCpf47 d | .refusedOrAbsentDoorPostingCpf47_9 d => d
  | _ => none

private def resolveEffectiveDay (m : Art414_10ServiceMethod) : Art414_10EffectiveDay :=
  match serviceDay m with
  | some d => .determined d
  | none => if m == .notYetCommunicated then .notEffectiveUntilCommunicatedArt414_10_4_1
      else .undeterminedNeedsServiceDate

private def resolveAppeal (m : Art414_10ServiceMethod) : Art414_10AppealRightStatus :=
  if (serviceDay m).isSome then .appealableUnderTitleViiiCpfArt414_10_4
  else if m == .notYetCommunicated then .noDecisionCommunicatedYet
  else .undeterminedNeedsEvidence

/-- Whether the decision is dated before the surrender notice that prompted it. -/
private def servedBeforeNotice (f : Art414_10RevocationFacts) : Bool :=
  match f.ground, serviceDay f.serviceMethod with
  | .voluntarySurrenderArt414_10_1_c (some noticeDay) _, some servedDay => decide (servedDay < noticeDay)
  | _, _ => false

/-- `Art. 414^10(1)-(2)`: whether the stated ground allows revocation and whether a surrender notice leaves 60 days. -/
private def resolveGround (f : Art414_10RevocationFacts) : Art414_10RevocationStatus :=
  match f.ground with
  | .noRevocationGroundPresent => .noRevocationGround
  | .unknown => .needsEvidence
  | .breachOfArt414_8RequirementsArt414_10_1_a => .revocableBreachArt414_8Art414_10_1_a
  | .exciseArrearsOverdueArt414_10_1_b none => .needsEvidence
  | .exciseArrearsOverdueArt414_10_1_b (some days) =>
      if days > 30 then .revocableExciseArrearsOver30DaysArt414_10_1_b
      else .notRevocableArrearsNotOver30DaysArt414_10_1_b
  | .voluntarySurrenderArt414_10_1_c (some noticeDay) (some surrenderDay) =>
      if surrenderDay < noticeDay || servedBeforeNotice f then .conflictingDates
      else if noticeDay ≤ latestDayBefore surrenderDay 60 then
        .voluntarySurrenderNoticeTimelyAtLeast60DaysArt414_10_2
      else .voluntarySurrenderNoticeShortOf60DaysArt414_10_2
  | .voluntarySurrenderArt414_10_1_c _ _ => .needsEvidence

/-- `Art. 414^10(1), (2), (4), (4^1)`: Evaluates revocation grounds (Art. 414^8 breach, excise
    arrears strictly > 30 days overdue, or voluntary surrender with at least 60 days' prior notice),
    the day the decision takes effect, and Title VIII CPF appealability. Effect and appeal follow from the
    communicated decision, even when the ground behind it is missing, because that is the decision to contest. -/
def evalArt414s10RevocationNoticeAndService (f : Art414_10RevocationFacts) :
    Verdict Art414_10RevocationResult :=
  let service := if servedBeforeNotice f then .unknown else f.serviceMethod
  let revStatus := resolveGround f
  let effDay := resolveEffectiveDay service
  let appeal := resolveAppeal service
  let groundMissing : List FactKey :=
    if revStatus == .needsEvidence then
      match f.ground with
      | .unknown => [FactKey.inputFact "f_ground" []]
      | .exciseArrearsOverdueArt414_10_1_b days =>
          missingIfNone (.inputFact "f_ground_excise_arrears_overdue_art414_10_1_b_days_overdue" []) days
      | .voluntarySurrenderArt414_10_1_c notice surrender =>
          missingIfNone (.inputFact "f_ground_voluntary_surrender_art414_10_1_c_notice_date" []) notice ++
          missingIfNone (.inputFact "f_ground_voluntary_surrender_art414_10_1_c_intended_surrender_date" []) surrender
      | _ => []
    else []
  let serviceMissing : List FactKey :=
    if effDay == .undeterminedNeedsServiceDate then
      match f.serviceMethod with
      | .unknown => [FactKey.inputFact "f_service_method" []]
      | .anafSpvElectronicService d =>
          missingIfNone (.inputFact "f_service_method_anaf_spv_electronic_service_communication_date" []) d
      | .fiscalDomicileDeliveryCpf47 d =>
          missingIfNone (.inputFact "f_service_method_fiscal_domicile_delivery_cpf47_communication_date" []) d
      | .refusedOrAbsentDoorPostingCpf47_9 d =>
          missingIfNone (.inputFact "f_service_method_refused_or_absent_door_posting_cpf47_9_posting_date" []) d
      | .notYetCommunicated => []
    else []
  .value ⟨revStatus, effDay, appeal, groundMissing ++ serviceMissing⟩

/-!
## 6. Universal Lean Kernel Proofs (`∀`) & Concrete Regressions
-/

/-- **U1 (`Art. 414^3(2)`, `Art. 414^4(1)`)**: the evaluator permits dispatch only to someone who holds both the
    state-budget payment document and a valid attestation, and who is not an Art. 413 private individual. -/
theorem art414_3_2_dispatch_permitted_only_with_document_and_attestation
    (f : Art414_2To5RegistrationFacts) (reg : Art414_2To5RegistrationStatus) (op : Art414_4OperationStatus)
    (mf : List FactKey)
    (h : evalArt414s2To414s5RegistrationAndDispatch f =
      .value ⟨reg, op, .dispatchPermittedExcisePaymentDocumentHeldArt414_3_2, mf⟩) :
    f.holdsStateBudgetExcisePaymentDocForDispatchQtyArt414_3_2 = some true ∧
    f.holdsValidAttestationArt414_4_1 = some true ∧
    f.applicantCategory ≠ .privateIndividualOwnUseArt413 := by
  obtain ⟨cat, filed, att, loc, bulk, tanks, arrears, guar, sys, intends, doc⟩ := f
  simp only [evalArt414s2To414s5RegistrationAndDispatch, Verdict.value.injEq,
    Art414_2To5RegistrationResult.mk.injEq] at h
  have hd := h.2.2.1
  revert hd
  rcases intends with _ | _ | _ <;> rcases doc with _ | _ | _ <;> rcases att with _ | _ | _ <;>
    cases cat <;> simp [resolveArt414_3Dispatch]

/-- **U2 (`Art. 414^5(4)`)**: overdue excise arrears reject every filed application, on every registration track. -/
theorem art414_5_4_overdue_arrears_mandates_rejection
    (f : Art414_2To5RegistrationFacts)
    (hFiled : f.applicationFiledAtTerritorialCustomsArt414_4_3 = some true)
    (hArrears : f.noOverdueExciseArrearsArt414_5_3_b = some false)
    (hPrivate : f.applicantCategory ≠ .privateIndividualOwnUseArt413)
    (hKnown : f.applicantCategory ≠ .unknown) :
    ∃ op disp mf, evalArt414s2To414s5RegistrationAndDispatch f =
      .value ⟨.mustRejectApplicationMissingArt414_5ConditionsArt414_5_4, op, disp, mf⟩ := by
  simp [evalArt414s2To414s5RegistrationAndDispatch, resolveRegistration, hFiled, hArrears, hPrivate, hKnown]

/-- **U3 (`Art. 414^6(1), CPC Art. 181(1) pct. 2`)**: the 30-day term is 30 free days for every start day. -/
theorem art414_6_1_term_is_thirty_free_days (d : Day) :
    addCalendarDaysRolledVerdict d 30 = evalNextWorkingDayVerdict (d + 31) := by
  have h : ∀ a : Int, a + 30 + 1 = a + 31 := by intro a; omega
  exact congrArg evalNextWorkingDayVerdict (h d)

/-- **U4 (`Art. 414^6(2)`)**: silence never approves a registration, whatever the holder kind or filing date. -/
theorem art414_6_2_tacit_approval_universally_excluded
    (hk : Art414_6HolderKind) (dossier : Option Day) :
    ∃ due mf, evalArt414s6To414s7IssuanceAmendmentAndRejection
      ⟨.initialIssuanceArt414_6_1_to_5 hk dossier none (some true) none⟩ =
      .value ⟨.rejectedNoTacitApprovalArt414_6_2, .notApplicable, due, .notApplicable, .notApplicable, mf⟩ :=
  ⟨_, _, rfl⟩

/-- **U5 (`Art. 414^6(1), (4)`)**: an attestation dated before the complete dossier is never certified valid. -/
theorem art414_6_issuance_before_dossier_is_a_conflict
    (hk : Art414_6HolderKind) (dossier issued : Day) (tacit elements : Option Bool) (h : issued < dossier) :
    evalArt414s6To414s7IssuanceAmendmentAndRejection
      ⟨.initialIssuanceArt414_6_1_to_5 hk (some dossier) (some issued) tacit elements⟩ =
      .value ⟨.conflictingFacts, .undeterminedNeedsDates, .undeterminedNeedsDates, .notApplicable, .notApplicable, []⟩ := by
  simp [evalArt414s6To414s7IssuanceAmendmentAndRejection, evalInitialIssuance, Core.Verdict.bind, h, missingIfNone]

/-- **U6 (`Art. 414^8(3)`)**: receiving excisable goods at an undeclared new location is a breach for every other
    fact, including a movement date outside the holiday table. -/
theorem art414_8_3_undeclared_location_always_breach
    (f : Art414_8ObligationsFacts) (h : f.receivingAtUndeclaredNewLocationArt414_8_3 = some true) :
    ∃ due, evalArt414s8OngoingObligationsAndLocations f =
      .value ⟨.breachReceivingAtUndeclaredNewLocationArt414_8_3, due, []⟩ := by
  simp [evalArt414s8OngoingObligationsAndLocations, provenBreachArt414_8, Core.Verdict.bind, h]

/-- **U7 (`Art. 414^9(1)-(2)`)**: Certified consignee attestations are universally non-transferable,
    both directly and upon sale of the reception site. -/
theorem art414_9_non_transferability_universal :
    evalArt414s9NonTransferability ⟨.transferToAnotherPersonArt414_9_1⟩ =
      .value ⟨.transferProhibitedAttestationsNonTransferableArt414_9_1⟩ ∧
    evalArt414s9NonTransferability ⟨.saleOfReceptionSiteToNewOwnerArt414_9_2⟩ =
      .value ⟨.transferProhibitedUponSiteSaleNewOwnerMustRegisterArt414_9_2⟩ := by
  exact ⟨rfl, rfl⟩

/-- **U8 (`Art. 414^10(1)(b)`)**: arrears allow revocation exactly when they are more than 30 days overdue. -/
theorem art414_10_arrears_threshold (days : Nat) (m : Art414_10ServiceMethod) :
    ∃ mf, evalArt414s10RevocationNoticeAndService ⟨.exciseArrearsOverdueArt414_10_1_b (some days), m⟩ =
      .value ⟨if days > 30 then .revocableExciseArrearsOver30DaysArt414_10_1_b
        else .notRevocableArrearsNotOver30DaysArt414_10_1_b, resolveEffectiveDay m, resolveAppeal m, mf⟩ := by
  by_cases h : days > 30 <;> simp [evalArt414s10RevocationNoticeAndService, resolveGround, servedBeforeNotice, h]

/-- **U9 (`Art. 414^10(2)`)**: before any decision is communicated, a surrender notice is timely exactly when 60 full
    days lie between the notice and the surrender. -/
theorem art414_10_2_surrender_notice_threshold (noticeDay surrenderDay : Day) (h : noticeDay ≤ surrenderDay) :
    evalArt414s10RevocationNoticeAndService
      ⟨.voluntarySurrenderArt414_10_1_c (some noticeDay) (some surrenderDay), .notYetCommunicated⟩ =
      .value ⟨if noticeDay + 61 ≤ surrenderDay then .voluntarySurrenderNoticeTimelyAtLeast60DaysArt414_10_2
        else .voluntarySurrenderNoticeShortOf60DaysArt414_10_2,
        .notEffectiveUntilCommunicatedArt414_10_4_1, .noDecisionCommunicatedYet, []⟩ := by
  have hlt : ¬ surrenderDay < noticeDay := Int.not_lt.mpr h
  have shift : ∀ a b : Int, (a ≤ b - 60 - 1) ↔ (a + 61 ≤ b) := by intro a b; omega
  have hiff := shift noticeDay surrenderDay
  by_cases hn : noticeDay + 61 ≤ surrenderDay <;>
    simp [evalArt414s10RevocationNoticeAndService, resolveGround, servedBeforeNotice, serviceDay, resolveEffectiveDay,
      resolveAppeal, latestDayBefore, hlt, hiff, hn]

/-- **U10 (`Art. 414^10(4)`)**: no ground makes an uncommunicated revocation effective or appealable. -/
theorem art414_10_4_no_appeal_before_communication (g : Art414_10RevocationGround) :
    ∃ mf, evalArt414s10RevocationNoticeAndService ⟨g, .notYetCommunicated⟩ =
      .value ⟨resolveGround ⟨g, .notYetCommunicated⟩, .notEffectiveUntilCommunicatedArt414_10_4_1,
        .noDecisionCommunicatedYet, mf⟩ := by
  have h : servedBeforeNotice ⟨g, .notYetCommunicated⟩ = false := by
    rcases g with _ | _ | ⟨_ | _, _⟩ | _ | _ <;> rfl
  simp [evalArt414s10RevocationNoticeAndService, h, resolveEffectiveDay, resolveAppeal, serviceDay]

/-- Kernel-checked concrete regressions across terms, the 12-month anniversary and the 60-day surrender notice. -/
theorem art414s2_414s10_checks :
    -- 1. Art. 414^6(1): 30 free days from 2026-06-01 end on Thursday 2026-07-02.
    (addCalendarDaysRolledVerdict (ymd 2026 6 1) 30 = .value (ymd 2026 7 2)) ∧
    -- 2. From 2026-04-30 the term ends on Sunday 2026-05-31 and rolls over the 1 June holiday to 2026-06-02.
    (addCalendarDaysRolledVerdict (ymd 2026 4 30) 30 = .value (ymd 2026 6 2)) ∧
    -- 3. Art. 414^6(5): occasional attestation issued 2026-03-15, 12-month anniversary 2027-03-15.
    (evalArt414s6To414s7IssuanceAmendmentAndRejection
      ⟨.initialIssuanceArt414_6_1_to_5 .occasionalCertifiedConsignee12MonthsArt414_6_5 (some (ymd 2026 3 2))
        (some (ymd 2026 3 15)) (some false) (some true)⟩ =
      .value ⟨.issuedValid12MonthsFromIssuanceDateArt414_6_5, .issuedWithin30DayTermArt414_6_1,
        .determined (ymd 2026 4 2), .determined (ymd 2027 3 15), .notApplicable, []⟩) ∧
    -- 4. HG pct. 136^3(6)(b): identification change registered 2026-06-01, request filed on the last day 2026-07-02.
    (evalArt414s6To414s7IssuanceAmendmentAndRejection
      ⟨.amendmentOnRequestArt414_6_6_8 (.holderIdentificationChangePct136_3_6_b (some (ymd 2026 6 1))
        (some (ymd 2026 7 2)) (some true))⟩ =
      .value ⟨.amendmentRequestCompliantValidFromNewIssuanceDatePct136_3_8, .notApplicable, .notApplicable,
        .notApplicable, .determined (ymd 2026 7 2), []⟩) ∧
    -- 5. Art. 414^8(1)(c): movement ended 2026-06-12 (Fri) -> next working day 2026-06-15 (Mon)
    (evalArt414s8OngoingObligationsAndLocations
      ⟨some true, some true, some (ymd 2026 6 12), some (ymd 2026 6 15), some true, some true, .unchanged, some false⟩ =
      .value ⟨.compliantArt414_8, .determined (ymd 2026 6 15), []⟩) ∧
    -- 6. Art. 414^10(2): notice 2026-04-01 leaves 60 full days before a surrender on 2026-06-01.
    (evalArt414s10RevocationNoticeAndService
      ⟨.voluntarySurrenderArt414_10_1_c (some (ymd 2026 4 1)) (some (ymd 2026 6 1)),
       .anafSpvElectronicService (some (ymd 2026 6 1))⟩ =
      .value ⟨.voluntarySurrenderNoticeTimelyAtLeast60DaysArt414_10_2, .determined (ymd 2026 6 1),
              .appealableUnderTitleViiiCpfArt414_10_4, []⟩) ∧
    -- 7. The same notice is short for a surrender one day earlier, and a served decision stays appealable.
    (evalArt414s10RevocationNoticeAndService
      ⟨.voluntarySurrenderArt414_10_1_c (some (ymd 2026 4 1)) (some (ymd 2026 5 31)),
       .anafSpvElectronicService (some (ymd 2026 5 31))⟩ =
      .value ⟨.voluntarySurrenderNoticeShortOf60DaysArt414_10_2, .determined (ymd 2026 5 31),
              .appealableUnderTitleViiiCpfArt414_10_4, []⟩) := by
  decide +kernel

theorem art414s2_414s10_missing_facts_checks :
    (evalArt414s6To414s7IssuanceAmendmentAndRejection
      ⟨.initialIssuanceArt414_6_1_to_5 .regularCertifiedConsigneeUnlimitedPct136_3_2
        (some (ymd 2026 3 2)) none (some false) (some true)⟩ =
      .value ⟨.awaitingExpressIssuanceArt414_6_1_2, .notApplicable, .determined (ymd 2026 4 2),
        .notApplicable, .notApplicable,
        [.inputFact "f_action_initial_issuance_art414_6_1_to_5_issuance_date" []]⟩) ∧
    (evalArt414s10RevocationNoticeAndService
      ⟨.exciseArrearsOverdueArt414_10_1_b none, .notYetCommunicated⟩ =
      .value ⟨.needsEvidence, .notEffectiveUntilCommunicatedArt414_10_4_1, .noDecisionCommunicatedYet,
        [.inputFact "f_ground_excise_arrears_overdue_art414_10_1_b_days_overdue" []]⟩) := by
  decide +kernel

end RoFiscal.Articles.Art414s2_414s10
