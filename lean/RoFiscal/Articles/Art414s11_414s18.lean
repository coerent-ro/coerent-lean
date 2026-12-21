-- ABOUTME: Implements Fiscal Code Arts. 414^11 through 414^18 (Title VIII certified consignor registration, issuance, data-change obligations, non-transferability, and revocation).
-- ABOUTME: Incorporates HG 1/2016 Title VIII pct. 136^6-136^10 and pct. 137(17), CPF Art. 75 (2025-2032 holiday guard), CPF Art. 47(8)-(10) service, and universal Lean kernel proofs.

import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art414s11_414s18

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge
open RoFiscal.Corpus

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

/-- Active Fiscal Code leaves in the 2026-12-10 snapshot. -/
def consignorCites : List Cite := [
  { art := 41411, para :=   0, textSha := 0x2a08f8939b7a00928d8bd318e9e5aa4e6b3a3ead4cfe4d13e95a28701570179f },
  { art := 41412, para := 100, textSha := 0xdcbf30325cabccca0565a23789afce3442c38471c138de6625b695047f6edce4 },
  { art := 41412, para := 200, textSha := 0xe4c90e1827061e5764712ff51e50db0086115b61b459662b36900ea2313b7133 },
  { art := 41412, para := 300, textSha := 0xa9960a5b6c0859a359b04a7c4164d41e173dd46a6ffc247a211692a6efb4458c },
  { art := 41413, para := 100, textSha := 0x2da821c7a0f745eb2fdac61d728bb74c96dd4649faa092cf14cfdf308359080a },
  { art := 41413, para := 200, textSha := 0xbb1386c47914401f50f0a135bf9f5be32086932d51bc3773651a01c429b91007 },
  { art := 41413, para := 300, textSha := 0x41b222f4901db66dc74b6187c79ce494a69b05da8b810f218b8c55413f277e8c },
  { art := 41413, para := 400, textSha := 0x029311cc951c7131dea920644502bdfeaf8f71d44088d0cb90e3c2f7c1488ce3 },
  { art := 41414, para := 100, textSha := 0x03d60cff7a706cc7f22d2a4b4fa2bce203b254fffb118f0491e4fa5627558f13 },
  { art := 41414, para := 200, textSha := 0x99bd73ee624171a4ecb981f257ebc17a5b6fd713a02b616e26572943affae296 },
  { art := 41414, para := 300, textSha := 0x3d3898c7dde3c2a2a9fb89b62c62f61534670f14fc343f67de9d97656b26bd80 },
  { art := 41414, para := 400, textSha := 0x00a381c9293544d5eac0da75a9969f7ef75e098da76643aed55ba61261b50980 },
  { art := 41414, para := 500, textSha := 0x44a36ad367ba865e30282b0901c3ea1b1c2bd906be3d9739f7498e7b8588b9ab },
  { art := 41414, para := 600, textSha := 0xbd10d2ec8be60cae69091942d734efb9e2d1f9091babc7096209c57706d10e7d },
  { art := 41414, para := 700, textSha := 0x7776de1d18bdbf1f9cac3b7683d58ae01eff0d4e613f8af5acc0f39e9f36d143 },
  { art := 41415, para := 100, textSha := 0x1849a49288b425111ecb5d8fbfbccf62c1d5dfdd7decbf6ffd213c201cf51db0 },
  { art := 41415, para := 200, textSha := 0xdefece5fc4efc63c7505d47c0df054e0a7a25934fdaadde473fa3de34a7f5909 },
  { art := 41416, para :=   0, textSha := 0xa4b12580c1365c07c26d8b736f70cc4f9dafe0517c848a4564717cfc4c243264 },
  { art := 41417, para := 100, textSha := 0x2553c8c5deaa54c54ccaa5a19f384b8d47edf5c5c3283aed4f456e21b764ca77 },
  { art := 41417, para := 200, textSha := 0x6f50f7b01d6ab92b69a1dfa6794010f2e6f6c06a921f3d721c39ba1570ad7e73 },
  { art := 41418, para := 100, textSha := 0xa6f939701ab8df7f683e2c626ef40b74628ed81e3be083c9142c538a76c1cc3a },
  { art := 41418, para := 200, textSha := 0x726e219b3fda512bbddcfe19d8c59dbc86635066c9b907bc69c57d7b42b13611 },
  { art := 41418, para := 400, textSha := 0xe0c2636b5490c6c4abc3b7abc8f9641cef74f67ec4b06536555df0fbbac0002c },
  { art := 41418, para := 401, textSha := 0x33470df0424038668b56a0626fe7220b4e92c23e26c35c2dc511f07428f46899 }
]

theorem consignorCitesFresh :
    consignorCites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true ∧
    consignorCites.length = 24 := by
  decide +kernel

/-- HG 1/2016 Title VIII point numbers and text digests, checked against the processed norms. -/
def consignorNormPins : List (Nat × Nat) := [
  (13606, 0xbd7971e12420fd3b92efb24d40e82436ee916871e4a4a235ff0201f96027d3f5),
  (13607, 0x2e5d455ac39143466ec80c7cb41a088f0c77d93b5b8af661802fc24c6ccadb23),
  (13608, 0xdaa38bc083d52b3ae3a62486e65561c657d2d3f77f9f828f7c9364eff98d704f),
  (13609, 0x7f31c10746565db5cd14a3ede016731533855a485e8c05b0d18fe607de524234),
  (13610, 0xf9326494a9d9957531f52507c78a4226a01606fbb5f7c5c6a645184e14ae2480),
  (13700, 0xbb6afc16339235112edd86a5643ffd54e29aca8a3186abc1fba31921f30951fa)
]

/-!
## 1. Articles 414^11, 414^12, 414^13 — Certified Consignor Registration Duty, Occasional Track & Conditions
Covers `Art. 414^11`, `Art. 414^12(1)-(3)`, `Art. 414^13(1)-(4)` + `HG 1/2016 pct. 136^6`, `pct. 136^7`, `pct. 137(17),(20)`.
-/

inductive Art414_11MovementScope where
  | roDutyPaidToOtherEuMsCommercialOrUseArt414_11
  | domesticRoOnlyOrNonCommercialMovement
  | dutySuspensionMovementOutsideArt414_11
  | unknown
  deriving Repr, DecidableEq

inductive Art414_12ApplicantCategory where
  | regularCommercialConsignorArt414_12_1
  | occasionalOperatorSingleConsigneeArt414_12_3
  | occasionalNaturalPersonCommercialDeliveryArt414_12_3
  | authorizedWarehousekeeperOrRegisteredConsignorNotifyArt415_6
  | unknown
  deriving Repr, DecidableEq

inductive Art414_13DispatchSitesEvidence where
  | singleSiteWithTradeRegisterProofArt414_13_1
  | multipleSitesWithDeclarationAndTradeRegisterProofArt414_13_2
  | missingSiteDeclarationOrTradeRegisterProof
  | unknown
  deriving Repr, DecidableEq

structure Art414_11To13RegistrationFacts where
  movementScope : Art414_11MovementScope
  applicantCategory : Art414_12ApplicantCategory
  applicationAnnex37_2FiledAtCustomsArt414_12_2 : Option Bool
  occasionalConsigneeLimitQtyAndPeriodDeclaredPct136_6_3 : Option Bool
  holdsValidConsignorAttestationArt414_12_1 : Option Bool
  notificationAnnex37_3FiledAtCustomsPct137_17 : Option Bool
  dispatchSitesEvidence : Art414_13DispatchSitesEvidence
  noOverdueExciseArrearsArt414_13_3_b : Option Bool
  hasComputerizedStockAndDispatchSystemArt414_13_3_c : Option Bool
  deriving Repr, DecidableEq

inductive Art414_11To13RegistrationStatus where
  | eligibleForConsignorRegistrationArt414_13_3
  | eligibleOccasionalConsignorLimitedScopeArt414_12_3
  | notificationTrackAnnex37_3Art415_6Pct137_17
  | blockedMissingNotificationAnnex37_3Art415_6
  | occasionalNaturalPersonCustomsReviewArt414_12_3
  | notRequiredOutsideArt414_11Scope
  | mustRejectApplicationMissingArt414_13ConditionsArt414_13_4
  | blockedMissingApplicationAnnex37_2Art414_12_2
  | blockedOccasionalMissingConsigneeQtyOrPeriodPct136_6_3
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art414_12OperationStatus where
  | authorizedToOperateValidAttestationArt414_12_1
  | cannotOperateWithoutValidAttestationArt414_12_1
  | notificationRequirementMetArt415_6
  | cannotOperateBeforeNotificationArt415_6
  | notApplicableOutsideArt414_11Scope
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art414_11To13RegistrationResult where
  registrationStatus : Art414_11To13RegistrationStatus
  operationAuthorizationStatus : Art414_12OperationStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveArt414_12Operation (validAtt : Option Bool) : Art414_12OperationStatus :=
  match validAtt with
  | some true => .authorizedToOperateValidAttestationArt414_12_1
  | some false => .cannotOperateWithoutValidAttestationArt414_12_1
  | none => .undeterminedNeedsEvidence

/-- `Art. 414^11, 414^12(1)-(3), 414^13(1)-(4)` & `HG 1/2016 pct. 136^6-136^7, 137(17)`:
    Evaluates certified consignor registration scope for duty-paid excisable goods dispatched from
    Romania to another EU Member State for commercial delivery or use, regular/occasional/natural-person
    tracks (and Art. 415(6) Annex 37^3 notification), the valid-attestation gate, and all three cumulative
    Art. 414^13(3)(a)-(c) conditions with mandatory Art. 414^13(4) rejection. -/
def evalArt414s11To414s13RegistrationAndConditions (f : Art414_11To13RegistrationFacts) :
    Verdict Art414_11To13RegistrationResult :=
  let res : Art414_11To13RegistrationResult :=
    match f.movementScope with
    | .domesticRoOnlyOrNonCommercialMovement
    | .dutySuspensionMovementOutsideArt414_11 =>
        ⟨.notRequiredOutsideArt414_11Scope, .notApplicableOutsideArt414_11Scope, []⟩
    | .unknown => ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
    | .roDutyPaidToOtherEuMsCommercialOrUseArt414_11 =>
        match f.applicantCategory with
        | .unknown => ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
        | .authorizedWarehousekeeperOrRegisteredConsignorNotifyArt415_6 =>
            match f.notificationAnnex37_3FiledAtCustomsPct137_17 with
            | some true => ⟨.notificationTrackAnnex37_3Art415_6Pct137_17, .notificationRequirementMetArt415_6, []⟩
            | some false => ⟨.blockedMissingNotificationAnnex37_3Art415_6, .cannotOperateBeforeNotificationArt415_6, []⟩
            | none => ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
        | cat =>
            let op := resolveArt414_12Operation f.holdsValidConsignorAttestationArt414_12_1
            let occasional := cat != .regularCommercialConsignorArt414_12_1
            let natural := cat == .occasionalNaturalPersonCommercialDeliveryArt414_12_3
            let missingSite := f.dispatchSitesEvidence == .missingSiteDeclarationOrTradeRegisterProof
            let system := f.hasComputerizedStockAndDispatchSystemArt414_13_3_c
            let declared := f.occasionalConsigneeLimitQtyAndPeriodDeclaredPct136_6_3
            let status : Art414_11To13RegistrationStatus :=
              if f.applicationAnnex37_2FiledAtCustomsArt414_12_2 == some false then
                .blockedMissingApplicationAnnex37_2Art414_12_2
              else if f.noOverdueExciseArrearsArt414_13_3_b == some false ||
                      (!natural && (missingSite || system == some false)) then
                .mustRejectApplicationMissingArt414_13ConditionsArt414_13_4
              else if occasional && declared == some false then
                .blockedOccasionalMissingConsigneeQtyOrPeriodPct136_6_3
              else if f.applicationAnnex37_2FiledAtCustomsArt414_12_2 == none ||
                      f.noOverdueExciseArrearsArt414_13_3_b == none ||
                      (occasional && declared == none) || f.holdsValidConsignorAttestationArt414_12_1 == none then
                .needsEvidence
              -- Art. 414^12(3) derogates from Art. 336 point 8^1. Customs must resolve how the
              -- business evidence applies to an individual before we can certify eligibility.
              else if natural && (missingSite || f.dispatchSitesEvidence == .unknown || system != some true) then
                .occasionalNaturalPersonCustomsReviewArt414_12_3
              else if f.dispatchSitesEvidence == .unknown || system == none then .needsEvidence
              else if occasional then .eligibleOccasionalConsignorLimitedScopeArt414_12_3
              else .eligibleForConsignorRegistrationArt414_13_3
            ⟨status, op, []⟩
  let mf : List FactKey :=
    if f.movementScope != .roDutyPaidToOtherEuMsCommercialOrUseArt414_11 then
      if f.movementScope == .unknown then [.inputFact "f_movement_scope" []] else []
    else if f.applicantCategory == .unknown then
      [.inputFact "f_applicant_category" []]
    else if f.applicantCategory == .authorizedWarehousekeeperOrRegisteredConsignorNotifyArt415_6 then
      missingIfNone (.inputFact "f_notification_annex37_3_filed_at_customs_pct137_17" []) f.notificationAnnex37_3FiledAtCustomsPct137_17
    else
      (if res.registrationStatus == .needsEvidence then
        missingIfNone (.inputFact "f_application_annex37_2_filed_at_customs_art414_12_2" []) f.applicationAnnex37_2FiledAtCustomsArt414_12_2 ++
        missingIfNone (.inputFact "f_no_overdue_excise_arrears_art414_13_3_b" []) f.noOverdueExciseArrearsArt414_13_3_b ++
        (if f.applicantCategory != .occasionalNaturalPersonCommercialDeliveryArt414_12_3 then
          (if f.dispatchSitesEvidence == .unknown then [.inputFact "f_dispatch_sites_evidence" []] else []) ++
          missingIfNone (.inputFact "f_has_computerized_stock_and_dispatch_system_art414_13_3_c" []) f.hasComputerizedStockAndDispatchSystemArt414_13_3_c
        else []) ++
        (if f.applicantCategory != .regularCommercialConsignorArt414_12_1 then
          missingIfNone (.inputFact "f_occasional_consignee_limit_qty_and_period_declared_pct136_6_3" []) f.occasionalConsigneeLimitQtyAndPeriodDeclaredPct136_6_3
        else [])
      else []) ++
      (if res.operationAuthorizationStatus == .undeterminedNeedsEvidence then
        missingIfNone (.inputFact "f_holds_valid_consignor_attestation_art414_12_1" []) f.holdsValidConsignorAttestationArt414_12_1
      else [])
  .value { res with missingFacts := mf }

/-!
## 2. Articles 414^14 & 414^15 — Consignor Attestation Issuance, Amendments & Rejection Appeal
Covers `Art. 414^14(1)-(7)`, `Art. 414^15(1)-(2)` + `HG 1/2016 pct. 136^8`, `pct. 136^9` + `CPF Art. 75`.
-/

inductive Art414_14HolderKind where
  | regularCertifiedConsignorUnlimitedPct136_8_2
  | occasionalCertifiedConsignorDelimitedPeriodArt414_12_3
  | unknown
  deriving Repr, DecidableEq

inductive Art414_14AmendmentRequestKind where
  | draftingErrorCorrectionPct136_8_4
  | newDispatchLocationPct136_8_4_a (hasTitleAndTradeRegisterProof : Option Bool)
  | consignorIdentificationChangePct136_8_4_b (changeRegistrationDate : Option Day) (requestFilingDate : Option Day)
      (addendumOrResolutionAttached : Option Bool) (requiredOnrcCertificatesAttached : Option Bool)
  | productTypeChangePct136_8_4_c (plannedDispatchDate : Option Day) (requestFilingDate : Option Day)
      (productListWithCnAndExciseCodesAttached : Option Bool)
  | unknown
  deriving Repr, DecidableEq

inductive Art414_14ProcedureAction where
  | initialIssuanceArt414_14_1_to_4
      (holderKind : Art414_14HolderKind)
      (completeDossierDate : Option Day)
      (issuanceDate : Option Day)
      (registrationApprovedArt414_14_4 : Option Bool)
      (relyingOnTacitApprovalArt414_14_2 : Option Bool)
      (allFiveMandatoryElementsPresentArt414_14_3 : Option Bool)
  | exOfficioAmendmentArt414_14_5_6
      (materialErrorFoundPct136_8_3 : Option Bool)
      (priorNoticeWithReasonsGivenArt414_14_6 : Option Bool)
  | amendmentOnRequestArt414_14_5_7
      (requestKind : Art414_14AmendmentRequestKind)
  | rejectionDecisionArt414_15
      (writtenReasonedDecisionCommunicatedArt414_15_1 : Option Bool)
  deriving Repr, DecidableEq

structure Art414_14To15ProcedureFacts where
  action : Art414_14ProcedureAction
  deriving Repr, DecidableEq

inductive Art414_14To15OutcomeStatus where
  | issuedValidUnlimitedFromIssuanceDateArt414_14_4
  | issuedValidDelimitedPeriodFromIssuanceDateArt414_12_3
  | rejectedNoTacitApprovalArt414_14_2
  | noRegistrationApprovalArt414_14_4
  | invalidIssuanceChronology
  | invalidAmendmentChronology
  | blockedExOfficioRequiresMaterialErrorPct136_8_3
  | deficientMissingArt414_14_3MandatoryElements
  | exOfficioAmendmentPermittedPreservesInitialValidityDatePct136_8_3
  | blockedExOfficioRequiresPriorNoticeAndReasonsArt414_14_6
  | amendmentRequestCompliantValidFromNewIssuanceDatePct136_8_5
  | amendmentRequestNonCompliantLateOrMissingDocsPct136_8_4
  | rejectionCommunicatedAppealableUnderTitleViiiCpfArt414_15_2
  | rejectionDefectiveMustCommunicateInWritingWithReasonsArt414_15_1
  | needsEvidence
  deriving Repr, DecidableEq

structure Art414_14To15ProcedureResult where
  outcomeStatus : Art414_14To15OutcomeStatus
  deadlineDay : Option Day
  validFrom : Option Day
  issuedWithinDeadline : Option Bool
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- Count 30 intervening days (CPF 75, CPC 181), guarding both the start and the rolled end. -/
private def consignorDeadline (start : Day) : Verdict Day :=
  if start < holidayTableMinDay ∨ start > holidayTableMaxDay then
    .blocked (.missing [.historicalText 139 1])
  else cpcFreeDaysDeadlineVerdict start 30

private def issueAttestation (holder : Art414_14HolderKind) (dossier issued : Option Day)
    (approved tacit elements : Option Bool) : Verdict Art414_14To15ProcedureResult :=
  let check (due : Option Day) : Verdict Art414_14To15ProcedureResult :=
    if tacit == some true then .value ⟨.rejectedNoTacitApprovalArt414_14_2, due, none, none, []⟩
    else if approved == some false then .value ⟨.noRegistrationApprovalArt414_14_4, due, none, none, []⟩
    else if elements == some false then .value ⟨.deficientMissingArt414_14_3MandatoryElements, due, none, none, []⟩
    else
      match dossier, issued, due with
      | some start, some day, some limit =>
          if day < start then .value ⟨.invalidIssuanceChronology, due, none, none, []⟩
          else if tacit != some false || approved != some true || elements != some true || holder == .unknown then
            .value ⟨.needsEvidence, due, none, none, []⟩
          else
            -- Late issuance does not independently invalidate an approved attestation.
            let status : Art414_14To15OutcomeStatus :=
              if holder == .regularCertifiedConsignorUnlimitedPct136_8_2 then
                .issuedValidUnlimitedFromIssuanceDateArt414_14_4
              else .issuedValidDelimitedPeriodFromIssuanceDateArt414_12_3
            .value ⟨status, due, issued, some (decide (day ≤ limit)), []⟩
      | _, _, _ => .value ⟨.needsEvidence, due, none, none, []⟩
  match dossier with
  | none => check none
  | some start => Core.Verdict.bind (consignorDeadline start) fun due => check (some due)

private inductive AmendmentStatus where
  | compliant
  | deficient
  | invalidChronology
  | needsEvidence

/-- HG 136^8(4) applies to both an amendment request and the Art. 414^16 filing duty.
    Only letter (c) specifies a minimum interval of 30 calendar days before dispatch. -/
private def evalAmendment (request : Art414_14AmendmentRequestKind) :
    Verdict (AmendmentStatus × Option Day) :=
  let assess (evidence : List (Option Bool)) (due : Option Day) :=
    let status : AmendmentStatus :=
      if evidence.contains (some false) then .deficient
      else if evidence.contains none then .needsEvidence
      else .compliant
    Verdict.value (status, due)
  let dated (docs : List (Option Bool)) (filed due : Option Day) :=
    let timely := due.bind fun limit => filed.map fun day => decide (day ≤ limit)
    assess (timely :: docs) due
  match request with
  | .unknown => .value (.needsEvidence, none)
  | .draftingErrorCorrectionPct136_8_4 => .value (.compliant, none)
  | .newDispatchLocationPct136_8_4_a proof => assess [proof] none
  | .consignorIdentificationChangePct136_8_4_b registered filed resolution certificates =>
      let docs := [resolution, certificates]
      match registered with
      | none => dated docs filed none
      | some start =>
          if filed.any (· < start) then .value (.invalidChronology, none)
          else Core.Verdict.bind (consignorDeadline start) fun due => dated docs filed (some due)
  | .productTypeChangePct136_8_4_c dispatch filed products =>
      match dispatch with
      | none => dated [products] filed none
      | some day =>
          if filed.any (· > day) then .value (.invalidChronology, none)
          else dated [products] filed (some (day - 30))

/-- Assess issuance, amendments and reasoned rejection. An amendment request does not
    establish that customs has actually issued the amended attestation. -/
def evalArt414s14To414s15IssuanceAmendmentAndRejection (f : Art414_14To15ProcedureFacts) :
    Verdict Art414_14To15ProcedureResult :=
  let vRes : Verdict Art414_14To15ProcedureResult :=
    match f.action with
    | .initialIssuanceArt414_14_1_to_4 holder dossier issued approved tacit elements =>
        issueAttestation holder dossier issued approved tacit elements
    | .exOfficioAmendmentArt414_14_5_6 material notice =>
        let status : Art414_14To15OutcomeStatus :=
          match material, notice with
          | _, some false => .blockedExOfficioRequiresPriorNoticeAndReasonsArt414_14_6
          | some false, _ => .blockedExOfficioRequiresMaterialErrorPct136_8_3
          | some true, some true => .exOfficioAmendmentPermittedPreservesInitialValidityDatePct136_8_3
          | _, _ => .needsEvidence
        .value ⟨status, none, none, none, []⟩
    | .amendmentOnRequestArt414_14_5_7 request =>
        Core.Verdict.bind (evalAmendment request) fun (assessment, due) =>
          let status : Art414_14To15OutcomeStatus :=
            match assessment with
            | .compliant => .amendmentRequestCompliantValidFromNewIssuanceDatePct136_8_5
            | .deficient => .amendmentRequestNonCompliantLateOrMissingDocsPct136_8_4
            | .invalidChronology => .invalidAmendmentChronology
            | .needsEvidence => .needsEvidence
          .value ⟨status, due, none, none, []⟩
    | .rejectionDecisionArt414_15 written =>
        let status : Art414_14To15OutcomeStatus :=
          match written with
          | some true => .rejectionCommunicatedAppealableUnderTitleViiiCpfArt414_15_2
          | some false => .rejectionDefectiveMustCommunicateInWritingWithReasonsArt414_15_1
          | none => .needsEvidence
        .value ⟨status, none, none, none, []⟩
  Core.Verdict.bind vRes fun res =>
    .value { res with
      missingFacts :=
        if res.outcomeStatus == .needsEvidence then
          match f.action with
          | .initialIssuanceArt414_14_1_to_4 holder dossier issued approved tacit elements =>
              (if holder == .unknown then [.inputFact "f_action_initial_issuance_art414_14_1_to_4_holder_kind" []] else []) ++
              missingIfNone (.inputFact "f_action_initial_issuance_art414_14_1_to_4_complete_dossier_date" []) dossier ++
              missingIfNone (.inputFact "f_action_initial_issuance_art414_14_1_to_4_issuance_date" []) issued ++
              missingIfNone (.inputFact "f_action_initial_issuance_art414_14_1_to_4_registration_approved_art414_14_4" []) approved ++
              missingIfNone (.inputFact "f_action_initial_issuance_art414_14_1_to_4_relying_on_tacit_approval_art414_14_2" []) tacit ++
              missingIfNone (.inputFact "f_action_initial_issuance_art414_14_1_to_4_all_five_mandatory_elements_present_art414_14_3" []) elements
          | .exOfficioAmendmentArt414_14_5_6 material notice =>
              missingIfNone (.inputFact "f_action_ex_officio_amendment_art414_14_5_6_material_error_found_pct136_8_3" []) material ++
              missingIfNone (.inputFact "f_action_ex_officio_amendment_art414_14_5_6_prior_notice_with_reasons_given_art414_14_6" []) notice
          | .amendmentOnRequestArt414_14_5_7 req =>
              match req with
              | .unknown => [.inputFact "f_action_amendment_on_request_art414_14_5_7_request_kind" []]
              | .draftingErrorCorrectionPct136_8_4 => []
              | .newDispatchLocationPct136_8_4_a proof =>
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_14_5_7_request_kind_new_dispatch_location_pct136_8_4_a_has_title_and_trade_register_proof" []) proof
              | .consignorIdentificationChangePct136_8_4_b reg filed resA certA =>
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_14_5_7_request_kind_consignor_identification_change_pct136_8_4_b_change_registration_date" []) reg ++
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_14_5_7_request_kind_consignor_identification_change_pct136_8_4_b_request_filing_date" []) filed ++
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_14_5_7_request_kind_consignor_identification_change_pct136_8_4_b_addendum_or_resolution_attached" []) resA ++
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_14_5_7_request_kind_consignor_identification_change_pct136_8_4_b_required_onrc_certificates_attached" []) certA
              | .productTypeChangePct136_8_4_c disp filed prodA =>
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_14_5_7_request_kind_product_type_change_pct136_8_4_c_planned_dispatch_date" []) disp ++
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_14_5_7_request_kind_product_type_change_pct136_8_4_c_request_filing_date" []) filed ++
                  missingIfNone (.inputFact "f_action_amendment_on_request_art414_14_5_7_request_kind_product_type_change_pct136_8_4_c_product_list_with_cn_and_excise_codes_attached" []) prodA
          | .rejectionDecisionArt414_15 written =>
              missingIfNone (.inputFact "f_action_rejection_decision_art414_15_written_reasoned_decision_communicated_art414_15_1" []) written
        else [] }

/-!
## 3. Article 414^16 — Certified Consignor Obligation to File Amendment Application on Data Changes
Covers `Art. 414^16` + `HG 1/2016 pct. 136^10`, `pct. 136^8(4)` + `CPF Art. 75`.
-/

inductive Art414_16ChangeCategory where
  | noChangesToAttestationData
  | draftingErrorCorrection
  | newDispatchLocationAdded (hasTitleAndTradeRegisterProof : Option Bool)
  | consignorIdentificationChanged (changeRegistrationDate : Option Day) (applicationFilingDate : Option Day)
      (addendumOrResolutionAttached : Option Bool) (requiredOnrcCertificatesAttached : Option Bool)
  | productTypesChanged (plannedDispatchDate : Option Day) (applicationFilingDate : Option Day)
      (productListWithCnAndExciseCodesAttached : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art414_16ObligationFacts where
  changeCategory : Art414_16ChangeCategory
  applicationFiledAtTerritorialCustomsArt414_16 : Option Bool
  deriving Repr, DecidableEq

inductive Art414_16ComplianceStatus where
  | noAmendmentObligationTriggered
  | compliantArt414_16AndPct136_8_4
  | breachMissingAmendmentApplicationArt414_16
  | breachNonCompliantDocsOrLateFilingPct136_8_4
  | invalidAmendmentChronology
  | needsEvidence
  deriving Repr, DecidableEq

structure Art414_16ObligationResult where
  complianceStatus : Art414_16ComplianceStatus
  filingDeadline : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- A drafting error alone permits correction under HG 136^8(4), without a change
    in the holder's particulars. A known failure to file needs no calendar lookup. -/
def evalArt414s16ConsignorChangeObligation (f : Art414_16ObligationFacts) :
    Verdict Art414_16ObligationResult :=
  let check (request : Art414_14AmendmentRequestKind) : Verdict Art414_16ObligationResult :=
    match f.applicationFiledAtTerritorialCustomsArt414_16 with
    | some false => .value ⟨.breachMissingAmendmentApplicationArt414_16, none, []⟩
    | filed =>
        Core.Verdict.bind (evalAmendment request) fun (assessment, due) =>
          let status : Art414_16ComplianceStatus :=
            match assessment, filed with
            | .invalidChronology, _ => .invalidAmendmentChronology
            | .compliant, some true => .compliantArt414_16AndPct136_8_4
            | .deficient, some true => .breachNonCompliantDocsOrLateFilingPct136_8_4
            | _, _ => .needsEvidence
          .value ⟨status, due, []⟩
  let vRes : Verdict Art414_16ObligationResult :=
    match f.changeCategory with
    | .noChangesToAttestationData | .draftingErrorCorrection => .value ⟨.noAmendmentObligationTriggered, none, []⟩
    | .unknown => .value ⟨.needsEvidence, none, []⟩
    | .newDispatchLocationAdded proof => check (.newDispatchLocationPct136_8_4_a proof)
    | .consignorIdentificationChanged start filed resolution certificates =>
        check (.consignorIdentificationChangePct136_8_4_b start filed resolution certificates)
    | .productTypesChanged dispatch filed products => check (.productTypeChangePct136_8_4_c dispatch filed products)
  Core.Verdict.bind vRes fun res =>
    .value { res with
      missingFacts :=
        if res.complianceStatus == .needsEvidence then
          match f.changeCategory with
          | .unknown => [.inputFact "f_change_category" []]
          | .noChangesToAttestationData | .draftingErrorCorrection => []
          | .newDispatchLocationAdded proof =>
              missingIfNone (.inputFact "f_change_category_new_dispatch_location_added_has_title_and_trade_register_proof" []) proof ++
              missingIfNone (.inputFact "f_application_filed_at_territorial_customs_art414_16" []) f.applicationFiledAtTerritorialCustomsArt414_16
          | .consignorIdentificationChanged start filed resolution certificates =>
              missingIfNone (.inputFact "f_change_category_consignor_identification_changed_change_registration_date" []) start ++
              missingIfNone (.inputFact "f_change_category_consignor_identification_changed_application_filing_date" []) filed ++
              missingIfNone (.inputFact "f_change_category_consignor_identification_changed_addendum_or_resolution_attached" []) resolution ++
              missingIfNone (.inputFact "f_change_category_consignor_identification_changed_required_onrc_certificates_attached" []) certificates ++
              missingIfNone (.inputFact "f_application_filed_at_territorial_customs_art414_16" []) f.applicationFiledAtTerritorialCustomsArt414_16
          | .productTypesChanged dispatch filed products =>
              missingIfNone (.inputFact "f_change_category_product_types_changed_planned_dispatch_date" []) dispatch ++
              missingIfNone (.inputFact "f_change_category_product_types_changed_application_filing_date" []) filed ++
              missingIfNone (.inputFact "f_change_category_product_types_changed_product_list_with_cn_and_excise_codes_attached" []) products ++
              missingIfNone (.inputFact "f_application_filed_at_territorial_customs_art414_16" []) f.applicationFiledAtTerritorialCustomsArt414_16
        else [] }

/-!
## 4. Article 414^17 — Non-Transferability of Certified Consignor Attestations (`supported`)
Covers `Art. 414^17(1)-(2)`. Purely self-contained statutory prohibition with zero external assumptions.
-/

inductive Art414_17TransferScenario where
  | sameNamedConsignorRetainsAttestation
  | transferToAnotherPersonArt414_17_1
  | saleOfDispatchSiteToNewOwnerArt414_17_2
  deriving Repr, DecidableEq

structure Art414_17TransferFacts where
  scenario : Art414_17TransferScenario
  deriving Repr, DecidableEq

inductive Art414_17TransferStatus where
  | validOnlyForNamedConsignorArt414_17_1
  | transferProhibitedAttestationsNonTransferableArt414_17_1
  | transferProhibitedUponDispatchSiteSaleArt414_17_2
  deriving Repr, DecidableEq

structure Art414_17TransferResult where
  transferStatus : Art414_17TransferStatus
  deriving Repr, DecidableEq

/-- `Art. 414^17(1)-(2)`: Deterministic statutory rule enforcing that certified consignor attestations
    are issued strictly to named holders, are non-transferable, and do not transfer to the new owner
    when the dispatch premises are sold. -/
def evalArt414s17NonTransferability (f : Art414_17TransferFacts) : Verdict Art414_17TransferResult :=
  match f.scenario with
  | .sameNamedConsignorRetainsAttestation => .value ⟨.validOnlyForNamedConsignorArt414_17_1⟩
  | .transferToAnotherPersonArt414_17_1 => .value ⟨.transferProhibitedAttestationsNonTransferableArt414_17_1⟩
  | .saleOfDispatchSiteToNewOwnerArt414_17_2 =>
      .value ⟨.transferProhibitedUponDispatchSiteSaleArt414_17_2⟩

/-!
## 5. Article 414^18 — Revocation Grounds, 60-Day Voluntary Surrender Notice, Service & Appeal
Covers `Art. 414^18(1), (2), (4), (4^1)` + `CPF Art. 47(8)-(10)`, `Title VIII CPF`. (`(3),(5)` repealed.)
-/

inductive Art414_18RevocationGround where
  | breachOfArt414_16RequirementArt414_18_1_a
  | exciseArrearsOverdueArt414_18_1_b (daysOverdue : Option Nat)
  | voluntarySurrenderArt414_18_1_c (noticeDate : Option Day) (intendedSurrenderDate : Option Day)
  | noRevocationGroundPresent
  | unknown
  deriving Repr, DecidableEq

inductive Art414_18ServiceMethod where
  | anafSpvElectronicService (communicationDate : Option Day)
  | fiscalDomicileDeliveryCpf47 (communicationDate : Option Day)
  | refusedOrAbsentDoorPostingCpf47_9 (postingDate : Option Day)
  | unlistedServiceChannel
  | notYetCommunicated
  | unknown
  deriving Repr, DecidableEq

structure Art414_18RevocationFacts where
  ground : Art414_18RevocationGround
  serviceMethod : Art414_18ServiceMethod
  deriving Repr, DecidableEq

inductive Art414_18RevocationStatus where
  | revocableBreachArt414_16Art414_18_1_a
  | revocableExciseArrearsOver30DaysArt414_18_1_b
  | notRevocableArrearsNotOver30DaysArt414_18_1_b
  | voluntarySurrenderNoticeTimelyAtLeast60DaysArt414_18_2
  | voluntarySurrenderNoticeShortOf60DaysArt414_18_2
  | invalidSurrenderChronology
  | noRevocationGround
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art414_18ServiceAndEffectStatus where
  | effectiveOnCommunicationDay
  | effectiveOnDoorPostingDayCpf47_9
  | unlistedChannelDoesNotEstablishService
  | invalidChronology
  | notEffectiveUntilCommunicatedArt414_18_4_1
  | notApplicableNoRevocation
  | undeterminedNeedsServiceDate
  deriving Repr, DecidableEq

inductive Art414_18AppealRightStatus where
  | appealableUnderTitleViiiCpfArt414_18_4
  | notApplicableNoRevocationDecision
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art414_18RevocationResult where
  revocationStatus : Art414_18RevocationStatus
  serviceStatus : Art414_18ServiceAndEffectStatus
  effectiveDate : Option Day
  appealRight : Art414_18AppealRightStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def invalidSurrender : Art414_18RevocationResult :=
  ⟨.invalidSurrenderChronology, .invalidChronology, none, .undeterminedNeedsEvidence, []⟩

private def resolveArt414_18Service (status : Art414_18RevocationStatus)
    (method : Art414_18ServiceMethod) (notice : Option Day) : Art414_18RevocationResult :=
  let communicated (service : Art414_18ServiceAndEffectStatus) (day : Day) :=
    if notice.any (day < ·) then invalidSurrender
    else Art414_18RevocationResult.mk status service (some day) .appealableUnderTitleViiiCpfArt414_18_4 []
  match method with
  | .anafSpvElectronicService (some d)
  | .fiscalDomicileDeliveryCpf47 (some d) => communicated .effectiveOnCommunicationDay d
  | .refusedOrAbsentDoorPostingCpf47_9 (some d) => communicated .effectiveOnDoorPostingDayCpf47_9 d
  | .notYetCommunicated =>
      ⟨status, .notEffectiveUntilCommunicatedArt414_18_4_1, none, .undeterminedNeedsEvidence, []⟩
  | .unlistedServiceChannel =>
      ⟨status, .unlistedChannelDoesNotEstablishService, none, .undeterminedNeedsEvidence, []⟩
  | _ => ⟨status, .undeterminedNeedsServiceDate, none, .undeterminedNeedsEvidence, []⟩

/-- Revocation is discretionary. A ground alone cannot establish communication,
    effectiveness or the existence of an appealable decision. The special posting
    rule in Art. 414^18(4^1) covers both refusal and absence at the fiscal domicile. -/
def evalArt414s18RevocationNoticeAndService (f : Art414_18RevocationFacts) :
    Verdict Art414_18RevocationResult :=
  let missing : Art414_18RevocationResult :=
    ⟨.needsEvidence, .undeterminedNeedsServiceDate, none, .undeterminedNeedsEvidence, []⟩
  let res : Art414_18RevocationResult :=
    match f.ground with
    | .noRevocationGroundPresent =>
        ⟨.noRevocationGround, .notApplicableNoRevocation, none, .notApplicableNoRevocationDecision, []⟩
    | .unknown | .exciseArrearsOverdueArt414_18_1_b none => missing
    | .breachOfArt414_16RequirementArt414_18_1_a =>
        resolveArt414_18Service .revocableBreachArt414_16Art414_18_1_a f.serviceMethod none
    | .exciseArrearsOverdueArt414_18_1_b (some days) =>
        if days > 30 then
          resolveArt414_18Service .revocableExciseArrearsOver30DaysArt414_18_1_b f.serviceMethod none
        else
          ⟨.notRevocableArrearsNotOver30DaysArt414_18_1_b, .notApplicableNoRevocation,
           none, .notApplicableNoRevocationDecision, []⟩
    | .voluntarySurrenderArt414_18_1_c (some notice) (some target) =>
        if target < notice then invalidSurrender
        else
          let status : Art414_18RevocationStatus :=
            if notice + 60 ≤ target then .voluntarySurrenderNoticeTimelyAtLeast60DaysArt414_18_2
            else .voluntarySurrenderNoticeShortOf60DaysArt414_18_2
          resolveArt414_18Service status f.serviceMethod (some notice)
    | .voluntarySurrenderArt414_18_1_c _ _ => missing
  let mf : List FactKey :=
    if res.revocationStatus == .needsEvidence then
      match f.ground with
      | .unknown => [.inputFact "f_ground" []]
      | .exciseArrearsOverdueArt414_18_1_b days =>
          missingIfNone (.inputFact "f_ground_excise_arrears_overdue_art414_18_1_b_days_overdue" []) days
      | .voluntarySurrenderArt414_18_1_c notice target =>
          missingIfNone (.inputFact "f_ground_voluntary_surrender_art414_18_1_c_notice_date" []) notice ++
          missingIfNone (.inputFact "f_ground_voluntary_surrender_art414_18_1_c_intended_surrender_date" []) target
      | _ => []
    else if res.serviceStatus == .undeterminedNeedsServiceDate then
      match f.serviceMethod with
      | .unknown => [.inputFact "f_service_method" []]
      | .anafSpvElectronicService d =>
          missingIfNone (.inputFact "f_service_method_anaf_spv_electronic_service_communication_date" []) d
      | .fiscalDomicileDeliveryCpf47 d =>
          missingIfNone (.inputFact "f_service_method_fiscal_domicile_delivery_cpf47_communication_date" []) d
      | .refusedOrAbsentDoorPostingCpf47_9 d =>
          missingIfNone (.inputFact "f_service_method_refused_or_absent_door_posting_cpf47_9_posting_date" []) d
      | _ => []
    else []
  .value { res with missingFacts := mf }

/-!
## 6. Universal Lean Kernel Proofs (`∀`) & Concrete Regressions
-/

/-- **U1 (`Art. 414^13(4)`)**: Overdue state-budget excise arrears universally mandate rejecting
    a regular certified consignor application once Annex 37^2 is filed. -/
theorem art414_13_4_overdue_arrears_mandates_rejection
    (occDecl validAtt notification sys : Option Bool) (sites : Art414_13DispatchSitesEvidence) :
    ∃ mf, evalArt414s11To414s13RegistrationAndConditions
      ⟨.roDutyPaidToOtherEuMsCommercialOrUseArt414_11,
       .regularCommercialConsignorArt414_12_1,
       some true, occDecl, validAtt, notification, sites, some false, sys⟩ =
      .value ⟨.mustRejectApplicationMissingArt414_13ConditionsArt414_13_4,
              resolveArt414_12Operation validAtt, mf⟩ := by
  cases sites <;> exact ⟨_, rfl⟩

/-- **U2 (`Art. 414^11`)**: Movements remaining domestic in Romania or non-commercial universally
    do not require certified consignor registration under Art. 414^11. -/
theorem art414_11_domestic_or_non_commercial_not_required
    (cat : Art414_12ApplicantCategory) (app occ val notification arr sys : Option Bool)
    (sites : Art414_13DispatchSitesEvidence) :
    evalArt414s11To414s13RegistrationAndConditions
      ⟨.domesticRoOnlyOrNonCommercialMovement, cat, app, occ, val, notification, sites, arr, sys⟩ =
      .value ⟨.notRequiredOutsideArt414_11Scope, .notApplicableOutsideArt414_11Scope, []⟩ := by
  rfl

/-- **U3 (`Art. 414^14(2)`)**: Relying on tacit approval for certified consignor registration is
    universally rejected regardless of holder kind or mandatory elements. -/
theorem art414_14_2_tacit_approval_universally_excluded
    (hk : Art414_14HolderKind) (elems : Option Bool) :
    evalArt414s14To414s15IssuanceAmendmentAndRejection
      ⟨.initialIssuanceArt414_14_1_to_4 hk none none none (some true) elems⟩ =
      .value ⟨.rejectedNoTacitApprovalArt414_14_2, none, none, none, []⟩ := by
  rfl

/-- **U4 (`Art. 414^16`)**: Failing to file an amendment application when adding a new dispatch
    location universally breaches Art. 414^16 regardless of title/ONRC proof. -/
theorem art414_16_unfiled_new_location_breach (proofOpt : Option Bool) :
    evalArt414s16ConsignorChangeObligation
      ⟨.newDispatchLocationAdded proofOpt, some false⟩ =
      .value ⟨.breachMissingAmendmentApplicationArt414_16, none, []⟩ := by
  rfl

/-- **U5 (`Art. 414^17(1)-(2)`)**: Certified consignor attestations are universally non-transferable,
    both directly and upon sale of the dispatch premises. -/
theorem art414_17_non_transferability_universal :
    evalArt414s17NonTransferability ⟨.transferToAnotherPersonArt414_17_1⟩ =
      .value ⟨.transferProhibitedAttestationsNonTransferableArt414_17_1⟩ ∧
    evalArt414s17NonTransferability ⟨.saleOfDispatchSiteToNewOwnerArt414_17_2⟩ =
      .value ⟨.transferProhibitedUponDispatchSiteSaleArt414_17_2⟩ := by
  exact ⟨rfl, rfl⟩

/-- **U6 (`Art. 414^18(1)(b), (4^1)`)**: Arrears `≤ 30` days do not trigger revocation under
    Art. 414^18(1)(b), arrears `> 30` days do, and CPF Art. 47(9) door posting takes effect on the posting day. -/
theorem art414_18_arrears_threshold_and_door_posting (d : Nat) (postDay : Day) :
    (d ≤ 30 →
      evalArt414s18RevocationNoticeAndService
        ⟨.exciseArrearsOverdueArt414_18_1_b (some d), .refusedOrAbsentDoorPostingCpf47_9 (some postDay)⟩ =
        .value ⟨.notRevocableArrearsNotOver30DaysArt414_18_1_b, .notApplicableNoRevocation,
                none, .notApplicableNoRevocationDecision, []⟩) ∧
    (d > 30 →
      evalArt414s18RevocationNoticeAndService
        ⟨.exciseArrearsOverdueArt414_18_1_b (some d), .refusedOrAbsentDoorPostingCpf47_9 (some postDay)⟩ =
        .value ⟨.revocableExciseArrearsOver30DaysArt414_18_1_b, .effectiveOnDoorPostingDayCpf47_9, some postDay,
                .appealableUnderTitleViiiCpfArt414_18_4, []⟩) := by
  constructor
  · intro hle
    have hgt : ¬(d > 30) := Nat.not_lt.mpr hle
    simp [evalArt414s18RevocationNoticeAndService, hgt]
  · intro hgt
    simp [evalArt414s18RevocationNoticeAndService, resolveArt414_18Service, hgt]

/-- Kernel-checked concrete regressions across 30-day issuance rollover, product-type 30-day pre-dispatch
    amendment deadline, Art. 414^16 compliance, and Art. 414^18(2) 60-day surrender boundary. -/
theorem art414s11_414s18_checks :
    -- 1. Art. 414^14(1): complete dossier 2026-05-01 -> +31 days = 2026-06-01 (holiday) -> 2026-06-02
    (evalArt414s14To414s15IssuanceAmendmentAndRejection
      ⟨.initialIssuanceArt414_14_1_to_4 .regularCertifiedConsignorUnlimitedPct136_8_2 (some (ymd 2026 5 1))
         (some (ymd 2026 6 2)) (some true) (some false) (some true)⟩ =
      .value ⟨.issuedValidUnlimitedFromIssuanceDateArt414_14_4, some (ymd 2026 6 2),
              some (ymd 2026 6 2), some true, []⟩) ∧
    -- 2. Art. 414^14(7) / HG pct. 136^8(4)(c): product-type change for dispatch 2026-07-31 -> filed 2026-07-01 (30 days prior) compliant
    (evalArt414s14To414s15IssuanceAmendmentAndRejection
      ⟨.amendmentOnRequestArt414_14_5_7 (.productTypeChangePct136_8_4_c (some (ymd 2026 7 31)) (some (ymd 2026 7 1)) (some true))⟩ =
      .value ⟨.amendmentRequestCompliantValidFromNewIssuanceDatePct136_8_5, some (ymd 2026 7 1), none, none, []⟩) ∧
    -- 3. Art. 414^16 / HG pct. 136^8(4)(b): 30 free days from 2026-06-01 end on 2026-07-02.
    (evalArt414s16ConsignorChangeObligation
      ⟨.consignorIdentificationChanged (some (ymd 2026 6 1)) (some (ymd 2026 7 2))
         (some true) (some true), some true⟩ =
      .value ⟨.compliantArt414_16AndPct136_8_4, some (ymd 2026 7 2), []⟩) ∧
    -- 4. Art. 414^18(2): voluntary surrender notice 2026-04-01 for surrender 2026-05-31 (60 days exact) -> timely
    (evalArt414s18RevocationNoticeAndService
      ⟨.voluntarySurrenderArt414_18_1_c (some (ymd 2026 4 1)) (some (ymd 2026 5 31)),
       .anafSpvElectronicService (some (ymd 2026 5 31))⟩ =
      .value ⟨.voluntarySurrenderNoticeTimelyAtLeast60DaysArt414_18_2,
              .effectiveOnCommunicationDay, some (ymd 2026 5 31),
              .appealableUnderTitleViiiCpfArt414_18_4, []⟩) ∧
    -- 5. Art. 414^18(2): 59 days notice -> short of 60 days
    (evalArt414s18RevocationNoticeAndService
      ⟨.voluntarySurrenderArt414_18_1_c (some (ymd 2026 4 2)) (some (ymd 2026 5 31)),
       .notYetCommunicated⟩ =
      .value ⟨.voluntarySurrenderNoticeShortOf60DaysArt414_18_2,
              .notEffectiveUntilCommunicatedArt414_18_4_1, none, .undeterminedNeedsEvidence, []⟩) := by
  decide +kernel

theorem art414s11_414s18_missing_facts_checks :
    (evalArt414s11To414s13RegistrationAndConditions
      ⟨.roDutyPaidToOtherEuMsCommercialOrUseArt414_11,
       .authorizedWarehousekeeperOrRegisteredConsignorNotifyArt415_6,
       none, none, none, none, .unknown, none, none⟩ =
      .value ⟨.needsEvidence, .undeterminedNeedsEvidence,
              [.inputFact "f_notification_annex37_3_filed_at_customs_pct137_17" []]⟩) ∧
    (evalArt414s18RevocationNoticeAndService
      ⟨.breachOfArt414_16RequirementArt414_18_1_a, .anafSpvElectronicService none⟩ =
      .value ⟨.revocableBreachArt414_16Art414_18_1_a, .undeterminedNeedsServiceDate, none,
              .undeterminedNeedsEvidence,
              [.inputFact "f_service_method_anaf_spv_electronic_service_communication_date" []]⟩) := by
  decide +kernel

end RoFiscal.Articles.Art414s11_414s18
