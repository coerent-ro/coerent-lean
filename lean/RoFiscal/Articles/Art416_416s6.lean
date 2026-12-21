-- ABOUTME: Implements Fiscal Code Arts. 416 through 416^6 (Title VIII duty-paid e-SAD movement procedures, receipt reports, outage fallback, alternative delivery proof, and RO-to-RO transit).
-- ABOUTME: Incorporates HG 1/2016 Title VIII pct. 138-138^4, CPF Art. 75 working-day arithmetic (2025-2032 holiday guard), and universal Lean kernel proofs.

import RoFiscal.Articles.Art401_417

namespace RoFiscal.Articles.Art416_416s6

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge
open RoFiscal.Articles.Art401_417

/-- All 25 active leaves from the 2026-12-10 snapshot, including the three order delegations.
    A citation establishes provenance only. -/
def art416_416s6_cites : List RoFiscal.Corpus.Cite := [
  ⟨41600, 100, 0x9f099843d6d4e619cdb8ec12c7233aa5d6ca7a9d4b46a93b650da11c1dc7a8dd⟩,
  ⟨41600, 200, 0xd30153d893565d81b555856141e6bfe3d49d1f30bac128dc39234f080a41ea13⟩,
  ⟨41600, 300, 0x22fcdddde30d088532d21bb2a5cac7137890ca6e633d2e852350afec5dc817cb⟩,
  ⟨41600, 400, 0xb528973ca18f1e6441c92c5d98bcedc83e9e123114ae492b8e37d3e3b6acceb3⟩,
  ⟨41600, 500, 0xdca1fc5096b5b1169a884846d559074d252030d4fe69eb0dee9e493e6a1454ec⟩,
  ⟨41600, 600, 0x3b51cc7ca445758b7d5bdef5feef3e2baefb7c59b5a0cc06bfc8394f2880e860⟩,
  ⟨41601, 100, 0x65497713ef6000d388aa400077ae185c0d2b29a7feccbd44925dc9e4a0a69120⟩,
  ⟨41601, 200, 0xbbb0d72cd1f00c6c9e38f2014af58dab7198aba329dc850ade240be14373fc62⟩,
  ⟨41601, 300, 0xc88a919bb3d9663389a6b913e044b386b7add10c9024552c27ef7dd25d0ca8d2⟩,
  ⟨41601, 400, 0x03673a0564cfdb7db70abea18ebaef7839345756f82375eb603523b4d82780d3⟩,
  ⟨41601, 500, 0xecfe068ecea5494f0bfd5e83359bb1589351ab6dfa5bcb4f73204169b5839521⟩,
  ⟨41602, 100, 0x8de0b70bcd1b9802d83fa028cc372d04e7840d2437e0284cf080b8c9ffdfd0bf⟩,
  ⟨41602, 200, 0x5d90a7a70eebc9cc1ddd48088493e501465585cf014f3f3c9f077b7dd93c7da4⟩,
  ⟨41602, 300, 0xbc93cc9176d76537a5937ba038982fcf7c1f029a024676021951beb0a02df536⟩,
  ⟨41602, 400, 0x8d777a8a3de550a12438151b9de45881ac30e3f111bdeebed5759bab7a2ac33f⟩,
  ⟨41603, 100, 0xefd1efa10d56994a2e25ff17415501f1250555a5dd35dea740740a2f707eba23⟩,
  ⟨41603, 200, 0x8e83b17b192efd330895b5d18b5ecf3dd58304d0a57ed771e0af05f3cf2aea6f⟩,
  ⟨41603, 300, 0x2e47fcede025ad856b3213cde0d670f4fbc23cd6b4e73564e352e676e6a8efc0⟩,
  ⟨41604, 100, 0x8f4919ff07f1920af9ff7c877cf11fda8615f5220561f48397195a815bd4e023⟩,
  ⟨41604, 200, 0xa16bfd4a0f6d8385ababf31a7e27a1cf2f0de530dd56502984a717536848b25a⟩,
  ⟨41604, 300, 0x749ff21b0b3269814c596a85d12ddd1a38dcd038ef8e1ab7a7657ad433755eda⟩,
  ⟨41604, 400, 0xab33979dd8b4280aa8ea4b58a499b7f4749979a60a84f7f250ec586cdca94316⟩,
  ⟨41605,   0, 0xaf4bc35b1f9ece1cb007f021fe1f54df486c0f1552340764ab0bfa18affa21cd⟩,
  ⟨41606, 100, 0x2121efd1893f8a1c82431ec7268b84a1bc2b6fc4509939dd91c1f36dbd788043⟩,
  ⟨41606, 200, 0x40da43c3de492a0cc0ee6e9920a281fe72406bcf88a5bd67d117503796058e35⟩
]

theorem art416_416s6_cites_fresh :
    art416_416s6_cites.length = 25 ∧
    (art416_416s6_cites.map (fun c => (c.art, c.para))).Nodup ∧
    art416_416s6_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art416_416s6_cites_reject_bit_flip :
    art416_416s6_cites.all (fun c =>
      !RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 1. Article 416 — Electronic Simplified Administrative Document (e-SAD), SARC & Destination Change
Covers `Art. 416(1)-(5)` + `HG 1/2016 pct. 138(1)-(4)` + `CPF Art. 75` (2025-2032 holiday guard).
(`Art. 416(6)` is a pure AVR presidential order delegation for the e-SAD model.)
-/

inductive Art416ValidationStatus where
  | verifiedCorrectSarcAssignedArt416_2_b
  | dataIncorrectNotifyConsignorArt416_2_a
  | pendingElectronicValidation
  | unknown
  deriving Repr, DecidableEq

inductive Art416DestinationChangeTarget where
  | noDestinationChange
  | sameConsigneeOtherPlaceSameMsArt416_5
  | backToPlaceOfDispatchArt416_5
  | differentConsigneeOrDifferentMsProhibited
  | unknown
  deriving Repr, DecidableEq

inductive Art416MovementScope where
  | dutyPaidCommercialDeliveryOrUsePct138_1
  | completelyDenaturedAlcoholBetweenRoAndAnotherMsPct138_2
  | outsideArt416
  deriving Repr, DecidableEq

structure Art416EsadFacts where
  movementScope : Option Art416MovementScope
  draftEsadUploadedInEmcsArt416_1 : Option Bool
  plannedDispatchDate : Option Day
  draftSubmissionDate : Option Day
  validationOutcome : Art416ValidationStatus
  sarcProvidedToCarrierOrAccompanyingPersonArt416_4 : Option Bool
  destinationChangeTarget : Art416DestinationChangeTarget
  destinationChangeDraftSubmittedInEmcsArt416_5 : Option Bool
  deriving Repr, DecidableEq

inductive Art416DispatchStatus where
  | outsideArt416
  | dispatchAuthorizedSarcAssignedForwardingRequiredArt416_2_3
  | blockedMissingDraftEsadSubmissionArt416_1
  | blockedSubmittedOutside7WorkingDayWindowPct138_3
  | rejectedIncorrectDataNotifyConsignorArt416_2_a
  | blockedCarrierMissingSarcArt416_4
  | awaitingElectronicValidationAndSarc
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art416RedirectionStatus where
  | notApplicableOutsideArt416
  | redirectionBlockedNoAuthorizedDispatchArt416_5
  | noRedirectionRequested
  | redirectionPermittedViaEmcsArt416_5
  | redirectionBlockedMissingEmcsDraftArt416_5
  | redirectionProhibitedWrongConsigneeOrMsArt416_5
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art416EsadResult where
  dispatchStatus : Art416DispatchStatus
  redirectionStatus : Art416RedirectionStatus
  earliestSubmissionWindow : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveArt416Redirection (dispatch : Art416DispatchStatus)
    (target : Art416DestinationChangeTarget) (draftSubmitted : Option Bool) : Art416RedirectionStatus :=
  match target with
  | .noDestinationChange => .noRedirectionRequested
  | .differentConsigneeOrDifferentMsProhibited => .redirectionProhibitedWrongConsigneeOrMsArt416_5
  | .unknown => .undeterminedNeedsEvidence
  | .sameConsigneeOtherPlaceSameMsArt416_5
  | .backToPlaceOfDispatchArt416_5 =>
      match dispatch with
      | .dispatchAuthorizedSarcAssignedForwardingRequiredArt416_2_3 =>
          match draftSubmitted with
          | some true => .redirectionPermittedViaEmcsArt416_5
          | some false => .redirectionBlockedMissingEmcsDraftArt416_5
          | none => .undeterminedNeedsEvidence
      | .needsEvidence => .undeterminedNeedsEvidence
      | _ => .redirectionBlockedNoAuthorizedDispatchArt416_5

private def art416EsadMissingFacts (f : Art416EsadFacts)
    (dispatch : Art416DispatchStatus) (redirection : Art416RedirectionStatus) : List FactKey :=
  (if dispatch == .needsEvidence then
    (if f.movementScope.isNone then [.inputFact "f_movement_scope" []] else []) ++
    (if f.draftEsadUploadedInEmcsArt416_1.isNone then
      [.inputFact "f_draft_esad_uploaded_in_emcs_art416_1" []] else []) ++
    (if f.plannedDispatchDate.isNone then [.inputFact "f_planned_dispatch_date" []] else []) ++
    (if f.draftSubmissionDate.isNone then [.inputFact "f_draft_submission_date" []] else []) ++
    (if f.validationOutcome == .unknown then [.inputFact "f_validation_outcome" []] else []) ++
    (if f.sarcProvidedToCarrierOrAccompanyingPersonArt416_4.isNone then
      [.inputFact "f_sarc_provided_to_carrier_or_accompanying_person_art416_4" []] else [])
  else []) ++
  (if redirection == .undeterminedNeedsEvidence then
    if f.destinationChangeTarget == .sameConsigneeOtherPlaceSameMsArt416_5 ||
       f.destinationChangeTarget == .backToPlaceOfDispatchArt416_5 then
      if dispatch != .needsEvidence && f.destinationChangeDraftSubmittedInEmcsArt416_5.isNone then
        [.inputFact "f_destination_change_draft_submitted_in_emcs_art416_5" []]
      else []
    else if f.destinationChangeTarget == .unknown then
      [.inputFact "f_destination_change_target" []]
    else []
  else [])

/-- Both HG pct. 138(1) duty-paid deliveries and pct. 138(2) cross-border movements of
    completely denatured alcohol require the e-SAD. SARC issuance authorizes initiation.
    Art. 416(3) requires onward forwarding but issuance alone does not prove that it occurred. -/
def evalArt416EsadSubmissionAndRedirection (f : Art416EsadFacts) : Verdict Art416EsadResult :=
  let finish (status : Art416DispatchStatus) (earliest : Option Day) : Verdict Art416EsadResult :=
    let redir := resolveArt416Redirection status f.destinationChangeTarget
      f.destinationChangeDraftSubmittedInEmcsArt416_5
    .value ⟨status, redir, earliest, art416EsadMissingFacts f status redir⟩
  if f.movementScope == some .outsideArt416 then
    .value ⟨.outsideArt416, .notApplicableOutsideArt416, none, []⟩
  else if f.draftEsadUploadedInEmcsArt416_1 == some false then
    finish .blockedMissingDraftEsadSubmissionArt416_1 none
  else if f.validationOutcome == .dataIncorrectNotifyConsignorArt416_2_a then
    finish .rejectedIncorrectDataNotifyConsignorArt416_2_a none
  else if f.validationOutcome == .pendingElectronicValidation then
    finish .awaitingElectronicValidationAndSarc none
  else if f.sarcProvidedToCarrierOrAccompanyingPersonArt416_4 == some false then
    finish .blockedCarrierMissingSarcArt416_4 none
  else
    match f.plannedDispatchDate with
    | none => finish .needsEvidence none
    | some dispatch =>
        if f.draftSubmissionDate.any (fun d => decide (dispatch < d)) then
          finish .blockedSubmittedOutside7WorkingDayWindowPct138_3 none
        else
          Core.Verdict.bind (subtractWorkingDaysVerdict dispatch 7) fun earliest =>
            if f.draftSubmissionDate.any (fun d => decide (d < earliest)) then
              finish .blockedSubmittedOutside7WorkingDayWindowPct138_3 (some earliest)
            else if f.movementScope.isSome && f.draftEsadUploadedInEmcsArt416_1 == some true &&
                    f.draftSubmissionDate.isSome && f.validationOutcome == .verifiedCorrectSarcAssignedArt416_2_b &&
                    f.sarcProvidedToCarrierOrAccompanyingPersonArt416_4 == some true then
              finish .dispatchAuthorizedSarcAssignedForwardingRequiredArt416_2_3 (some earliest)
            else
              finish .needsEvidence (some earliest)

/-!
## 2. Article 416^1 — Receipt Report, 5-Working-Day Deadline, Evidentiary Effect & Origin Refund
Covers `Art. 416^1(1)-(4)` + `HG 1/2016 pct. 138^1` + `CPF Art. 75`.
(`Art. 416^1(5)` is a pure AVR presidential order delegation for Art. 395(1) recipients.)
-/

inductive Art416_1ReportValidation where
  | verifiedCorrectRegisteredAndForwardedArt416_1_2_b
  | dataIncorrectNotifyConsigneeArt416_1_2_a
  | pendingValidation
  | unknown
  deriving Repr, DecidableEq

structure Art416_1ReceiptReportFacts where
  arrivalConfirmedArt416_1_1_a : Option Bool
  goodsRetainedUntilExcisePaymentArt416_1_1_b : Option Bool
  movementEndDate : Option Day
  receiptReportSubmissionDate : Option Day
  lateSubmissionJustifiedArt416_1_1_c : Option Bool
  reportValidation : Art416_1ReportValidation
  originMsRefundRequestedArt416_1_4 : Option Bool
  deriving Repr, DecidableEq

inductive Art416_1ReceiptComplianceStatus where
  | invalidSubmissionBeforeMovementEndArt416_1_1_c
  | compliantRegisteredAndForwardedToConsignorArt416_1_2_3
  | compliantLateSubmissionDulyJustifiedArt416_1_1_c
  | nonCompliantLateUnjustifiedSubmissionArt416_1_1_c
  | nonCompliantMissingArrivalOrRetentionDutyArt416_1_1_a_b
  | rejectedIncorrectReportDataNotifyConsigneeArt416_1_2_a
  | awaitingElectronicValidation
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art416_1OriginRefundStatus where
  | reimbursementNotEstablishedNoncompliantReportArt416_1_4
  | eligibleForOriginMsReimbursementArt416_1_4
  | noRefundRequested
  | blockedMissingRegisteredReceiptReportArt416_1_4
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art416_1ReceiptReportResult where
  receiptComplianceStatus : Art416_1ReceiptComplianceStatus
  originRefundStatus : Art416_1OriginRefundStatus
  submissionDeadline : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- Only a compliant, registered report can establish the basis for reimbursement here.
    An irregular report does not establish a final refusal by the dispatch Member State. -/
private def resolveArt416_1Refund (requested : Option Bool) (status : Art416_1ReceiptComplianceStatus) :
    Art416_1OriginRefundStatus :=
  match requested with
  | some false => .noRefundRequested
  | none => .undeterminedNeedsEvidence
  | some true =>
      match status with
      | .compliantRegisteredAndForwardedToConsignorArt416_1_2_3
      | .compliantLateSubmissionDulyJustifiedArt416_1_1_c => .eligibleForOriginMsReimbursementArt416_1_4
      | .needsEvidence => .undeterminedNeedsEvidence
      | .rejectedIncorrectReportDataNotifyConsigneeArt416_1_2_a
      | .awaitingElectronicValidation => .blockedMissingRegisteredReceiptReportArt416_1_4
      | _ => .reimbursementNotEstablishedNoncompliantReportArt416_1_4

private def art416_1ReceiptMissingFacts (f : Art416_1ReceiptReportFacts)
    (status : Art416_1ReceiptComplianceStatus) (refund : Art416_1OriginRefundStatus)
    (due : Option Day) : List FactKey :=
  (if status == .needsEvidence then
    let isLate :=
      match due, f.receiptReportSubmissionDate with
      | some d, some sub => decide (d < sub)
      | _, _ => false
    (if f.arrivalConfirmedArt416_1_1_a.isNone then
      [.inputFact "f_arrival_confirmed_art416_1_1_a" []] else []) ++
    (if f.goodsRetainedUntilExcisePaymentArt416_1_1_b.isNone then
      [.inputFact "f_goods_retained_until_excise_payment_art416_1_1_b" []] else []) ++
    (if f.movementEndDate.isNone then [.inputFact "f_movement_end_date" []] else []) ++
    (if f.receiptReportSubmissionDate.isNone then
      [.inputFact "f_receipt_report_submission_date" []] else []) ++
    (if f.reportValidation == .unknown then [.inputFact "f_report_validation" []] else []) ++
    (if isLate && f.lateSubmissionJustifiedArt416_1_1_c.isNone then
      [.inputFact "f_late_submission_justified_art416_1_1_c" []] else [])
  else []) ++
  (if refund == .undeterminedNeedsEvidence && f.originMsRefundRequestedArt416_1_4.isNone then
    [.inputFact "f_origin_ms_refund_requested_art416_1_4" []]
  else [])

/-- Art. 416^1(1)-(4) and HG pct. 138^1. The filing interval starts at movement end.
    Only the upper bound depends on the working-day calendar. -/
def evalArt416s1ReceiptReportAndRefund (f : Art416_1ReceiptReportFacts) :
    Verdict Art416_1ReceiptReportResult :=
  let finish (status : Art416_1ReceiptComplianceStatus) (due : Option Day) :
      Verdict Art416_1ReceiptReportResult :=
    let refund := resolveArt416_1Refund f.originMsRefundRequestedArt416_1_4 status
    .value ⟨status, refund, due, art416_1ReceiptMissingFacts f status refund due⟩
  if f.arrivalConfirmedArt416_1_1_a == some false ||
     f.goodsRetainedUntilExcisePaymentArt416_1_1_b == some false then
    finish .nonCompliantMissingArrivalOrRetentionDutyArt416_1_1_a_b none
  else if f.movementEndDate.any (fun d => f.receiptReportSubmissionDate.any (fun sub => decide (sub < d))) then
    finish .invalidSubmissionBeforeMovementEndArt416_1_1_c none
  else if f.reportValidation == .dataIncorrectNotifyConsigneeArt416_1_2_a then
    finish .rejectedIncorrectReportDataNotifyConsigneeArt416_1_2_a none
  else if f.reportValidation == .pendingValidation then
    finish .awaitingElectronicValidation none
  else
    match f.movementEndDate with
    | none => finish .needsEvidence none
    | some endDay =>
        Core.Verdict.bind (addWorkingDaysVerdict endDay 5) fun due =>
          let late := f.receiptReportSubmissionDate.any (fun sub => decide (due < sub))
          if late && f.lateSubmissionJustifiedArt416_1_1_c == some false then
            finish .nonCompliantLateUnjustifiedSubmissionArt416_1_1_c (some due)
          else if f.arrivalConfirmedArt416_1_1_a != some true ||
                  f.goodsRetainedUntilExcisePaymentArt416_1_1_b != some true ||
                  f.reportValidation != .verifiedCorrectRegisteredAndForwardedArt416_1_2_b ||
                  f.receiptReportSubmissionDate.isNone ||
                  (late && f.lateSubmissionJustifiedArt416_1_1_c.isNone) then
            finish .needsEvidence (some due)
          else if late then
            finish .compliantLateSubmissionDulyJustifiedArt416_1_1_c (some due)
          else
            finish .compliantRegisteredAndForwardedToConsignorArt416_1_2_3 (some due)

/-!
## 3. Article 416^2 — Fallback Procedure & Data Recovery at Dispatch (EMCS Outage)
Covers `Art. 416^2(1)-(4)` + `HG 1/2016 pct. 138^2`.
-/

inductive Art416_2OutageScenario where
  | initialDispatchOutageArt416_2_1
      (fallbackDocMatchingDraftEsadArt416_2_1_a : Option Bool)
      (priorNoticeCentralCustomsWithTerritorialRefPct138_2_1 : Option Bool)
      (centralCustomsSarcAssignedBeforeDispatchPct138_2_1 : Option Bool)
      (outageImputableToConsignorArt416_2_1_b : Option Bool)
      (reasonsRequestedByCustomsArt416_2_1_b : Option Bool)
      (reasonsProvidedBeforeDispatchArt416_2_1_b : Option Bool)
  | changeDestinationDuringOutageArt416_2_4
      (target : Art416DestinationChangeTarget)
      (alternativeCommunicationUsed : Option Bool)
      (priorNoticeToDispatchAuthority : Option Bool)
  deriving Repr, DecidableEq

structure Art416_2DispatchFallbackFacts where
  emcsUnavailableInRoAtDispatch : Option Bool
  scenario : Art416_2OutageScenario
  emcsRestored : Option Bool
  postRecoveryDraftEsadSubmittedArt416_2_2 : Option Bool
  postRecoveryEsadValidatedCorrectArt416_2_2 : Option Bool
  fallbackCopyKeptInConsignorRecordsArt416_2_3 : Option Bool
  deriving Repr, DecidableEq

inductive Art416_2DispatchFallbackStatus where
  | fallbackDispatchPermittedUponCentralCustomsSarcPct138_2_1
  | fallbackRedirectionPermittedArt416_2_4
  | blockedEmcsAvailableMustUseStandardArt416
  | blockedMissingFallbackDocOrPriorCustomsNoticeArt416_2_1
  | blockedMissingCentralCustomsSarcPct138_2_1
  | blockedMissingRequestedOutageReasonsArt416_2_1_b
  | blockedMissingAlternativeCommunicationOrNoticeArt416_2_4
  | noRedirectionRequested
  | blockedProhibitedRedirectionTargetArt416_5
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art416_2RecoveryStatus where
  | recoveredEsadReplacesFallbackDocumentArt416_2_2
  | recoveryPendingSubmitDraftEsadImmediatelyArt416_2_2
  | recoveryPendingElectronicValidationArt416_2_2
  | awaitingEmcsRestoration
  | notApplicableStandardEmcsActive
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art416_2RecordKeepingStatus where
  | compliantFallbackCopyKeptArt416_2_3
  | breachMissingFallbackCopyInRecordsArt416_2_3
  | notApplicableStandardEmcsActive
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art416_2DispatchFallbackResult where
  dispatchFallbackStatus : Art416_2DispatchFallbackStatus
  recoveryStatus : Art416_2RecoveryStatus
  recordKeepingStatus : Art416_2RecordKeepingStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveArt416_2Recovery (restored submitted validated : Option Bool) :
    Art416_2RecoveryStatus :=
  match restored with
  | some false => .awaitingEmcsRestoration
  | none => .undeterminedNeedsEvidence
  | some true =>
      match submitted, validated with
      | some false, _ => .recoveryPendingSubmitDraftEsadImmediatelyArt416_2_2
      | some true, some true => .recoveredEsadReplacesFallbackDocumentArt416_2_2
      | some true, some false => .recoveryPendingElectronicValidationArt416_2_2
      | _, _ => .undeterminedNeedsEvidence

private def resolveArt416_2Records (kept : Option Bool) : Art416_2RecordKeepingStatus :=
  match kept with
  | some true => .compliantFallbackCopyKeptArt416_2_3
  | some false => .breachMissingFallbackCopyInRecordsArt416_2_3
  | none => .undeterminedNeedsEvidence

private def art416_2DispatchMissingFacts (f : Art416_2DispatchFallbackFacts)
    (res : Art416_2DispatchFallbackResult) : List FactKey :=
  if f.emcsUnavailableInRoAtDispatch != some true then
    if f.emcsUnavailableInRoAtDispatch.isNone then
      [.inputFact "f_emcs_unavailable_in_ro_at_dispatch" []]
    else []
  else
    (if res.dispatchFallbackStatus == .needsEvidence then
      match f.scenario with
      | .initialDispatchOutageArt416_2_1 doc notice sarc imputable requested provided =>
          (if doc.isNone then
            [.inputFact "f_scenario_initial_dispatch_outage_art416_2_1_fallback_doc_matching_draft_esad_art416_2_1_a" []]
          else []) ++
          (if notice.isNone then
            [.inputFact "f_scenario_initial_dispatch_outage_art416_2_1_prior_notice_central_customs_with_territorial_ref_pct138_2_1" []]
          else []) ++
          (if sarc.isNone then
            [.inputFact "f_scenario_initial_dispatch_outage_art416_2_1_central_customs_sarc_assigned_before_dispatch_pct138_2_1" []]
          else []) ++
          (if requested != some false && provided != some true then
            (if imputable.isNone then
              [.inputFact "f_scenario_initial_dispatch_outage_art416_2_1_outage_imputable_to_consignor_art416_2_1_b" []]
            else []) ++
            (if imputable == some true then
              (if requested.isNone then
                [.inputFact "f_scenario_initial_dispatch_outage_art416_2_1_reasons_requested_by_customs_art416_2_1_b" []]
              else []) ++
              (if requested == some true && provided.isNone then
                [.inputFact "f_scenario_initial_dispatch_outage_art416_2_1_reasons_provided_before_dispatch_art416_2_1_b" []]
              else [])
            else [])
          else [])
      | .changeDestinationDuringOutageArt416_2_4 target altOpt priorOpt =>
          if target == .unknown then
            [.inputFact "f_scenario_change_destination_during_outage_art416_2_4_target" []]
          else
            (if altOpt.isNone then
              [.inputFact "f_scenario_change_destination_during_outage_art416_2_4_alternative_communication_used" []]
            else []) ++
            (if priorOpt.isNone then
              [.inputFact "f_scenario_change_destination_during_outage_art416_2_4_prior_notice_to_dispatch_authority" []]
            else [])
    else []) ++
    (if res.recoveryStatus == .undeterminedNeedsEvidence then
      (if f.emcsRestored.isNone then [.inputFact "f_emcs_restored" []] else []) ++
      (if f.emcsRestored == some true then
        (if f.postRecoveryDraftEsadSubmittedArt416_2_2.isNone then
          [.inputFact "f_post_recovery_draft_esad_submitted_art416_2_2" []] else []) ++
        (if f.postRecoveryDraftEsadSubmittedArt416_2_2 == some true &&
            f.postRecoveryEsadValidatedCorrectArt416_2_2.isNone then
          [.inputFact "f_post_recovery_esad_validated_correct_art416_2_2" []] else [])
      else [])
    else []) ++
    (if res.recordKeepingStatus == .undeterminedNeedsEvidence &&
        f.fallbackCopyKeptInConsignorRecordsArt416_2_3.isNone then
      [.inputFact "f_fallback_copy_kept_in_consignor_records_art416_2_3" []]
    else [])

/-- `Art. 416^2(1)-(4)` & `HG 1/2016 pct. 138^2`: Evaluates fallback dispatch and destination-change
    conditions during Romanian EMCS outage (matching document, prior notice with territorial
    reference, central customs SARC, requested reasons for imputable outages and destination limits), e-SAD recovery
    and replacement, and mandatory consignor record-keeping of the fallback document copy. -/
def evalArt416s2DispatchOutageFallback (f : Art416_2DispatchFallbackFacts) :
    Verdict Art416_2DispatchFallbackResult :=
  let res : Art416_2DispatchFallbackResult :=
    match f.emcsUnavailableInRoAtDispatch with
    | some false =>
        ⟨.blockedEmcsAvailableMustUseStandardArt416,
          .notApplicableStandardEmcsActive, .notApplicableStandardEmcsActive, []⟩
    | none => ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
    | some true =>
        let recSt := resolveArt416_2Recovery f.emcsRestored f.postRecoveryDraftEsadSubmittedArt416_2_2
          f.postRecoveryEsadValidatedCorrectArt416_2_2
        let rkSt := resolveArt416_2Records f.fallbackCopyKeptInConsignorRecordsArt416_2_3
        match f.scenario with
        | .initialDispatchOutageArt416_2_1 doc notice sarc imputable requested provided =>
            let reasonsSatisfied := imputable == some false || requested == some false || provided == some true
            let status : Art416_2DispatchFallbackStatus :=
              if doc == some false || notice == some false then
                .blockedMissingFallbackDocOrPriorCustomsNoticeArt416_2_1
              else if sarc == some false then
                .blockedMissingCentralCustomsSarcPct138_2_1
              else if imputable == some true && requested == some true && provided == some false then
                .blockedMissingRequestedOutageReasonsArt416_2_1_b
              else if doc == some true && notice == some true && sarc == some true && reasonsSatisfied then
                .fallbackDispatchPermittedUponCentralCustomsSarcPct138_2_1
              else
                .needsEvidence
            ⟨status, recSt, rkSt, []⟩
        | .changeDestinationDuringOutageArt416_2_4 target altOpt priorOpt =>
            match target with
            | .differentConsigneeOrDifferentMsProhibited =>
                ⟨.blockedProhibitedRedirectionTargetArt416_5, recSt, rkSt, []⟩
            | .noDestinationChange => ⟨.noRedirectionRequested, recSt, rkSt, []⟩
            | .unknown => ⟨.needsEvidence, recSt, rkSt, []⟩
            | .sameConsigneeOtherPlaceSameMsArt416_5 | .backToPlaceOfDispatchArt416_5 =>
                if altOpt == some false || priorOpt == some false then
                  ⟨.blockedMissingAlternativeCommunicationOrNoticeArt416_2_4, recSt, rkSt, []⟩
                else if altOpt == some true && priorOpt == some true then
                  ⟨.fallbackRedirectionPermittedArt416_2_4, recSt, rkSt, []⟩
                else
                  ⟨.needsEvidence, recSt, rkSt, []⟩
  .value { res with missingFacts := art416_2DispatchMissingFacts f res }

/-!
## 4. Article 416^3 — Fallback Receipt Report & Data Recovery at Destination
Covers `Art. 416^3(1)-(3)` + `HG 1/2016 pct. 138^3`.
Keeps Art. 416^3(1) filing waiver and Art. 416^3(2) forwarding waiver strictly separate.
-/

inductive Art416_3FallbackTrigger where
  | emcsUnavailableInRoAtReceiptArt416_3_1
  | dispatchArt416_2_2RecoveryNotCompletedArt416_3_1
  | neitherEmcsAvailableAndDispatchRecovered
  | unknown
  deriving Repr, DecidableEq

structure Art416_3FallbackReceiptFacts where
  trigger : Art416_3FallbackTrigger
  filingFullyJustifiedWaiverArt416_3_1 : Option Bool
  fallbackReceiptAnnex37_4SubmittedWithSameData : Option Bool
  canPromptlySubmitElectronicReportArt416_3_2 : Option Bool
  forwardingFullyJustifiedWaiverArt416_3_2 : Option Bool
  systemRestoredOrDispatchRecoveredArt416_3_3 : Option Bool
  postRecoveryElectronicReportSubmittedArt416_3_3 : Option Bool
  postRecoveryReportValidationArt416_3_3 : Option Art416_1ReportValidation
  deriving Repr, DecidableEq

inductive Art416_3FilingStatus where
  | fallbackReceiptReportFiledCompliantArt416_3_1
  | fallbackReceiptFilingRequiredAnnex37_4Art416_3_1
  | fallbackReceiptFilingWaivedDulyJustifiedArt416_3_1
  | standardElectronicArt416_1Applies
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art416_3ForwardingStatus where
  | roAuthorityForwardsCopyToDispatchMsAndConsignorArt416_3_2
  | forwardingWaivedPromptElectronicReportPossibleArt416_3_2
  | forwardingWaivedDulyJustifiedCaseArt416_3_2
  | notApplicableNoFallbackReportToForward
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art416_3RecoveryStatus where
  | postRecoveryReportVerifiedRegisteredAndForwardedArt416_3_3
  | postRecoveryReportIncorrectNotifyConsigneeArt416_3_3
  | postRecoveryReportAwaitingValidationArt416_3_3
  | mustSubmitElectronicReportImmediatelyArt416_3_3
  | awaitingRestorationOrDispatchRecovery
  | notApplicableStandardElectronicApplies
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art416_3FallbackReceiptResult where
  filingStatus : Art416_3FilingStatus
  forwardingStatus : Art416_3ForwardingStatus
  recoveryStatus : Art416_3RecoveryStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveArt416_3Recovery (restored submitted : Option Bool)
    (validation : Option Art416_1ReportValidation) : Art416_3RecoveryStatus :=
  match restored, submitted, validation with
  | some false, _, _ => .awaitingRestorationOrDispatchRecovery
  | some true, some false, _ => .mustSubmitElectronicReportImmediatelyArt416_3_3
  | some true, some true, some .verifiedCorrectRegisteredAndForwardedArt416_1_2_b =>
      .postRecoveryReportVerifiedRegisteredAndForwardedArt416_3_3
  | some true, some true, some .dataIncorrectNotifyConsigneeArt416_1_2_a =>
      .postRecoveryReportIncorrectNotifyConsigneeArt416_3_3
  | some true, some true, some .pendingValidation => .postRecoveryReportAwaitingValidationArt416_3_3
  | _, _, _ => .undeterminedNeedsEvidence

private def art416_3FallbackReceiptMissingFacts (f : Art416_3FallbackReceiptFacts)
    (res : Art416_3FallbackReceiptResult) : List FactKey :=
  if f.trigger == .unknown then [.inputFact "f_trigger" []]
  else
    (if res.filingStatus == .needsEvidence then
      (if f.filingFullyJustifiedWaiverArt416_3_1.isNone then
        [.inputFact "f_filing_fully_justified_waiver_art416_3_1" []] else []) ++
      (if f.fallbackReceiptAnnex37_4SubmittedWithSameData.isNone then
        [.inputFact "f_fallback_receipt_annex37_4_submitted_with_same_data" []] else [])
    else []) ++
    (if res.forwardingStatus == .undeterminedNeedsEvidence &&
        f.fallbackReceiptAnnex37_4SubmittedWithSameData == some true then
      (if f.canPromptlySubmitElectronicReportArt416_3_2.isNone then
        [.inputFact "f_can_promptly_submit_electronic_report_art416_3_2" []] else []) ++
      (if f.forwardingFullyJustifiedWaiverArt416_3_2.isNone then
        [.inputFact "f_forwarding_fully_justified_waiver_art416_3_2" []] else [])
    else []) ++
    (if res.recoveryStatus == .undeterminedNeedsEvidence then
      (if f.systemRestoredOrDispatchRecoveredArt416_3_3.isNone then
        [.inputFact "f_system_restored_or_dispatch_recovered_art416_3_3" []] else []) ++
      (if f.systemRestoredOrDispatchRecoveredArt416_3_3 == some true then
        (if f.postRecoveryElectronicReportSubmittedArt416_3_3.isNone then
          [.inputFact "f_post_recovery_electronic_report_submitted_art416_3_3" []] else []) ++
        (if f.postRecoveryElectronicReportSubmittedArt416_3_3 == some true &&
            (f.postRecoveryReportValidationArt416_3_3.isNone ||
             f.postRecoveryReportValidationArt416_3_3 == some .unknown) then
          [.inputFact "f_post_recovery_report_validation_art416_3_3" []] else [])
      else [])
    else [])

/-- Art. 416^3(1)-(3) and HG pct. 138^3. An actual Annex 37^4 filing is assessed as filed
    even if a filing exception was available. Only a filed copy engages the separate forwarding
    exceptions. Recovery independently requires Art. 416^1(2)-(3) verification and forwarding. -/
def evalArt416s3FallbackReceiptReport (f : Art416_3FallbackReceiptFacts) :
    Verdict Art416_3FallbackReceiptResult :=
  let res : Art416_3FallbackReceiptResult :=
    match f.trigger with
    | .neitherEmcsAvailableAndDispatchRecovered =>
        ⟨.standardElectronicArt416_1Applies, .notApplicableNoFallbackReportToForward,
          .notApplicableStandardElectronicApplies, []⟩
    | .unknown => ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
    | .emcsUnavailableInRoAtReceiptArt416_3_1
    | .dispatchArt416_2_2RecoveryNotCompletedArt416_3_1 =>
        let recovery := resolveArt416_3Recovery f.systemRestoredOrDispatchRecoveredArt416_3_3
          f.postRecoveryElectronicReportSubmittedArt416_3_3 f.postRecoveryReportValidationArt416_3_3
        match f.fallbackReceiptAnnex37_4SubmittedWithSameData, f.filingFullyJustifiedWaiverArt416_3_1 with
        | some true, _ =>
            let forwarding : Art416_3ForwardingStatus :=
              match f.canPromptlySubmitElectronicReportArt416_3_2, f.forwardingFullyJustifiedWaiverArt416_3_2 with
              | some true, _ => .forwardingWaivedPromptElectronicReportPossibleArt416_3_2
              | _, some true => .forwardingWaivedDulyJustifiedCaseArt416_3_2
              | some false, some false => .roAuthorityForwardsCopyToDispatchMsAndConsignorArt416_3_2
              | _, _ => .undeterminedNeedsEvidence
            ⟨.fallbackReceiptReportFiledCompliantArt416_3_1, forwarding, recovery, []⟩
        | _, some true =>
            ⟨.fallbackReceiptFilingWaivedDulyJustifiedArt416_3_1, .notApplicableNoFallbackReportToForward, recovery, []⟩
        | some false, some false =>
            ⟨.fallbackReceiptFilingRequiredAnnex37_4Art416_3_1, .notApplicableNoFallbackReportToForward, recovery, []⟩
        | some false, none => ⟨.needsEvidence, .notApplicableNoFallbackReportToForward, recovery, []⟩
        | none, _ => ⟨.needsEvidence, .undeterminedNeedsEvidence, recovery, []⟩
  .value { res with missingFacts := art416_3FallbackReceiptMissingFacts f res }

/-!
## 5. Article 416^4 — Alternative Proofs of Delivery (Duty-Paid Movements)
Covers `Art. 416^4(1)-(3)` + `HG 1/2016 pct. 138^4`.
(`Art. 416^4(4)` is a pure AVR presidential order delegation.)
-/

inductive Art416_4ProofPath where
  | electronicReceiptReportArt416_1_1
  | absenceDueToArt416_3OutageUseFallbackProcedure
  | alternativeRoAuthorityEndorsementArt416_4_2
      (roAuthorityEndorsedDelivery : Option Bool)
      (art416_3FallbackReportPresented : Option Bool)
      (otherAppropriateDeliveryEvidencePresented : Option Bool)
      (dispatchMsAcceptedEndorsementArt416_4_3 : Option Bool)
  | destinationMsAuthorityConfirmationPct138_4_2
      (destMsAuthorityConfirmedClosure : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art416_4AlternativeProofFacts where
  proofPath : Art416_4ProofPath
  deriving Repr, DecidableEq

inductive Art416_4DeliveryProofStatus where
  | provedByElectronicReceiptReportArt416_4_1
  | provedByAcceptedRoEndorsementSufficientForFormalitiesAndExciseArt416_4_3
  | roEndorsementIssuedAwaitingDispatchMsAcceptanceArt416_4_2_3
  | movementClosedByDestinationMsConfirmationPct138_4_2
  | missingDestinationMsClosureConfirmationPct138_4_2
  | routeToArt416_3FallbackReceiptProcedure
  | insufficientMissingRoEndorsementOrAppropriateEvidenceArt416_4_2
  | rejectedDispatchMsDidNotAcceptEndorsementArt416_4_3
  | needsEvidence
  deriving Repr, DecidableEq

structure Art416_4AlternativeProofResult where
  deliveryProofStatus : Art416_4DeliveryProofStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art416_4AlternativeProofMissingFacts (f : Art416_4AlternativeProofFacts)
    (status : Art416_4DeliveryProofStatus) : List FactKey :=
  if status != .needsEvidence && status != .roEndorsementIssuedAwaitingDispatchMsAcceptanceArt416_4_2_3 then []
  else
    match f.proofPath with
    | .alternativeRoAuthorityEndorsementArt416_4_2 endOpt fbOpt otherOpt accOpt =>
        (if endOpt.isNone then
          [.inputFact "f_proof_path_alternative_ro_authority_endorsement_art416_4_2_ro_authority_endorsed_delivery" []]
        else []) ++
        (if fbOpt != some true && otherOpt != some true then
          (if fbOpt.isNone then
            [.inputFact "f_proof_path_alternative_ro_authority_endorsement_art416_4_2_art416_3_fallback_report_presented" []]
          else []) ++
          (if otherOpt.isNone then
            [.inputFact "f_proof_path_alternative_ro_authority_endorsement_art416_4_2_other_appropriate_delivery_evidence_presented" []]
          else [])
        else []) ++
        (if accOpt.isNone then
          [.inputFact "f_proof_path_alternative_ro_authority_endorsement_art416_4_2_dispatch_ms_accepted_endorsement_art416_4_3" []]
        else [])
    | .destinationMsAuthorityConfirmationPct138_4_2 none =>
        [.inputFact "f_proof_path_destination_ms_authority_confirmation_pct138_4_2_dest_ms_authority_confirmed_closure" []]
    | .unknown => [.inputFact "f_proof_path" []]
    | _ => []

/-- `Art. 416^4(1)-(3)` & `HG 1/2016 pct. 138^4`: Evaluates primary proof via the Art. 416^1(1)
    electronic receipt report, alternative Romanian authority endorsement based on the Art. 416^3(1)
    fallback receipt report or other appropriate evidence when absence is not due to Art. 416^3,
    dispatch-MS acceptance establishing full payment/formalities proof, and destination-MS closure
    confirmation under HG pct. 138^4(2). -/
def evalArt416s4AlternativeDeliveryProof (f : Art416_4AlternativeProofFacts) :
    Verdict Art416_4AlternativeProofResult :=
  let status : Art416_4DeliveryProofStatus :=
    match f.proofPath with
    | .electronicReceiptReportArt416_1_1 => .provedByElectronicReceiptReportArt416_4_1
    | .absenceDueToArt416_3OutageUseFallbackProcedure => .routeToArt416_3FallbackReceiptProcedure
    | .unknown => .needsEvidence
    | .destinationMsAuthorityConfirmationPct138_4_2 confOpt =>
        match confOpt with
        | some true => .movementClosedByDestinationMsConfirmationPct138_4_2
        | some false => .missingDestinationMsClosureConfirmationPct138_4_2
        | none => .needsEvidence
    | .alternativeRoAuthorityEndorsementArt416_4_2 endOpt fbOpt otherOpt accOpt =>
        if endOpt == some false then
          .insufficientMissingRoEndorsementOrAppropriateEvidenceArt416_4_2
        else if fbOpt == some false && otherOpt == some false then
          .insufficientMissingRoEndorsementOrAppropriateEvidenceArt416_4_2
        else if endOpt == none then
          .needsEvidence
        else if fbOpt == some true || otherOpt == some true then
          match accOpt with
          | some true => .provedByAcceptedRoEndorsementSufficientForFormalitiesAndExciseArt416_4_3
          | some false => .rejectedDispatchMsDidNotAcceptEndorsementArt416_4_3
          | none => .roEndorsementIssuedAwaitingDispatchMsAcceptanceArt416_4_2_3
        else
          .needsEvidence
  .value ⟨status, art416_4AlternativeProofMissingFacts f status⟩

/-!
## 6. Articles 416^5 & 416^6 — Bilateral EMCS Derogation & RO-to-RO Movements Transiting Another MS
Covers `Art. 416^5`, `Art. 416^6(1)-(2)`.
-/

inductive Art416_5To6RouteScenario where
  | bilateralIntraEuDerogationArt416_5
      (bilateralOrMultilateralAgreementInForce : Option Bool)
      (agreementConditionsMet : Option Bool)
  | roToRoViaOtherMsStandardArt416_6_1
      (coveredByEsadWithAppropriateItineraryArt416_6_1_a : Option Bool)
      (consigneeAttestsReceiptPerDestAuthorityArt416_6_1_b : Option Bool)
      (consignorAndConsigneeAcceptControlsArt416_6_1_c : Option Bool)
  | roToRoViaOtherMsFrequentSimplifiedArt416_6_2
      (movementsFrequentAndRegular : Option Bool)
      (mutualMsAgreementInForce : Option Bool)
      (agreementConditionsMet : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art416_5To6SimplifiedTransitFacts where
  scenario : Art416_5To6RouteScenario
  deriving Repr, DecidableEq

inductive Art416_5To6ComplianceStatus where
  | bilateralSimplifiedProcedurePermittedArt416_5
  | roToRoTransitCompliantArt416_6_1
  | roToRoFrequentSimplifiedPermittedArt416_6_2
  | standardEmcsArt416AppliesNoAgreementInForce
  | standardTransitAppliesNotFrequentAndRegularArt416_6_2
  | nonCompliantMissingArt416_6_1TransitRequirements
  | nonCompliantAgreementConditionsNotMet
  | needsEvidence
  deriving Repr, DecidableEq

structure Art416_5To6SimplifiedTransitResult where
  complianceStatus : Art416_5To6ComplianceStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art416_5To6MissingFacts (f : Art416_5To6SimplifiedTransitFacts)
    (status : Art416_5To6ComplianceStatus) : List FactKey :=
  if status != .needsEvidence then []
  else
    match f.scenario with
    | .unknown => [.inputFact "f_scenario" []]
    | .bilateralIntraEuDerogationArt416_5 agrOpt condOpt =>
        (if agrOpt.isNone then
          [.inputFact "f_scenario_bilateral_intra_eu_derogation_art416_5_bilateral_or_multilateral_agreement_in_force" []]
        else []) ++
        (if condOpt.isNone then
          [.inputFact "f_scenario_bilateral_intra_eu_derogation_art416_5_agreement_conditions_met" []]
        else [])
    | .roToRoViaOtherMsStandardArt416_6_1 esadOpt attOpt ctrlOpt =>
        (if esadOpt.isNone then
          [.inputFact "f_scenario_ro_to_ro_via_other_ms_standard_art416_6_1_covered_by_esad_with_appropriate_itinerary_art416_6_1_a" []]
        else []) ++
        (if attOpt.isNone then
          [.inputFact "f_scenario_ro_to_ro_via_other_ms_standard_art416_6_1_consignee_attests_receipt_per_dest_authority_art416_6_1_b" []]
        else []) ++
        (if ctrlOpt.isNone then
          [.inputFact "f_scenario_ro_to_ro_via_other_ms_standard_art416_6_1_consignor_and_consignee_accept_controls_art416_6_1_c" []]
        else [])
    | .roToRoViaOtherMsFrequentSimplifiedArt416_6_2 freqOpt agrOpt condOpt =>
        (if freqOpt.isNone then
          [.inputFact "f_scenario_ro_to_ro_via_other_ms_frequent_simplified_art416_6_2_movements_frequent_and_regular" []]
        else []) ++
        (if agrOpt.isNone then
          [.inputFact "f_scenario_ro_to_ro_via_other_ms_frequent_simplified_art416_6_2_mutual_ms_agreement_in_force" []]
        else []) ++
        (if condOpt.isNone then
          [.inputFact "f_scenario_ro_to_ro_via_other_ms_frequent_simplified_art416_6_2_agreement_conditions_met" []]
        else [])

/-- `Art. 416^5, 416^6(1)-(2)`: Evaluates bilateral/multilateral EMCS derogations between Romania
    and other Member States, standard three-prong compliance for RO-to-RO duty-paid movements
    transiting another Member State (e-SAD + itinerary, receipt attestation, acceptance of controls),
    and mutually agreed simplifications for frequent and regular RO-to-RO transit movements. -/
def evalArt416s5To416s6SimplifiedAndRoTransit (f : Art416_5To6SimplifiedTransitFacts) :
    Verdict Art416_5To6SimplifiedTransitResult :=
  let status : Art416_5To6ComplianceStatus :=
    match f.scenario with
    | .unknown => .needsEvidence
    | .bilateralIntraEuDerogationArt416_5 agrOpt condOpt =>
        if agrOpt == some false then .standardEmcsArt416AppliesNoAgreementInForce
        else if agrOpt == some true && condOpt == some false then .nonCompliantAgreementConditionsNotMet
        else if agrOpt == some true && condOpt == some true then .bilateralSimplifiedProcedurePermittedArt416_5
        else .needsEvidence
    | .roToRoViaOtherMsStandardArt416_6_1 esadOpt attOpt ctrlOpt =>
        if esadOpt == some false || attOpt == some false || ctrlOpt == some false then
          .nonCompliantMissingArt416_6_1TransitRequirements
        else if esadOpt == some true && attOpt == some true && ctrlOpt == some true then
          .roToRoTransitCompliantArt416_6_1
        else .needsEvidence
    | .roToRoViaOtherMsFrequentSimplifiedArt416_6_2 freqOpt agrOpt condOpt =>
        if freqOpt == some false then .standardTransitAppliesNotFrequentAndRegularArt416_6_2
        else if agrOpt == some false then .standardEmcsArt416AppliesNoAgreementInForce
        else if freqOpt == some true && agrOpt == some true && condOpt == some false then
          .nonCompliantAgreementConditionsNotMet
        else if freqOpt == some true && agrOpt == some true && condOpt == some true then
          .roToRoFrequentSimplifiedPermittedArt416_6_2
        else .needsEvidence
  .value ⟨status, art416_5To6MissingFacts f status⟩

/-!
## 7. Universal Lean Kernel Proofs (`∀`) & Concrete Regressions
-/

/-- **U1 (`Art. 416(5)`)**: Changing destination to a different consignee or different Member State
    is universally prohibited under Art. 416(5) regardless of EMCS submission status. -/
theorem art416_5_different_consignee_or_ms_prohibited (dispatch : Art416DispatchStatus) (draftOpt : Option Bool) :
    resolveArt416Redirection dispatch .differentConsigneeOrDifferentMsProhibited draftOpt =
      .redirectionProhibitedWrongConsigneeOrMsArt416_5 := by
  rfl

theorem art416_redirection_requires_authorized_dispatch
    (dispatch : Art416DispatchStatus) (target : Art416DestinationChangeTarget) (draft : Option Bool) :
    resolveArt416Redirection dispatch target draft = .redirectionPermittedViaEmcsArt416_5 →
    dispatch = .dispatchAuthorizedSarcAssignedForwardingRequiredArt416_2_3 := by
  cases dispatch <;> cases target <;> simp [resolveArt416Redirection]

theorem art416_1_eligibility_requires_request_and_compliant_report
    (requested : Option Bool) (status : Art416_1ReceiptComplianceStatus) :
    resolveArt416_1Refund requested status = .eligibleForOriginMsReimbursementArt416_1_4 ↔
      requested = some true ∧ (status = .compliantRegisteredAndForwardedToConsignorArt416_1_2_3 ∨
        status = .compliantLateSubmissionDulyJustifiedArt416_1_1_c) := by
  rcases requested with _ | b
  · cases status <;> decide +kernel
  · cases b <;> cases status <;> decide +kernel

/-- **U2 (`Art. 416^1(1)(a)-(b)`)**: Failing to retain received excisable goods until excise payment
    prevents this report from establishing reimbursement eligibility. -/
theorem art416_1_failure_to_retain_blocks_compliance
    (arr late : Option Bool) (val : Art416_1ReportValidation) (endOpt subOpt : Option Day) :
    evalArt416s1ReceiptReportAndRefund
      ⟨arr, some false, endOpt, subOpt, late, val, some true⟩ =
      .value ⟨.nonCompliantMissingArrivalOrRetentionDutyArt416_1_1_a_b,
              .reimbursementNotEstablishedNoncompliantReportArt416_1_4, none, []⟩ := by
  rcases arr with _ | b
  · rfl
  · cases b <;> rfl

/-- **U3 (`Art. 416^2(1)`)**: When EMCS is available in Romania at dispatch, outage fallback is
    universally blocked and standard Art. 416 applies. -/
theorem art416_2_available_emcs_blocks_fallback
    (sc : Art416_2OutageScenario) (rest sub val kept : Option Bool) :
    evalArt416s2DispatchOutageFallback ⟨some false, sc, rest, sub, val, kept⟩ =
      .value ⟨.blockedEmcsAvailableMustUseStandardArt416,
              .notApplicableStandardEmcsActive, .notApplicableStandardEmcsActive, []⟩ := by
  rfl

/-- **U4 (Art. 416^3)**: Waived fallback filing without a filed report cannot require forwarding. -/
theorem art416_3_waived_filing_no_copy (prompt waiver rest sub : Option Bool)
    (validation : Option Art416_1ReportValidation) :
    ∃ mf, evalArt416s3FallbackReceiptReport
      ⟨.emcsUnavailableInRoAtReceiptArt416_3_1, some true, none, prompt, waiver, rest, sub, validation⟩ =
      .value ⟨.fallbackReceiptFilingWaivedDulyJustifiedArt416_3_1, .notApplicableNoFallbackReportToForward,
              resolveArt416_3Recovery rest sub validation, mf⟩ := by
  exact ⟨_, rfl⟩

theorem art416_2_unknown_outage_cannot_establish_recovery
    (sc : Art416_2OutageScenario) (rest sub val kept : Option Bool) :
    evalArt416s2DispatchOutageFallback ⟨none, sc, rest, sub, val, kept⟩ =
      .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence,
              [.inputFact "f_emcs_unavailable_in_ro_at_dispatch" []]⟩ := by
  rfl

theorem art416_3_unknown_trigger_cannot_establish_recovery
    (waiver filed prompt exempt rest sub : Option Bool) (validation : Option Art416_1ReportValidation) :
    evalArt416s3FallbackReceiptReport ⟨.unknown, waiver, filed, prompt, exempt, rest, sub, validation⟩ =
      .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence,
              [.inputFact "f_trigger" []]⟩ := by
  rfl

/-- **U5 (`Art. 416^4(2)-(3)`)**: Romanian authority endorsement backed by an Art. 416^3(1) fallback
    receipt report and accepted by dispatch MS universally proves completed formalities and excise payment. -/
theorem art416_4_fallback_endorsed_and_accepted_sufficient (otherOpt : Option Bool) :
    evalArt416s4AlternativeDeliveryProof
      ⟨.alternativeRoAuthorityEndorsementArt416_4_2 (some true) (some true) otherOpt (some true)⟩ =
      .value ⟨.provedByAcceptedRoEndorsementSufficientForFormalitiesAndExciseArt416_4_3, []⟩ := by
  rfl

/-- **U6 (`Art. 416^6(1)`)**: Refusal of controls by consignor or consignee universally breaches
    Art. 416^6(1) for RO-to-RO movements transiting another Member State. -/
theorem art416_6_1_refused_controls_non_compliant (esadOpt attOpt : Option Bool) :
    evalArt416s5To416s6SimplifiedAndRoTransit
      ⟨.roToRoViaOtherMsStandardArt416_6_1 esadOpt attOpt (some false)⟩ =
      .value ⟨.nonCompliantMissingArt416_6_1TransitRequirements, []⟩ := by
  rcases esadOpt with _ | b1 <;> rcases attOpt with _ | b2
  · rfl
  · cases b2 <;> rfl
  · cases b1 <;> rfl
  · cases b1 <;> cases b2 <;> rfl

/-- Kernel-checked concrete regressions across 7-working-day e-SAD upload window, 5-working-day
    receipt report deadline, outage fallback, alternative proof, and RO-to-RO transit. -/
theorem art416_416s6_checks :
    -- 1. Art. 416 / HG pct. 138(3): dispatch 2026-06-15 (Mon) - 7 working days -> 2026-06-04 (Thu) (2026-06-01 is holiday, 6-7 & 13-14 weekends)
    (evalArt416EsadSubmissionAndRedirection
      ⟨some .completelyDenaturedAlcoholBetweenRoAndAnotherMsPct138_2, some true, some (ymd 2026 6 15), some (ymd 2026 6 4),
       .verifiedCorrectSarcAssignedArt416_2_b, some true, .noDestinationChange, none⟩ =
      .value ⟨.dispatchAuthorizedSarcAssignedForwardingRequiredArt416_2_3,
              .noRedirectionRequested, some (ymd 2026 6 4), []⟩) ∧
    -- 2. Art. 416 / HG pct. 138(3): uploaded 2026-06-03 (8 working days prior) -> blocked outside 7-working-day window
    (evalArt416EsadSubmissionAndRedirection
      ⟨some .dutyPaidCommercialDeliveryOrUsePct138_1, some true, some (ymd 2026 6 15), some (ymd 2026 6 3),
       .verifiedCorrectSarcAssignedArt416_2_b, some true, .noDestinationChange, none⟩ =
      .value ⟨.blockedSubmittedOutside7WorkingDayWindowPct138_3,
              .noRedirectionRequested, some (ymd 2026 6 4), []⟩) ∧
    -- 3. Art. 416^1(1)(c): movement ended 2026-05-28 (Thu) + 5 working days (skipping Sat/Sun + Mon 2026-06-01 holiday) -> 2026-06-05 (Fri)
    (evalArt416s1ReceiptReportAndRefund
      ⟨some true, some true, some (ymd 2026 5 28), some (ymd 2026 6 5), none,
       .verifiedCorrectRegisteredAndForwardedArt416_1_2_b, some true⟩ =
      .value ⟨.compliantRegisteredAndForwardedToConsignorArt416_1_2_3,
              .eligibleForOriginMsReimbursementArt416_1_4, some (ymd 2026 6 5), []⟩) ∧
    -- 4. Art. 416^2(1)-(3): outage dispatch permitted + recovered e-SAD replaces fallback + copy kept
    (evalArt416s2DispatchOutageFallback
      ⟨some true, .initialDispatchOutageArt416_2_1 (some true) (some true) (some true) (some false) none none,
       some true, some true, some true, some true⟩ =
      .value ⟨.fallbackDispatchPermittedUponCentralCustomsSarcPct138_2_1,
              .recoveredEsadReplacesFallbackDocumentArt416_2_2,
              .compliantFallbackCopyKeptArt416_2_3, []⟩) ∧
    -- 5. Art. 416^6(1): RO-to-RO via other MS compliant when all three cumulative prongs hold
    (evalArt416s5To416s6SimplifiedAndRoTransit
      ⟨.roToRoViaOtherMsStandardArt416_6_1 (some true) (some true) (some true)⟩ =
      .value ⟨.roToRoTransitCompliantArt416_6_1, []⟩) := by
  decide +kernel

theorem art416_416s6_missing_facts_checks :
    (match evalArt416s1ReceiptReportAndRefund
      ⟨some true, some true, some (ymd 2026 5 28), some (ymd 2026 6 8), none,
       .verifiedCorrectRegisteredAndForwardedArt416_1_2_b, none⟩ with
    | .value r => r.submissionDeadline == some (ymd 2026 6 5) &&
        r.missingFacts == [.inputFact "f_late_submission_justified_art416_1_1_c" [],
                           .inputFact "f_origin_ms_refund_requested_art416_1_4" []]
    | _ => false) = true ∧
    (match evalArt416s2DispatchOutageFallback
      ⟨some true, .initialDispatchOutageArt416_2_1 (some true) (some true) (some true) (some true) (some true) none,
       some true, some true, none, none⟩ with
    | .value r => r.missingFacts ==
        [.inputFact "f_scenario_initial_dispatch_outage_art416_2_1_reasons_provided_before_dispatch_art416_2_1_b" [],
         .inputFact "f_post_recovery_esad_validated_correct_art416_2_2" [],
         .inputFact "f_fallback_copy_kept_in_consignor_records_art416_2_3" []]
    | _ => false) = true ∧
    (match evalArt416s4AlternativeDeliveryProof
      ⟨.alternativeRoAuthorityEndorsementArt416_4_2 (some true) (some true) none none⟩ with
    | .value r => r.deliveryProofStatus == .roEndorsementIssuedAwaitingDispatchMsAcceptanceArt416_4_2_3 &&
        r.missingFacts == [.inputFact "f_proof_path_alternative_ro_authority_endorsement_art416_4_2_dispatch_ms_accepted_endorsement_art416_4_3" []]
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art416_416s6
