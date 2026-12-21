-- ABOUTME: Implements Romanian Fiscal Code Article 407 (fallback receipt and export documents under excise suspension) and HG 1/2016 Title VIII pts. 128, 131.
-- ABOUTME: Enforces causal triggers, separate Art. 407(1)/(2) waivers with actual-submission gate, Art. 336 pt. 8 / 401(2)(a)(2),(4) dispatch checks, event-bound point-5 rules, and Art. 407(5) defect.

import RoFiscal.Core.Verdict

namespace RoFiscal.Articles.Art407

open RoFiscal.Core (FactKey)

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

/-!
# Fiscal Code Article 407 — Fallback Documents at Destination or in Export Cases

Primary statutory source: Law 227/2015 (Fiscal Code, 10 Dec 2026 snapshot), Art. 407(1)–(6),
cross-referencing Art. 336 pt. 8, Art. 395(5)-(6), Art. 401(2)(a)(1)-(5), (2)(b), (3), (8),
Art. 402(9)-(10), Art. 402^1(5), Art. 404(1)(c), (3)-(5), Art. 405(1)-(3), Art. 406(1)-(3),
Art. 408, and HG 1/2016 Title VIII pts. 124, 128(3), and 131 (Annexes 35 and 36).

Key design guarantees:
1. Art. 407(1) vs Art. 407(2) waivers are independent, AND a filing waiver under para. (1) never
   asserts as a historical fact that no fallback document was filed unless the caller confirms
   `fallbackReceiptActuallySubmitted = some false`. If a document was actually submitted despite
   a para. (1) waiver, Art. 407(2) copy forwarding is evaluated normally; if unknown, forwarding
   and template remain explicitly conditional/unresolved.
2. Causal triggers: inability to submit/prepare the electronic report at the statutory time (Art. 404
   deadline or export/non-exit event) must be caused by computerized system unavailability or pending
   qualifying Art. 406(1)-(3) dispatch procedures (including an unvalidated draft). Coincidental
   outages with unrelated failures (e.g. lost records) are excluded and referred to Art. 408;
   already-filed electronic reports never trigger fallback or Art. 407(5).
3. Point 5 external transit (Art. 401(2)(a)(5), Art. 401(8) pt. 3, Art. 405(2)) is represented
   distinctly from physical EU exit (Art. 401(2)(a)(3), Art. 405(1)) and non-exit abandonment
   (Art. 402^1(5)), with event-specific data/attestation checks and event-specific unverified
   instructions (requesting Art. 405(2) placement attestation for point 5, never exit/non-exit).
4. Scope & dispatch consistency: both Art. 401(2)(a)(2) (registered consignee, Art. 336 pt. 8)
   and Art. 401(2)(a)(4) (Art. 395(1) exempt recipient) require actual dispatch from another EU
   Member State in both fallback and recovery; recovery separately tracks actual place of dispatch
   (`dispatchInOtherMemberState`, for route eligibility and Art. 404(5) both-places-in-Romania) and
   consignor state (`consignorInOtherMemberState`, for Art. 404(4) forwarding). `movementSubjectToArts402To407`
   gates Art. 395(5)-(6) NATO Treaty exclusions.
5. Explicit statutory drafting defect on Art. 407(5): preserved verbatim without silently rewriting
   "alin. (1)" to "alin. (4)".
-/

/-! ## Shared Types -/

/-- Movement destinations distinguishing Art. 407(1)-(3) receipt routes from Art. 407(4)-(6) export routes. -/
inductive DestinationMovementKind where
  | toFiscalWarehouseArt401_2_a_1
  | toRegisteredConsigneeArt401_2_a_2
  | toArt395ExemptRecipientArt401_2_a_4
  | fromImportPlaceArt401_2_b
  | toDirectDeliveryInRomaniaArt401_3
  | exportOrExternalTransitArt401_2_a_3_or_5
  | otherOutsideArt407
  | unknown
deriving DecidableEq, Repr

/-- Export movement destinations covered by Art. 407(4)-(6). -/
inductive ExportMovementKind where
  | euExitPlaceArt401_2_a_3
  | exitOfficeExternalTransitArt401_2_a_5
  | destinationReceiptRouteArt407_1
  | otherOutsideArt407
  | unknown
deriving DecidableEq, Repr

/-- Export closure vs external-transit placement vs non-exit event under Art. 401(8), Art. 405(1)-(2),
    Art. 402^1(5), and Art. 407(4), (6). -/
inductive ExportEventKind where
  | physicalExitFromEuArt401_2_a_3
  | placedUnderExternalTransitAtExitOfficeArt401_2_a_5
  | goodsNoLongerLeavingEuArt402_1_5
  | unknown
deriving DecidableEq, Repr

/-- Causal link tying inability to file/prepare the electronic report at the statutory time
    (Art. 404 deadline or movement-end/non-exit event) to an Art. 407(1)/(4) trigger. -/
inductive Art407FallbackCause where
  | causedBySystemUnavailabilityAtStatutoryTime
  | causedByPendingArt406_1To3DispatchProcedures
  | noInabilityElectronicReportAlreadyFiledOrPossible
  | unrelatedFailureNotOutageOrArt406CheckArt408
  | unknown
deriving DecidableEq, Repr

/-- HG 1/2016 Title VIII pt. 131 fallback document model templates, with explicit unresolved state. -/
inductive FallbackTemplate where
  | annex35FallbackReceiptReport
  | annex36FallbackExportReport
  | unresolvedNeedsEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Helper classifying whether a destination route falls under Art. 407(1)-(3). -/
def isArt407DestinationRoute : DestinationMovementKind → Option Bool
  | .toFiscalWarehouseArt401_2_a_1 => some true
  | .toRegisteredConsigneeArt401_2_a_2 => some true
  | .toArt395ExemptRecipientArt401_2_a_4 => some true
  | .fromImportPlaceArt401_2_b => some true
  | .toDirectDeliveryInRomaniaArt401_3 => some true
  | .exportOrExternalTransitArt401_2_a_3_or_5 => some false
  | .otherOutsideArt407 => some false
  | .unknown => none

/-- Helper classifying whether an export route falls under Art. 407(4)-(6). -/
def isArt407ExportRoute : ExportMovementKind → Option Bool
  | .euExitPlaceArt401_2_a_3 => some true
  | .exitOfficeExternalTransitArt401_2_a_5 => some true
  | .destinationReceiptRouteArt407_1 => some false
  | .otherOutsideArt407 => some false
  | .unknown => none

/-- Helper checking route-to-event compatibility for Art. 401(2)(a)(3) physical exit vs
    Art. 401(2)(a)(5) placement under external transit at exit office vs Art. 402^1(5) non-exit. -/
def exportRouteMatchesEvent (route : ExportMovementKind) (ev : ExportEventKind) : Option Bool :=
  match route, ev with
  | .euExitPlaceArt401_2_a_3, .physicalExitFromEuArt401_2_a_3 => some true
  | .euExitPlaceArt401_2_a_3, .goodsNoLongerLeavingEuArt402_1_5 => some true
  | .euExitPlaceArt401_2_a_3, .placedUnderExternalTransitAtExitOfficeArt401_2_a_5 => some false
  | .exitOfficeExternalTransitArt401_2_a_5, .placedUnderExternalTransitAtExitOfficeArt401_2_a_5 => some true
  | .exitOfficeExternalTransitArt401_2_a_5, .goodsNoLongerLeavingEuArt402_1_5 => some true
  | .exitOfficeExternalTransitArt401_2_a_5, .physicalExitFromEuArt401_2_a_3 => some false
  | _, .unknown => none
  | _, _ => some false

/-- Helper checking whether at least one post-recovery trigger (system restored OR Art. 406(2)-(3) completed) holds. -/
def recoveryTriggerHolds (sysRestored : Option Bool) (art406Done : Option Bool) : Option Bool :=
  if sysRestored = some true ∨ art406Done = some true then some true
  else if sysRestored = some false ∧ art406Done = some false then some false
  else none

/-! ## 1. Art. 407(1)-(2) — Fallback Receipt Report at Destination & Copy Forwarding -/

structure DestinationFallbackFacts where
  movementKind : DestinationMovementKind
  movementSubjectToArts402To407 : Option Bool
  cannotSubmitReceiptWithinArt404Deadline : Option Bool
  inabilityCause : Art407FallbackCause
  dulyJustifiedFilingExceptionArt407_1 : Option Bool
  dulyJustifiedForwardingExceptionArt407_2 : Option Bool
  consigneeCanSubmitElectronicPromptly : Option Bool
  dispatchInOtherMemberState : Option Bool
  containsSameDataAsReceiptReport : Option Bool
  attestsMovementEnded : Option Bool
  fallbackReceiptActuallySubmitted : Option Bool
deriving DecidableEq, Repr

inductive DestinationFallbackDuty where
  | submitFallbackReceiptCompliant
  | submitFallbackReceiptIncompleteContent
  | submitFallbackReceiptContentUnverified
  | waivedDulyJustifiedFilingArt407_1
  | notTriggeredUnrelatedFailureCheckArt408
  | notTriggeredElectronicReceiptAvailable
  | inconsistentRouteArt401_2_a_2RequiresOtherMsDispatch
  | inconsistentRouteArt401_2_a_4RequiresOtherMsDispatch
  | outsideArt407_1Scope
  | needsEvidence
deriving DecidableEq, Repr

inductive DispatchCopyForwardingStatus where
  | forwardCopyToDispatchMsAuthorityAndConsignor
  | makeCopyAvailableToDomesticConsignor
  | waivedPromptElectronicSubmission
  | waivedDulyJustifiedForwardingArt407_2
  | notTriggeredConfirmedNoFallbackReportSubmitted
  | needsFallbackSubmissionFactForArt407_2
  | notTriggered
  | needsEvidence
deriving DecidableEq, Repr

structure DestinationFallbackResult where
  consigneeDuty : DestinationFallbackDuty
  copyForwarding : DispatchCopyForwardingStatus
  templateModel : FallbackTemplate
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Helper evaluating Art. 407(2) copy forwarding when a fallback receipt report is required or actually submitted. -/
def evalArt407_2Forwarding (f : DestinationFallbackFacts) : DispatchCopyForwardingStatus :=
  if f.consigneeCanSubmitElectronicPromptly = some true then
    .waivedPromptElectronicSubmission
  else if f.dulyJustifiedForwardingExceptionArt407_2 = some true then
    .waivedDulyJustifiedForwardingArt407_2
  else if f.consigneeCanSubmitElectronicPromptly = some false ∧
          f.dulyJustifiedForwardingExceptionArt407_2 = some false then
    match f.dispatchInOtherMemberState with
    | some true => .forwardCopyToDispatchMsAuthorityAndConsignor
    | some false => .makeCopyAvailableToDomesticConsignor
    | none => .needsEvidence
  else
    .needsEvidence

/-- Public evaluator for Fiscal Code Art. 407(1)-(2) and HG 1/2016 Title VIII pt. 131.
    Rejects domestic dispatch for both Art. 401(2)(a)(2) (Art. 336 pt. 8 registered consignee)
    and Art. 401(2)(a)(4) (Art. 395(1) exempt recipient); separates Art. 407(1) filing waivers
    from Art. 407(2) forwarding waivers without asserting unproved non-filing; enforces causal
    outage/Art. 406(1)-(3) triggers (referring unrelated failures to Art. 408); gates
    Art. 395(5)-(6) applicability; and keeps template status unresolved until known. -/
def evalArt407DestinationFallback (f : DestinationFallbackFacts) : DestinationFallbackResult :=
  let res : DestinationFallbackResult :=
    match isArt407DestinationRoute f.movementKind with
    | some false =>
        ⟨.outsideArt407_1Scope, .notTriggered, .notApplicable, []⟩
    | none =>
        ⟨.needsEvidence, .needsEvidence, .unresolvedNeedsEvidence, []⟩
    | some true =>
        if f.movementSubjectToArts402To407 = some false then
          ⟨.outsideArt407_1Scope, .notTriggered, .notApplicable, []⟩
        else if f.movementKind = .toRegisteredConsigneeArt401_2_a_2 ∧
                f.dispatchInOtherMemberState = some false then
          ⟨.inconsistentRouteArt401_2_a_2RequiresOtherMsDispatch, .notTriggered, .notApplicable, []⟩
        else if f.movementKind = .toArt395ExemptRecipientArt401_2_a_4 ∧
                f.dispatchInOtherMemberState = some false then
          ⟨.inconsistentRouteArt401_2_a_4RequiresOtherMsDispatch, .notTriggered, .notApplicable, []⟩
        else if f.movementSubjectToArts402To407 = none then
          ⟨.needsEvidence, .needsEvidence, .unresolvedNeedsEvidence, []⟩
        else if f.cannotSubmitReceiptWithinArt404Deadline = some false ∨
                f.inabilityCause = .noInabilityElectronicReportAlreadyFiledOrPossible then
          ⟨.notTriggeredElectronicReceiptAvailable, .notTriggered, .notApplicable, []⟩
        else if f.inabilityCause = .unrelatedFailureNotOutageOrArt406CheckArt408 then
          ⟨.notTriggeredUnrelatedFailureCheckArt408, .notTriggered, .notApplicable, []⟩
        else if f.cannotSubmitReceiptWithinArt404Deadline = none ∨ f.inabilityCause = .unknown then
          ⟨.needsEvidence, .needsEvidence, .unresolvedNeedsEvidence, []⟩
        else if f.dulyJustifiedFilingExceptionArt407_1 = some true then
          match f.fallbackReceiptActuallySubmitted with
          | some false =>
              ⟨.waivedDulyJustifiedFilingArt407_1, .notTriggeredConfirmedNoFallbackReportSubmitted, .notApplicable, []⟩
          | some true =>
              ⟨.waivedDulyJustifiedFilingArt407_1, evalArt407_2Forwarding f, .annex35FallbackReceiptReport, []⟩
          | none =>
              ⟨.waivedDulyJustifiedFilingArt407_1, .needsFallbackSubmissionFactForArt407_2, .unresolvedNeedsEvidence, []⟩
        else if f.dulyJustifiedFilingExceptionArt407_1 = none then
          ⟨.needsEvidence, .needsEvidence, .unresolvedNeedsEvidence, []⟩
        else
          let duty :=
            if f.containsSameDataAsReceiptReport = some false ∨ f.attestsMovementEnded = some false then
              .submitFallbackReceiptIncompleteContent
            else if f.containsSameDataAsReceiptReport = some true ∧ f.attestsMovementEnded = some true then
              .submitFallbackReceiptCompliant
            else
              .submitFallbackReceiptContentUnverified
          ⟨duty, evalArt407_2Forwarding f, .annex35FallbackReceiptReport, []⟩
  { res with
    missingFacts :=
      if res.consigneeDuty == .needsEvidence then
        missingIfNone (.inputFact "f_movement_subject_to_arts402_to407" []) f.movementSubjectToArts402To407 ++
        missingIfNone (.inputFact "f_cannot_submit_receipt_within_art404_deadline" []) f.cannotSubmitReceiptWithinArt404Deadline ++
        missingIfNone (.inputFact "f_duly_justified_filing_exception_art407_1" []) f.dulyJustifiedFilingExceptionArt407_1
      else if res.copyForwarding == .needsFallbackSubmissionFactForArt407_2 then
        missingIfNone (.inputFact "f_fallback_receipt_actually_submitted" []) f.fallbackReceiptActuallySubmitted
      else if res.copyForwarding == .needsEvidence then
        missingIfNone (.inputFact "f_consignee_can_submit_electronic_promptly" []) f.consigneeCanSubmitElectronicPromptly ++
        missingIfNone (.inputFact "f_duly_justified_forwarding_exception_art407_2" []) f.dulyJustifiedForwardingExceptionArt407_2 ++
        missingIfNone (.inputFact "f_dispatch_in_other_member_state" []) f.dispatchInOtherMemberState
      else [] }

/-! ## 2. Art. 407(3) — Post-Recovery Electronic Receipt Report & Art. 404(3)-(5), HG 128(3) -/

structure DestinationRecoveryFacts where
  movementKind : DestinationMovementKind
  movementSubjectToArts402To407 : Option Bool
  hadArt407_1FallbackSituation : Option Bool
  systemRestoredInRomania : Option Bool
  art406ProceduresCompleted : Option Bool
  electronicReportDataValid : Option Bool
  dispatchInOtherMemberState : Option Bool
  consignorInOtherMemberState : Option Bool
deriving DecidableEq, Repr

inductive DestinationRecoveryStatus where
  | submitImmediateElectronicReceiptArt404_1_c
  | deferredUntilSystemRestoredOrArt406Completed
  | inconsistentRouteArt401_2_a_2RequiresOtherMsDispatch
  | inconsistentRouteArt401_2_a_4RequiresOtherMsDispatch
  | outsideArt407_3Scope
  | needsEvidence
deriving DecidableEq, Repr

inductive Art404VerificationAction where
  | confirmRegistrationAndForwardViaDispatchMsAuthority
  | confirmRegistrationToAuthorityAndConsignorArt404_5Hg128_3
  | confirmRegistrationAndTransmitToConsignorAuthorityArt404_3
  | confirmRegistrationDomesticRouteConsignorOtherMsArt404_4_5
  | verifiedReceiptNeedsDispatchAndConsignorRouting
  | notifyConsigneeImmediatelyOfIncorrectData
  | pendingElectronicVerification
  | unresolvedNeedsEvidence
  | notApplicable
deriving DecidableEq, Repr

structure DestinationRecoveryResult where
  recoveryDuty : DestinationRecoveryStatus
  art404Action : Art404VerificationAction
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for Fiscal Code Art. 407(3), Art. 404(1)(c), (3)-(5), Art. 336 pt. 8,
    and HG 1/2016 pt. 128(3).
    Distinguishes actual place of dispatch (`dispatchInOtherMemberState`, gating Art. 401(2)(a)(2)/(4)
    route eligibility and Art. 404(5) both-places-in-Romania) from consignor Member State
    (`consignorInOtherMemberState`, gating Art. 404(4) forwarding via the other MS fiscal authority),
    preserves established data validation when routing facts are omitted, and attributes domestic
    confirmation to Art. 404(5) and HG 1/2016 pt. 128(3) (AVR procedure). -/
def evalArt407DestinationRecovery (f : DestinationRecoveryFacts) : DestinationRecoveryResult :=
  let res : DestinationRecoveryResult :=
    match isArt407DestinationRoute f.movementKind with
    | some false =>
        ⟨.outsideArt407_3Scope, .notApplicable, []⟩
    | none =>
        ⟨.needsEvidence, .unresolvedNeedsEvidence, []⟩
    | some true =>
        if f.movementSubjectToArts402To407 = some false then
          ⟨.outsideArt407_3Scope, .notApplicable, []⟩
        else if f.movementKind = .toRegisteredConsigneeArt401_2_a_2 ∧
                f.dispatchInOtherMemberState = some false then
          ⟨.inconsistentRouteArt401_2_a_2RequiresOtherMsDispatch, .notApplicable, []⟩
        else if f.movementKind = .toArt395ExemptRecipientArt401_2_a_4 ∧
                f.dispatchInOtherMemberState = some false then
          ⟨.inconsistentRouteArt401_2_a_4RequiresOtherMsDispatch, .notApplicable, []⟩
        else if f.movementSubjectToArts402To407 = none then
          ⟨.needsEvidence, .unresolvedNeedsEvidence, []⟩
        else if f.hadArt407_1FallbackSituation = some false then
          ⟨.outsideArt407_3Scope, .notApplicable, []⟩
        else if f.hadArt407_1FallbackSituation = none then
          ⟨.needsEvidence, .unresolvedNeedsEvidence, []⟩
        else
          match recoveryTriggerHolds f.systemRestoredInRomania f.art406ProceduresCompleted with
          | some false =>
              ⟨.deferredUntilSystemRestoredOrArt406Completed, .notApplicable, []⟩
          | none =>
              ⟨.needsEvidence, .unresolvedNeedsEvidence, []⟩
          | some true =>
              let action :=
                match f.electronicReportDataValid with
                | some false => .notifyConsigneeImmediatelyOfIncorrectData
                | none => .pendingElectronicVerification
                | some true =>
                    match f.dispatchInOtherMemberState, f.consignorInOtherMemberState with
                    | some true, some true => .confirmRegistrationAndForwardViaDispatchMsAuthority
                    | some false, some false => .confirmRegistrationToAuthorityAndConsignorArt404_5Hg128_3
                    | some true, some false => .confirmRegistrationAndTransmitToConsignorAuthorityArt404_3
                    | some false, some true => .confirmRegistrationDomesticRouteConsignorOtherMsArt404_4_5
                    | _, _ => .verifiedReceiptNeedsDispatchAndConsignorRouting
              ⟨.submitImmediateElectronicReceiptArt404_1_c, action, []⟩
  { res with
    missingFacts :=
      if res.recoveryDuty == .needsEvidence then
        missingIfNone (.inputFact "f_movement_subject_to_arts402_to407" []) f.movementSubjectToArts402To407 ++
        missingIfNone (.inputFact "f_had_art407_1_fallback_situation" []) f.hadArt407_1FallbackSituation ++
        missingIfNone (.inputFact "f_system_restored_in_romania" []) f.systemRestoredInRomania ++
        missingIfNone (.inputFact "f_art406_procedures_completed" []) f.art406ProceduresCompleted
      else if res.art404Action == .verifiedReceiptNeedsDispatchAndConsignorRouting then
        missingIfNone (.inputFact "f_dispatch_in_other_member_state" []) f.dispatchInOtherMemberState ++
        missingIfNone (.inputFact "f_consignor_in_other_member_state" []) f.consignorInOtherMemberState
      else [] }

/-! ## 3. Art. 407(4)-(5) — Fallback Export / External-Transit / Non-Exit Report & Art. 407(5) Defect -/

/-- Event-bound paper data check preventing swapped export vs non-exit evidence. -/
inductive FallbackExportDataMatch where
  | matchesExportReportDataArt405
  | matchesNonExitNotificationDataArt402_1_5
  | incompleteOrMismatchedData
  | unknown
deriving DecidableEq, Repr

/-- Event-bound paper attestation check preventing swapped exit, external-transit, and non-exit attestations. -/
inductive FallbackExportAttestation where
  | attestsPhysicalEuExitArt405_1
  | attestsExternalTransitPlacementArt405_2
  | attestsGoodsNoLongerLeavingEuArt402_1_5
  | missingOrDefectiveAttestation
  | unknown
deriving DecidableEq, Repr

structure ExportFallbackFacts where
  exportRoute : ExportMovementKind
  eventKind : ExportEventKind
  cannotPrepareElectronicReportAtEventTime : Option Bool
  inabilityCause : Art407FallbackCause
  electronicCanBeCompletedPromptly : Option Bool
  dulyJustifiedCase : Option Bool
  paperDataMatch : FallbackExportDataMatch
  paperAttestation : FallbackExportAttestation
deriving DecidableEq, Repr

inductive ExportFallbackDuty where
  | sendFallbackExportExitReportCompliant
  | sendFallbackExternalTransitPlacementReportCompliant
  | sendFallbackNonExitReportCompliant
  | sendFallbackExportOrNonExitIncompleteOrSwappedContent
  | sendFallbackExportExitContentUnverified
  | sendFallbackExternalTransitContentUnverified
  | sendFallbackNonExitContentUnverified
  | waivedPromptElectronicCompletion
  | waivedDulyJustifiedCase
  | notTriggeredElectronicReportAlreadyFiledOrPossible
  | notTriggeredUnrelatedFailureCheckArt408
  | routeEventMismatch
  | outsideArt407_4Scope
  | needsEvidence
deriving DecidableEq, Repr

/-- Explicit encoding of the statutory cross-reference defect in Art. 407(5):
    para. (5) applies to para. (4) export cases but literally cites the document in para. (1)
    (fallback receipt report) rather than the fallback export/non-exit report of para. (4). -/
inductive Art407_5ConsignorCopyStatus where
  | transmitCopyWithDraftingDefectPara1VsPara4
  | notTriggered
  | needsEvidence
deriving DecidableEq, Repr

structure ExportFallbackResult where
  exportAuthorityDuty : ExportFallbackDuty
  art407_5ConsignorCopy : Art407_5ConsignorCopyStatus
  templateModel : FallbackTemplate
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates event-bound data + attestation compliance for Art. 407(4) fallback documents.
    Swapped evidence is strictly rejected, and unknown data/attestation returns an event-specific
    verification instruction (requesting Art. 405(2) external-transit placement for point 5,
    Art. 405(1) physical EU exit for point 3, and Art. 402^1(5) non-exit for abandonment). -/
def evalExportFallbackContent
    (ev : ExportEventKind)
    (dataM : FallbackExportDataMatch)
    (att : FallbackExportAttestation) : ExportFallbackDuty :=
  match ev with
  | .physicalExitFromEuArt401_2_a_3 =>
      if dataM = .matchesExportReportDataArt405 ∧ att = .attestsPhysicalEuExitArt405_1 then
        .sendFallbackExportExitReportCompliant
      else if dataM = .unknown ∨ att = .unknown then
        if dataM = .matchesNonExitNotificationDataArt402_1_5 ∨
           dataM = .incompleteOrMismatchedData ∨
           att = .attestsExternalTransitPlacementArt405_2 ∨
           att = .attestsGoodsNoLongerLeavingEuArt402_1_5 ∨
           att = .missingOrDefectiveAttestation then
          .sendFallbackExportOrNonExitIncompleteOrSwappedContent
        else
          .sendFallbackExportExitContentUnverified
      else
        .sendFallbackExportOrNonExitIncompleteOrSwappedContent
  | .placedUnderExternalTransitAtExitOfficeArt401_2_a_5 =>
      if dataM = .matchesExportReportDataArt405 ∧ att = .attestsExternalTransitPlacementArt405_2 then
        .sendFallbackExternalTransitPlacementReportCompliant
      else if dataM = .unknown ∨ att = .unknown then
        if dataM = .matchesNonExitNotificationDataArt402_1_5 ∨
           dataM = .incompleteOrMismatchedData ∨
           att = .attestsPhysicalEuExitArt405_1 ∨
           att = .attestsGoodsNoLongerLeavingEuArt402_1_5 ∨
           att = .missingOrDefectiveAttestation then
          .sendFallbackExportOrNonExitIncompleteOrSwappedContent
        else
          .sendFallbackExternalTransitContentUnverified
      else
        .sendFallbackExportOrNonExitIncompleteOrSwappedContent
  | .goodsNoLongerLeavingEuArt402_1_5 =>
      if dataM = .matchesNonExitNotificationDataArt402_1_5 ∧ att = .attestsGoodsNoLongerLeavingEuArt402_1_5 then
        .sendFallbackNonExitReportCompliant
      else if dataM = .unknown ∨ att = .unknown then
        if dataM = .matchesExportReportDataArt405 ∨
           dataM = .incompleteOrMismatchedData ∨
           att = .attestsPhysicalEuExitArt405_1 ∨
           att = .attestsExternalTransitPlacementArt405_2 ∨
           att = .missingOrDefectiveAttestation then
          .sendFallbackExportOrNonExitIncompleteOrSwappedContent
        else
          .sendFallbackNonExitContentUnverified
      else
        .sendFallbackExportOrNonExitIncompleteOrSwappedContent
  | .unknown => .needsEvidence

/-- Public evaluator for Fiscal Code Art. 407(4)-(5) and HG 1/2016 Title VIII pt. 131.
    Enforces causal inability at movement end/non-exit time, distinct point-5 external-transit
    placement vs point-3 physical EU exit vs Art. 402^1(5) non-exit, event-bound data and
    attestation checks (with event-specific unverified prompts), unresolved template status when
    pending, and explicitly surfaces the Art. 407(5) cross-reference defect ("alin. (1)" vs "alin. (4)"). -/
def evalArt407ExportFallback (f : ExportFallbackFacts) : ExportFallbackResult :=
  let res : ExportFallbackResult :=
    match isArt407ExportRoute f.exportRoute with
    | some false =>
        ⟨.outsideArt407_4Scope, .notTriggered, .notApplicable, []⟩
    | none =>
        ⟨.needsEvidence, .needsEvidence, .unresolvedNeedsEvidence, []⟩
    | some true =>
        match exportRouteMatchesEvent f.exportRoute f.eventKind with
        | some false =>
            ⟨.routeEventMismatch, .notTriggered, .notApplicable, []⟩
        | _ =>
            if f.cannotPrepareElectronicReportAtEventTime = some false ∨
               f.inabilityCause = .noInabilityElectronicReportAlreadyFiledOrPossible then
              ⟨.notTriggeredElectronicReportAlreadyFiledOrPossible, .notTriggered, .notApplicable, []⟩
            else if f.inabilityCause = .unrelatedFailureNotOutageOrArt406CheckArt408 then
              ⟨.notTriggeredUnrelatedFailureCheckArt408, .notTriggered, .notApplicable, []⟩
            else if f.cannotPrepareElectronicReportAtEventTime = none ∨ f.inabilityCause = .unknown then
              ⟨.needsEvidence, .needsEvidence, .unresolvedNeedsEvidence, []⟩
            else if f.electronicCanBeCompletedPromptly = some true then
              ⟨.waivedPromptElectronicCompletion, .notTriggered, .notApplicable, []⟩
            else if f.dulyJustifiedCase = some true then
              ⟨.waivedDulyJustifiedCase, .notTriggered, .notApplicable, []⟩
            else if f.electronicCanBeCompletedPromptly = none ∨ f.dulyJustifiedCase = none then
              ⟨.needsEvidence, .needsEvidence, .unresolvedNeedsEvidence, []⟩
            else
              match f.eventKind with
              | .unknown =>
                  ⟨.needsEvidence, .needsEvidence, .unresolvedNeedsEvidence, []⟩
              | ev =>
                  let duty := evalExportFallbackContent ev f.paperDataMatch f.paperAttestation
                  ⟨duty, .transmitCopyWithDraftingDefectPara1VsPara4, .annex36FallbackExportReport, []⟩
  { res with
    missingFacts :=
      if res.exportAuthorityDuty == .needsEvidence then
        missingIfNone (.inputFact "f_cannot_prepare_electronic_report_at_event_time" []) f.cannotPrepareElectronicReportAtEventTime ++
        missingIfNone (.inputFact "f_electronic_can_be_completed_promptly" []) f.electronicCanBeCompletedPromptly ++
        missingIfNone (.inputFact "f_duly_justified_case" []) f.dulyJustifiedCase
      else [] }

/-! ## 4. Art. 407(6) — Post-Recovery Electronic Export / External-Transit / Non-Exit Notification -/

structure ExportRecoveryFacts where
  exportRoute : ExportMovementKind
  eventKind : ExportEventKind
  hadArt407_4FallbackSituation : Option Bool
  systemRestoredInExportMs : Option Bool
  art406ProceduresCompleted : Option Bool
  electronicMessageDataValidAndComplete : Option Bool
  exportMsDiffersFromDispatchMs : Option Bool
deriving DecidableEq, Repr

inductive ExportRecoveryStatus where
  | sendImmediateElectronicExportReportArt405_1
  | sendImmediateExternalTransitExportReportArt405_2
  | sendImmediateNonExitNotificationArt402_1_5
  | deferredUntilSystemRestoredOrArt406Completed
  | routeEventMismatch
  | outsideArt407_6Scope
  | needsEvidence
deriving DecidableEq, Repr

inductive Art405VerificationAction where
  | verifyAndForwardExportReportViaDispatchMsArt405_3
  | verifyAndForwardExportReportDirectlyToConsignorArt405_3
  | verifiedExportReportNeedsDispatchMsRouting
  | incompleteExportReportDataCannotForwardArt405_3
  | pendingExportReportDataVerification
  | forwardNonExitNotificationViaDispatchMsToConsignorArt402_1_5
  | forwardNonExitNotificationDirectlyToConsignorArt402_1_5
  | verifiedNonExitNotificationNeedsDispatchMsRouting
  | incompleteNonExitNotificationCannotForwardArt402_1_5
  | pendingNonExitNotificationVerification
  | unresolvedNeedsEvidence
  | notApplicable
deriving DecidableEq, Repr

structure ExportRecoveryResult where
  recoveryDuty : ExportRecoveryStatus
  art405Action : Art405VerificationAction
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for Fiscal Code Art. 407(6), Art. 405(1)-(3), and Art. 402^1(5).
    Separates point-3 physical EU exit, point-5 external-transit placement, and Art. 402^1(5)
    non-exit notification, applies message-specific verification readiness vs ongoing legal duty,
    and preserves established data verification when dispatch-state routing is omitted. -/
def evalArt407ExportRecovery (f : ExportRecoveryFacts) : ExportRecoveryResult :=
  let res : ExportRecoveryResult :=
    match isArt407ExportRoute f.exportRoute with
    | some false =>
        ⟨.outsideArt407_6Scope, .notApplicable, []⟩
    | none =>
        ⟨.needsEvidence, .unresolvedNeedsEvidence, []⟩
    | some true =>
        match exportRouteMatchesEvent f.exportRoute f.eventKind with
        | some false =>
            ⟨.routeEventMismatch, .notApplicable, []⟩
        | _ =>
            if f.hadArt407_4FallbackSituation = some false then
              ⟨.outsideArt407_6Scope, .notApplicable, []⟩
            else if f.hadArt407_4FallbackSituation = none then
              ⟨.needsEvidence, .unresolvedNeedsEvidence, []⟩
            else
              match recoveryTriggerHolds f.systemRestoredInExportMs f.art406ProceduresCompleted with
              | some false =>
                  ⟨.deferredUntilSystemRestoredOrArt406Completed, .notApplicable, []⟩
              | none =>
                  ⟨.needsEvidence, .unresolvedNeedsEvidence, []⟩
              | some true =>
                  match f.eventKind with
                  | .unknown =>
                      ⟨.needsEvidence, .unresolvedNeedsEvidence, []⟩
                  | .physicalExitFromEuArt401_2_a_3 =>
                      let action :=
                        match f.electronicMessageDataValidAndComplete with
                        | some false => .incompleteExportReportDataCannotForwardArt405_3
                        | none => .pendingExportReportDataVerification
                        | some true =>
                            match f.exportMsDiffersFromDispatchMs with
                            | some true => .verifyAndForwardExportReportViaDispatchMsArt405_3
                            | some false => .verifyAndForwardExportReportDirectlyToConsignorArt405_3
                            | none => .verifiedExportReportNeedsDispatchMsRouting
                      ⟨.sendImmediateElectronicExportReportArt405_1, action, []⟩
                  | .placedUnderExternalTransitAtExitOfficeArt401_2_a_5 =>
                      let action :=
                        match f.electronicMessageDataValidAndComplete with
                        | some false => .incompleteExportReportDataCannotForwardArt405_3
                        | none => .pendingExportReportDataVerification
                        | some true =>
                            match f.exportMsDiffersFromDispatchMs with
                            | some true => .verifyAndForwardExportReportViaDispatchMsArt405_3
                            | some false => .verifyAndForwardExportReportDirectlyToConsignorArt405_3
                            | none => .verifiedExportReportNeedsDispatchMsRouting
                      ⟨.sendImmediateExternalTransitExportReportArt405_2, action, []⟩
                  | .goodsNoLongerLeavingEuArt402_1_5 =>
                      let action :=
                        match f.electronicMessageDataValidAndComplete with
                        | some false => .incompleteNonExitNotificationCannotForwardArt402_1_5
                        | none => .pendingNonExitNotificationVerification
                        | some true =>
                            match f.exportMsDiffersFromDispatchMs with
                            | some true => .forwardNonExitNotificationViaDispatchMsToConsignorArt402_1_5
                            | some false => .forwardNonExitNotificationDirectlyToConsignorArt402_1_5
                            | none => .verifiedNonExitNotificationNeedsDispatchMsRouting
                      ⟨.sendImmediateNonExitNotificationArt402_1_5, action, []⟩
  { res with
    missingFacts :=
      if res.recoveryDuty == .needsEvidence then
        missingIfNone (.inputFact "f_had_art407_4_fallback_situation" []) f.hadArt407_4FallbackSituation ++
        missingIfNone (.inputFact "f_system_restored_in_export_ms" []) f.systemRestoredInExportMs ++
        missingIfNone (.inputFact "f_art406_procedures_completed" []) f.art406ProceduresCompleted
      else if res.art405Action == .verifiedExportReportNeedsDispatchMsRouting ||
              res.art405Action == .verifiedNonExitNotificationNeedsDispatchMsRouting then
        missingIfNone (.inputFact "f_export_ms_differs_from_dispatch_ms" []) f.exportMsDiffersFromDispatchMs
      else [] }

/-! ## Kernel-Verified General Invariants & Counterexample Regressions -/

/-- General invariant (Blocker 1 / Art. 336 pt. 8): registered-consignee movements ALWAYS reject
    domestic dispatch (`dispatchInOtherMemberState = some false`) whenever not excluded from Arts. 402-407. -/
theorem registered_consignee_always_rejects_domestic_dispatch
    (f : DestinationFallbackFacts)
    (hk : f.movementKind = .toRegisteredConsigneeArt401_2_a_2)
    (hs : f.movementSubjectToArts402To407 ≠ some false)
    (hd : f.dispatchInOtherMemberState = some false) :
    evalArt407DestinationFallback f =
      ⟨.inconsistentRouteArt401_2_a_2RequiresOtherMsDispatch, .notTriggered, .notApplicable, []⟩ := by
  unfold evalArt407DestinationFallback
  simp [hk, hs, hd, isArt407DestinationRoute]

/-- General invariant (Blocker 1 / Art. 336 pt. 8): registered-consignee recovery ALWAYS rejects
    domestic dispatch (`dispatchInOtherMemberState = some false`) regardless of consignor establishment. -/
theorem registered_consignee_recovery_always_rejects_domestic_dispatch
    (f : DestinationRecoveryFacts)
    (hk : f.movementKind = .toRegisteredConsigneeArt401_2_a_2)
    (hs : f.movementSubjectToArts402To407 ≠ some false)
    (hd : f.dispatchInOtherMemberState = some false) :
    evalArt407DestinationRecovery f =
      ⟨.inconsistentRouteArt401_2_a_2RequiresOtherMsDispatch, .notApplicable, []⟩ := by
  unfold evalArt407DestinationRecovery
  simp [hk, hs, hd, isArt407DestinationRoute]

/-- General invariant (Blocker 2): an Art. 407(1) filing waiver NEVER asserts unproved non-filing
    when `fallbackReceiptActuallySubmitted` is omitted; it keeps Art. 407(2) conditional and template unresolved. -/
theorem filing_waiver_without_submission_fact_never_asserts_non_filing
    (f : DestinationFallbackFacts)
    (hr : isArt407DestinationRoute f.movementKind = some true)
    (hs : f.movementSubjectToArts402To407 = some true)
    (hpt2 : ¬(f.movementKind = .toRegisteredConsigneeArt401_2_a_2 ∧ f.dispatchInOtherMemberState = some false))
    (hpt4 : ¬(f.movementKind = .toArt395ExemptRecipientArt401_2_a_4 ∧ f.dispatchInOtherMemberState = some false))
    (hc : f.cannotSubmitReceiptWithinArt404Deadline = some true)
    (hcause : f.inabilityCause = .causedBySystemUnavailabilityAtStatutoryTime ∨
              f.inabilityCause = .causedByPendingArt406_1To3DispatchProcedures)
    (hw : f.dulyJustifiedFilingExceptionArt407_1 = some true)
    (hsub : f.fallbackReceiptActuallySubmitted = none) :
    evalArt407DestinationFallback f =
      ⟨.waivedDulyJustifiedFilingArt407_1, .needsFallbackSubmissionFactForArt407_2, .unresolvedNeedsEvidence,
       [.inputFact "f_fallback_receipt_actually_submitted" []]⟩ := by
  unfold evalArt407DestinationFallback
  rcases hcause with hca | hca <;>
  simp [hr, hs, hpt2, hpt4, hc, hca, hw, hsub, missingIfNone]

/-- General invariant (Blocker 3): point-5 external-transit placement with matching export data and
    unknown attestation ALWAYS requests Art. 405(2) external-transit placement attestation (never exit/non-exit). -/
theorem point5_unknown_attestation_requests_external_transit_placement :
    evalExportFallbackContent
      .placedUnderExternalTransitAtExitOfficeArt401_2_a_5
      .matchesExportReportDataArt405
      .unknown =
      .sendFallbackExternalTransitContentUnverified ∧
    evalExportFallbackContent
      .placedUnderExternalTransitAtExitOfficeArt401_2_a_5
      .matchesExportReportDataArt405
      .attestsExternalTransitPlacementArt405_2 =
      .sendFallbackExternalTransitPlacementReportCompliant ∧
    evalExportFallbackContent
      .placedUnderExternalTransitAtExitOfficeArt401_2_a_5
      .matchesExportReportDataArt405
      .attestsPhysicalEuExitArt405_1 =
      .sendFallbackExportOrNonExitIncompleteOrSwappedContent := by
  decide +kernel

/-- Art. 407(5) general honesty invariant: whenever an Art. 407(4) fallback export, external-transit, or non-exit
    report is triggered (compliant, unverified, or defective), Art. 407(5) ALWAYS surfaces the statutory
    cross-reference defect ("alin. (1)" vs "alin. (4)") and uses HG 1/2016 Annex 36. -/
theorem art407_5_always_surfaces_drafting_defect_when_export_fallback_applies (f : ExportFallbackFacts)
    (h : (evalArt407ExportFallback f).exportAuthorityDuty = .sendFallbackExportExitReportCompliant ∨
         (evalArt407ExportFallback f).exportAuthorityDuty = .sendFallbackExternalTransitPlacementReportCompliant ∨
         (evalArt407ExportFallback f).exportAuthorityDuty = .sendFallbackNonExitReportCompliant ∨
         (evalArt407ExportFallback f).exportAuthorityDuty = .sendFallbackExportOrNonExitIncompleteOrSwappedContent ∨
         (evalArt407ExportFallback f).exportAuthorityDuty = .sendFallbackExportExitContentUnverified ∨
         (evalArt407ExportFallback f).exportAuthorityDuty = .sendFallbackExternalTransitContentUnverified ∨
         (evalArt407ExportFallback f).exportAuthorityDuty = .sendFallbackNonExitContentUnverified) :
    (evalArt407ExportFallback f).art407_5ConsignorCopy = .transmitCopyWithDraftingDefectPara1VsPara4 ∧
    (evalArt407ExportFallback f).templateModel = .annex36FallbackExportReport := by
  unfold evalArt407ExportFallback at h ⊢
  cases hr : isArt407ExportRoute f.exportRoute with
  | none => simp [hr] at h
  | some rb =>
      cases rb with
      | false => simp [hr] at h
      | true =>
          simp only [hr] at h ⊢
          cases hrm : exportRouteMatchesEvent f.exportRoute f.eventKind with
          | some mb =>
              cases mb with
              | false => simp [hrm] at h
              | true =>
                  simp only [hrm] at h ⊢
                  by_cases h1 : f.cannotPrepareElectronicReportAtEventTime = some false ∨
                                f.inabilityCause = .noInabilityElectronicReportAlreadyFiledOrPossible
                  · simp [h1] at h
                  · simp only [h1, ↓reduceIte] at h ⊢
                    by_cases h2 : f.inabilityCause = .unrelatedFailureNotOutageOrArt406CheckArt408
                    · simp [h2] at h
                    · simp only [h2, ↓reduceIte] at h ⊢
                      by_cases h3 : f.cannotPrepareElectronicReportAtEventTime = none ∨ f.inabilityCause = .unknown
                      · simp [h3] at h
                      · simp only [h3, ↓reduceIte] at h ⊢
                        by_cases h4 : f.electronicCanBeCompletedPromptly = some true
                        · simp [h4] at h
                        · simp only [h4, ↓reduceIte] at h ⊢
                          by_cases h5 : f.dulyJustifiedCase = some true
                          · simp [h5] at h
                          · simp only [h5, ↓reduceIte] at h ⊢
                            by_cases h6 : f.electronicCanBeCompletedPromptly = none ∨ f.dulyJustifiedCase = none
                            · simp [h6] at h
                            · simp only [h6, ↓reduceIte] at h ⊢
                              cases hev : f.eventKind with
                              | unknown => simp [hev] at h
                              | physicalExitFromEuArt401_2_a_3
                              | placedUnderExternalTransitAtExitOfficeArt401_2_a_5
                              | goodsNoLongerLeavingEuArt402_1_5 => simp
          | none =>
              simp only [hrm] at h ⊢
              by_cases h1 : f.cannotPrepareElectronicReportAtEventTime = some false ∨
                            f.inabilityCause = .noInabilityElectronicReportAlreadyFiledOrPossible
              · simp [h1] at h
              · simp only [h1, ↓reduceIte] at h ⊢
                by_cases h2 : f.inabilityCause = .unrelatedFailureNotOutageOrArt406CheckArt408
                · simp [h2] at h
                · simp only [h2, ↓reduceIte] at h ⊢
                  by_cases h3 : f.cannotPrepareElectronicReportAtEventTime = none ∨ f.inabilityCause = .unknown
                  · simp [h3] at h
                  · simp only [h3, ↓reduceIte] at h ⊢
                    by_cases h4 : f.electronicCanBeCompletedPromptly = some true
                    · simp [h4] at h
                    · simp only [h4, ↓reduceIte] at h ⊢
                      by_cases h5 : f.dulyJustifiedCase = some true
                      · simp [h5] at h
                      · simp only [h5, ↓reduceIte] at h ⊢
                        by_cases h6 : f.electronicCanBeCompletedPromptly = none ∨ f.dulyJustifiedCase = none
                        · simp [h6] at h
                        · simp only [h6, ↓reduceIte] at h ⊢
                          cases hev : f.eventKind with
                          | unknown => simp [hev] at h
                          | physicalExitFromEuArt401_2_a_3
                          | placedUnderExternalTransitAtExitOfficeArt401_2_a_5
                          | goodsNoLongerLeavingEuArt402_1_5 => simp

/-- Kernel-verified concrete examples covering Art. 407(1)-(6) and all review counterexamples. -/
theorem art407_examples :
    -- 1. Art. 407(1)-(2): DE->RO warehouse during outage -> Annex 35 + forward copy to dispatch MS
    evalArt407DestinationFallback
      ⟨.toFiscalWarehouseArt401_2_a_1, some true, some true,
       .causedBySystemUnavailabilityAtStatutoryTime, some false, some false, some false,
       some true, some true, some true, none⟩ =
      ⟨.submitFallbackReceiptCompliant, .forwardCopyToDispatchMsAuthorityAndConsignor,
       .annex35FallbackReceiptReport, []⟩ ∧
    -- 2. Blocker 2: waived filing under (1) with actual submission TRUE -> evaluates Art. 407(2) & Annex 35
    evalArt407DestinationFallback
      ⟨.toRegisteredConsigneeArt401_2_a_2, some true, some true,
       .causedBySystemUnavailabilityAtStatutoryTime, some true, some false, some false,
       some true, some true, some true, some true⟩ =
      ⟨.waivedDulyJustifiedFilingArt407_1, .forwardCopyToDispatchMsAuthorityAndConsignor,
       .annex35FallbackReceiptReport, []⟩ ∧
    -- 3. Blocker 2: waived filing under (1) with confirmed NO submission -> notTriggeredConfirmedNoFallbackReportSubmitted
    evalArt407DestinationFallback
      ⟨.toRegisteredConsigneeArt401_2_a_2, some true, some true,
       .causedBySystemUnavailabilityAtStatutoryTime, some true, some false, some false,
       some true, some true, some true, some false⟩ =
      ⟨.waivedDulyJustifiedFilingArt407_1, .notTriggeredConfirmedNoFallbackReportSubmitted,
       .notApplicable, []⟩ ∧
    -- 4. Art. 407(2) forwarding waiver never cancels Art. 407(1) filing duty
    evalArt407DestinationFallback
      ⟨.toRegisteredConsigneeArt401_2_a_2, some true, some true,
       .causedBySystemUnavailabilityAtStatutoryTime, some false, some true, some false,
       some true, some true, some true, none⟩ =
      ⟨.submitFallbackReceiptCompliant, .waivedDulyJustifiedForwardingArt407_2,
       .annex35FallbackReceiptReport, []⟩ ∧
    -- 5. Blocker 1: domestic dispatch to Art. 401(2)(a)(2) registered consignee rejected per Art. 336 pt. 8
    evalArt407DestinationFallback
      ⟨.toRegisteredConsigneeArt401_2_a_2, some true, some true,
       .causedBySystemUnavailabilityAtStatutoryTime, some false, some false, some false,
       some false, some true, some true, none⟩ =
      ⟨.inconsistentRouteArt401_2_a_2RequiresOtherMsDispatch, .notTriggered, .notApplicable, []⟩ ∧
    -- 6. Art. 407(3): domestic dispatch & domestic consignor -> Art. 404(5) + HG 128(3) AVR confirmation
    evalArt407DestinationRecovery
      ⟨.toFiscalWarehouseArt401_2_a_1, some true, some true, some true, some false,
       some true, some false, some false⟩ =
      ⟨.submitImmediateElectronicReceiptArt404_1_c,
       .confirmRegistrationToAuthorityAndConsignorArt404_5Hg128_3, []⟩ ∧
    -- 7. Art. 407(4)-(5): point-3 physical EU exit during pending Art. 406(1)-(3) -> Annex 36 + Art. 407(5) defect
    evalArt407ExportFallback
      ⟨.euExitPlaceArt401_2_a_3, .physicalExitFromEuArt401_2_a_3, some true,
       .causedByPendingArt406_1To3DispatchProcedures, some false, some false,
       .matchesExportReportDataArt405, .attestsPhysicalEuExitArt405_1⟩ =
      ⟨.sendFallbackExportExitReportCompliant, .transmitCopyWithDraftingDefectPara1VsPara4,
       .annex36FallbackExportReport, []⟩ ∧
    -- 8. Art. 407(6): post-recovery non-exit with incomplete data -> message-specific Art. 402^1(5) non-exit status
    evalArt407ExportRecovery
      ⟨.exitOfficeExternalTransitArt401_2_a_5, .goodsNoLongerLeavingEuArt402_1_5,
       some true, some true, some false, some false, some true⟩ =
      ⟨.sendImmediateNonExitNotificationArt402_1_5,
       .incompleteNonExitNotificationCannotForwardArt402_1_5, []⟩ ∧
    -- 9. Art. 407(6): post-recovery point-5 external transit placement -> Art. 405(2) report + Art. 405(3) forward
    evalArt407ExportRecovery
      ⟨.exitOfficeExternalTransitArt401_2_a_5, .placedUnderExternalTransitAtExitOfficeArt401_2_a_5,
       some true, some true, some false, some true, some true⟩ =
      ⟨.sendImmediateExternalTransitExportReportArt405_2,
       .verifyAndForwardExportReportViaDispatchMsArt405_3, []⟩ := by
  decide +kernel

theorem art407_missing_facts_checks :
    (evalArt407DestinationRecovery
      ⟨.toFiscalWarehouseArt401_2_a_1, some true, some true, some true, some false,
       some true, none, some false⟩).missingFacts =
      [.inputFact "f_dispatch_in_other_member_state" []] ∧
    (evalArt407ExportRecovery
      ⟨.exitOfficeExternalTransitArt401_2_a_5, .placedUnderExternalTransitAtExitOfficeArt401_2_a_5,
       some true, some true, some false, some true, none⟩).missingFacts =
      [.inputFact "f_export_ms_differs_from_dispatch_ms" []] := by
  decide +kernel

end RoFiscal.Articles.Art407
