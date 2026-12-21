-- ABOUTME: Implements Fiscal Code Arts. 378-385 (Titlul VIII Section 11: registered consignor general rules, authorization application, conditions, issuance/validity/amendments, refusals, obligations/reporting, non-transferability, and revocation).
-- ABOUTME: Pins all 22 active statutory leaves against RoFiscal.Generated.CF.T09.tree with CPF Art. 75 holiday-adjusted deadlines (2025-2032 guard), pending-vs-inapplicable outcomes, and universal kernel-checked Lean proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art378_385

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (cpcFreeDaysDeadlineVerdict evalNextWorkingDayVerdict)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 22 active leaves of Fiscal Code Arts. 378 (1), 379 (2), 380 (1), 381 (7), 382 (2), 383 (3),
384 (1), and 385 (5) from the 10 Dec 2026 snapshot pinned and kernel-verified against
`RoFiscal.Generated.CF.T09.tree`.
-/

private def art378_385Cites : List Cite := [
  -- Art. 378 (single-paragraph article)
  { art := 37800, para := 0, textSha := 0x794928bb21d7e68fe3f2ac2dfa95e7a2bbb6610a277d59f6328fc5377bb26c77 }, -- Art. 378
  -- Art. 379 (2 active leaves)
  { art := 37900, para := 100, textSha := 0xcec1e453d271eba50365cab094d7efe68dfff4e63d5066ef94ef13aa897b77f5 }, -- Art. 379(1)
  { art := 37900, para := 200, textSha := 0x325f587385a8300d96cabe0d81bad7413e1ce063c7eb6b466c3931bd980f1a86 }, -- Art. 379(2)
  -- Art. 380 (single-paragraph article)
  { art := 38000, para := 0, textSha := 0xaeaadb2a111b17ad83be6e56920bfdacbc3e2c23793e82c911e85729c5f64efc }, -- Art. 380
  -- Art. 381 (7 active leaves)
  { art := 38100, para := 100, textSha := 0x1d462e9d2f439fa3271059efa82631e0c2da3ce63891edc5aedbeba976d56861 }, -- Art. 381(1)
  { art := 38100, para := 200, textSha := 0xed271bdb02fede01518b71c60c544cbf665cc4ac9345045e204792208a09ac83 }, -- Art. 381(2)
  { art := 38100, para := 300, textSha := 0x2137307562cf91ce0260430c5bc88ad02bb875533b49bbb89b296d7666cc0592 }, -- Art. 381(3)
  { art := 38100, para := 400, textSha := 0x560e0de0eddecee8272d25975335c9fe4d649ec531353d39c57c2d0b5654b42c }, -- Art. 381(4)
  { art := 38100, para := 500, textSha := 0xe362942a4927aaa6e23e3fb8ce62cc1d9ceeee6ae2a6f82dc35b8bb93bd97972 }, -- Art. 381(5)
  { art := 38100, para := 600, textSha := 0xf29771c32e030aeef540886778c24641a8fa9764ff9b1707b9eab15018430695 }, -- Art. 381(6)
  { art := 38100, para := 700, textSha := 0x7d5e6f317bab8d87f59a4ef0709d74b826aadf872f8ac758b9fd7c2ea142e68e }, -- Art. 381(7)
  -- Art. 382 (2 active leaves)
  { art := 38200, para := 100, textSha := 0x359a61cd66a89b7d4e2625a77f95a3dd8502854614b94ae886d216557780febe }, -- Art. 382(1)
  { art := 38200, para := 200, textSha := 0xdf479de2dc1bb8b7096bfe499803cd2f6d8e769a5ac608409d2ee854bb7d1c8b }, -- Art. 382(2)
  -- Art. 383 (3 active leaves)
  { art := 38300, para := 100, textSha := 0x2e49149ea33d93823884d5d462502323c9941f69fd20e7a19ae44cd65ffedff1 }, -- Art. 383(1)
  { art := 38300, para := 200, textSha := 0x1efa664d06d9eee3e9b03df1458983585c1fe5e124d0294e4052913f935bb761 }, -- Art. 383(2)
  { art := 38300, para := 300, textSha := 0x73db6c3a666c947c1e219f67dcb9cd2e2079036ba21abdb4ae80c9cc2e5da5b6 }, -- Art. 383(3)
  -- Art. 384 (single-paragraph article)
  { art := 38400, para := 0, textSha := 0x4f69af07df9767a95a06c23097c47599fc6df47af9a67df98dafe7abf5536071 }, -- Art. 384
  -- Art. 385 (5 active leaves)
  { art := 38500, para := 100, textSha := 0xdaf7ad32374185fd2dedbdadda51e5d161cd2a6d47b09f97da4fe0a93524a3f6 }, -- Art. 385(1)
  { art := 38500, para := 200, textSha := 0x0cfbacda407500b435ae2bd020dd997f6d6f6a1163bb2991f1ec9dac285948a2 }, -- Art. 385(2)
  { art := 38500, para := 300, textSha := 0x5458c4d9a1bea0e70febe029583aa25531f59c018ee8e0d12bf4f64b40d43595 }, -- Art. 385(3)
  { art := 38500, para := 400, textSha := 0xe3ec9175c8a5d4b66aee86d38aba70ad7df9ba19c8af7237af7511c30ed8841b }, -- Art. 385(4)
  { art := 38500, para := 500, textSha := 0x02f0ca0cb487ba9d37926c3c8599c9ae4bb88ac92751419e305e797b2483b768 }  -- Art. 385(5)
]

theorem art378_385_cites_count : art378_385Cites.length = 22 := by
  decide +kernel

theorem art378_385_cites_fresh :
    art378_385Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art378_385_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 38400, para := 0, textSha := 0x4f69af07df9767a95a06c23097c47599fc6df47af9a67df98dafe7abf5536070 } = false := by
  decide +kernel

/-!
## 2. Shared Outcomes (Separating Pending Evidence from Inapplicable) & Calendar Helpers
-/

/-- Four-state boolean outcome separating unresolved missing facts (`pendingEvidence`) from
    genuinely inapplicable conditions (`notApplicable`). -/
inductive Art378BoolStatus where
  | yes
  | no
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact calendar date outcome separating determined dates from pending evidence and inapplicable rows. -/
inductive Art378DateStatus where
  | determined (day : Day)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

private def toBoolOut : Option Bool → Art378BoolStatus
  | some true => .yes
  | some false => .no
  | none => .pendingEvidence

private def optAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private def optOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

private def firstOfNextMonth (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  if m == 12 then ymd (y + 1) 1 1
  else ymd y (m + 1) 1

private def dayOfFollowingMonth (year : Int) (month : Nat) (dom : Nat) : Day :=
  if month == 12 then ymd (year + 1) 1 dom
  else ymd year (month + 1) dom

private def unwrapVerdictDay : Verdict Day → Option Day
  | .value d => some d
  | _ => none

/-!
## 3. Registered Consignor General Scope & Application (`Art. 378, 379(1)-(2)` + `Art. 336 pct. 9`, `HG pct. 47(2), 48`)
-/

inductive Art378ConsignorActivityKind where
  | dispatchFromImportPlaceAfterFreeCirculationArt378
  | warehousekeeperDispatchOwnImportToOwnWarehouseHg47_2
  | holdStoreOrProduceUnderSuspension
  | dispatchFromNonImportDomesticPremises
deriving DecidableEq, Repr

inductive Art378ScopeStatus where
  | activityPermittedCompliant
  | prohibitedOutsideImportDispatchScope
  | unauthorizedOrMissingFormArt379
  | needsEvidence
deriving DecidableEq, Repr

inductive Art379ApplicationEnclosures where
  | annex20DocumentsHg48_2
  | entryOfficesDeclarationAndProductListHg48_3
  | notApplicable
deriving DecidableEq, Repr

structure Art378_379Facts where
  activityKind : Art378ConsignorActivityKind
  goodsReleasedForFreeCirculationAtImport : Option Bool
  holdsValidCommissionAuthorizationArt379_1 : Option Bool
  applicationFiledInPrescribedFormArt379_2 : Option Bool
deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

structure Art378_379Result where
  status : Art378ScopeStatus
  registeredConsignorAuthorizationRequiredArt378 : Art378BoolStatus
  requiredEnclosuresHg48 : Art379ApplicationEnclosures
  holdingStorageOrProductionUnderSuspensionPermitted : Art378BoolStatus
  dispatchFromPlaceOfImportOnly : Art378BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 378`, `Art. 379(1)-(2)`, `Art. 336 pct. 9`, and `HG pct. 47(2), 48`:
    - `Art. 378` + `HG pct. 47(2)`: dispatching excisable goods released for free circulation from the
      place of import under duty suspension requires registered consignor authorization (including
      authorized warehousekeepers dispatching their own imports to their own tax warehouse).
    - `Art. 336 pct. 9` / `Art. 378`: a registered consignor in that capacity is limited to dispatching goods
      from the place of import upon release for free circulation and is NEVER permitted to hold, store,
      or produce excisable goods under duty suspension.
    - `Art. 379(1)-(2)`: activity in Romania requires valid `Art. 359(1)` Commission authorization
      following an Annex 20 application to territorial customs. Under HG 48(3) only the EU entry
      customs offices declaration and product list (CN and excise codes, annual quantities) attach. -/
def evalArt378And379ConsignorScopeAndActivity (f : Art378_379Facts) : Art378_379Result :=
  match f.activityKind with
  | .holdStoreOrProduceUnderSuspension | .dispatchFromNonImportDomesticPremises =>
      { status := .prohibitedOutsideImportDispatchScope
        registeredConsignorAuthorizationRequiredArt378 := .notApplicable
        requiredEnclosuresHg48 := .notApplicable
        holdingStorageOrProductionUnderSuspensionPermitted := .no
        dispatchFromPlaceOfImportOnly := .yes
        missingFacts := [] }
  | .dispatchFromImportPlaceAfterFreeCirculationArt378
  | .warehousekeeperDispatchOwnImportToOwnWarehouseHg47_2 =>
      let allOk :=
        optAnd f.goodsReleasedForFreeCirculationAtImport
          (optAnd f.holdsValidCommissionAuthorizationArt379_1 f.applicationFiledInPrescribedFormArt379_2)
      let st : Art378ScopeStatus :=
        match f.goodsReleasedForFreeCirculationAtImport with
        | some false => .prohibitedOutsideImportDispatchScope
        | _ =>
            match allOk with
            | some true => .activityPermittedCompliant
            | some false => .unauthorizedOrMissingFormArt379
            | none => .needsEvidence
      { status := st
        registeredConsignorAuthorizationRequiredArt378 := .yes
        requiredEnclosuresHg48 :=
          if f.activityKind == .warehousekeeperDispatchOwnImportToOwnWarehouseHg47_2 then
            .entryOfficesDeclarationAndProductListHg48_3
          else .annex20DocumentsHg48_2
        holdingStorageOrProductionUnderSuspensionPermitted := .no
        dispatchFromPlaceOfImportOnly := .yes
        missingFacts :=
          if st != .needsEvidence then []
          else
            missingIfNone (.inputFact "f_goods_released_for_free_circulation_at_import" [])
              f.goodsReleasedForFreeCirculationAtImport ++
            missingIfNone (.inputFact "f_holds_valid_commission_authorization_art379_1" [])
              f.holdsValidCommissionAuthorizationArt379_1 ++
            missingIfNone (.inputFact "f_application_filed_in_prescribed_form_art379_2" [])
              f.applicationFiledInPrescribedFormArt379_2 }

/-!
## 4. Substantive Authorization Conditions (`Art. 380(a)-(d)` + `HG pct. 49`)
-/

inductive Art380ApplicantLegalForm where
  | naturalPersonArt380_b
  | legalPersonArt380_c
deriving DecidableEq, Repr

inductive Art380ConditionsStatus where
  | eligibleForAuthorization
  | disqualifiedByArt380Condition
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art380ConditionsFacts where
  applicantLegalForm : Art380ApplicantLegalForm
  hgRequiredDocumentsSubmittedArt380_a : Option Bool
  applicantOrAdminsIncapacitatedArt380_bc : Option Bool
  applicantOrAdminsArt364_1_dConvictionOrDeferredSentence : Option Bool
  allAdministratorsMeetArt380_c : Option Bool
  anafTaxArrearsLeiArt380_d : Option Rat
deriving DecidableEq, Repr

structure Art380ConditionsResult where
  status : Art380ConditionsStatus
  criminalAndCapacityGatePassedArt380_bc : Art378BoolStatus
  zeroAnafArrearsGatePassedArt380_d : Art378BoolStatus
  authorizationEligibleArt380 : Art378BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 380(a)-(d)` and `HG pct. 49`:
    - All four gates are cumulative: `(a)` HG required documents presented, `(b)/(c)` legal capacity and
      clean criminal/deferred-sentence record across `Art. 364(1)(d)` offences (natural person or legal
      person AND all administrators), and `(d)` zero ANAF-administered consolidated state budget arrears
      (`anafTaxArrearsLeiArt380_d == 0`). -/
def evalArt380ConsignorAuthorizationConditions (f : Art380ConditionsFacts) : Art380ConditionsResult :=
  let badArrears : Bool :=
    match f.anafTaxArrearsLeiArt380_d with | some a => decide (a < 0) | none => false
  if badArrears then
    { status := .invalidInput
      criminalAndCapacityGatePassedArt380_bc := .notApplicable
      zeroAnafArrearsGatePassedArt380_d := .notApplicable
      authorizationEligibleArt380 := .notApplicable
      missingFacts := [] }
  else
    let capOk := f.applicantOrAdminsIncapacitatedArt380_bc.map (fun b => !b)
    let crimOk := f.applicantOrAdminsArt364_1_dConvictionOrDeferredSentence.map (fun b => !b)
    -- Absence of a known adverse finding does not establish clearance of every administrator.
    let crimCapOk :=
      match f.applicantLegalForm with
      | .naturalPersonArt380_b => optAnd capOk crimOk
      | .legalPersonArt380_c => optAnd (optAnd capOk crimOk) f.allAdministratorsMeetArt380_c
    let arrearsOk := f.anafTaxArrearsLeiArt380_d.map (fun a => decide (a == 0))
    let allOk := optAnd f.hgRequiredDocumentsSubmittedArt380_a (optAnd crimCapOk arrearsOk)
    let st : Art380ConditionsStatus :=
      match allOk with
      | some true => .eligibleForAuthorization
      | some false => .disqualifiedByArt380Condition
      | none => .needsEvidence
    { status := st
      criminalAndCapacityGatePassedArt380_bc := toBoolOut crimCapOk
      zeroAnafArrearsGatePassedArt380_d := toBoolOut arrearsOk
      authorizationEligibleArt380 := toBoolOut allOk
      missingFacts :=
        if st != .needsEvidence then []
        else
          missingIfNone (.inputFact "f_hg_required_documents_submitted_art380_a" [])
            f.hgRequiredDocumentsSubmittedArt380_a ++
          missingIfNone (.inputFact "f_applicant_or_admins_incapacitated_art380_bc" [])
            f.applicantOrAdminsIncapacitatedArt380_bc ++
          missingIfNone (.inputFact "f_applicant_or_admins_art364_1_d_conviction_or_deferred_sentence" [])
            f.applicantOrAdminsArt364_1_dConvictionOrDeferredSentence ++
          missingIfNone (.inputFact "f_anaf_tax_arrears_lei_art380_d_lei" []) f.anafTaxArrearsLeiArt380_d ++
          (if f.applicantLegalForm == .legalPersonArt380_c then
            missingIfNone (.inputFact "f_all_administrators_meet_art380_c" []) f.allAdministratorsMeetArt380_c
          else []) }

/-!
## 5. Authorization Issuance, Validity Start, Amendments & Refusal (`Art. 381(1)-(7), 382(1)-(2)` + `HG pct. 50-51`)
-/

inductive Art381_382OperationKind where
  | initialIssuanceArt381_1_4
  | exOfficioAmendmentArt381_5_6
  | amendmentOnRequestArt381_5_7
  | authorizationRefusalAndAppealArt382_1_2
deriving DecidableEq, Repr

inductive Art382AppealForum where
  | mfCentralAppealsStructureArt382_2
  | notApplicable
deriving DecidableEq, Repr

inductive Art381_382Status where
  | compliantOrValid
  | proceduralOrDeadlineBreach
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art381_382LifecycleFacts where
  operationKind : Art381_382OperationKind
  -- Art. 381(1)-(4)
  completeDossierSubmittedDay : Option Day
  authorizationIssuedDay : Option Day
  allMandatoryArt381_3ElementsIncluded : Option Bool
  applicantIsAlsoAuthorizedWarehousekeeperArt381_4 : Option Bool
  guaranteeProofSubmittedDayArt381_4 : Option Day
  guaranteeInApprovedAmountAndFormArt381_4 : Option Bool
  -- Art. 381(6)-(7) amendments
  priorNoticeAndReasonsGivenBeforeExOfficioAmendment : Option Bool
  materialErrorCorrectedWithOriginalStartHg50_3 : Option Bool
  amendmentRequestCompliantWithHg50_4 : Option Bool
  -- Art. 382(1)-(2) refusal
  refusalCommunicatedInWritingWithReasons : Option Bool
deriving DecidableEq, Repr

structure Art381_382LifecycleResult where
  status : Art381_382Status
  issuanceDeadline60DaysArt381_1 : Art378DateStatus
  validityStartDayArt381_4 : Art378DateStatus
  unlimitedValidityPeriodHg50_2 : Art378BoolStatus
  tacitApprovalAppliesArt381_2 : Art378BoolStatus
  refusalAppealForumArt382_2 : Art382AppealForum
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 381(1)-(7)`, `Art. 382(1)-(2)`, and `HG pct. 50-51`:
    - `(1)-(3)`: 60-day CPF Art. 75 issuance deadline (2025–2032 holiday guard), absolute exclusion of
      tacit approval (`tacitApprovalAppliesArt381_2 = .no`), and mandatory `(3)(a)-(f)` contents.
    - `(4)` + `HG pct. 50(2)`: unlimited validity starting on the **date of issuance** if the applicant
      is also an authorized warehousekeeper, or on the **1st of the month following** proof of approved
      guarantee constitution otherwise.
    - `(5)-(7)`: ex officio correction of a material error requires prior notice, reasons and
      preservation of the original validity start under HG 50(3). On-request amendment follows
      `HG pct. 50(4)`.
    - `Art. 382(1)-(2)`: written motivated refusal; appealable to MF central appeals structure. -/
def evalArt381And382ConsignorIssuanceAmendmentAndRefusal (f : Art381_382LifecycleFacts) : Art381_382LifecycleResult :=
  let mf381 : List FactKey :=
    match f.operationKind with
    | .initialIssuanceArt381_1_4 =>
        missingIfNone (.inputFact "f_complete_dossier_submitted_date" []) f.completeDossierSubmittedDay ++
        missingIfNone (.inputFact "f_authorization_issued_date" []) f.authorizationIssuedDay ++
        missingIfNone (.inputFact "f_all_mandatory_art381_3_elements_included" [])
          f.allMandatoryArt381_3ElementsIncluded ++
        missingIfNone (.inputFact "f_applicant_is_also_authorized_warehousekeeper_art381_4" [])
          f.applicantIsAlsoAuthorizedWarehousekeeperArt381_4 ++
        (if f.applicantIsAlsoAuthorizedWarehousekeeperArt381_4 == some false then
          missingIfNone (.inputFact "f_guarantee_proof_submitted_day_art381_4_date" [])
            f.guaranteeProofSubmittedDayArt381_4 ++
          missingIfNone (.inputFact "f_guarantee_in_approved_amount_and_form_art381_4" [])
            f.guaranteeInApprovedAmountAndFormArt381_4
        else [])
    | .exOfficioAmendmentArt381_5_6 =>
        missingIfNone (.inputFact "f_prior_notice_and_reasons_given_before_ex_officio_amendment" [])
          f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment ++
        missingIfNone (.inputFact "f_material_error_corrected_with_original_start_hg50_3" [])
          f.materialErrorCorrectedWithOriginalStartHg50_3
    | .amendmentOnRequestArt381_5_7 =>
        missingIfNone (.inputFact "f_amendment_request_compliant_with_hg50_4" []) f.amendmentRequestCompliantWithHg50_4
    | .authorizationRefusalAndAppealArt382_1_2 =>
        missingIfNone (.inputFact "f_refusal_communicated_in_writing_with_reasons" [])
          f.refusalCommunicatedInWritingWithReasons
  let res : Art381_382LifecycleResult :=
    match f.operationKind with
    | .initialIssuanceArt381_1_4 =>
        let deadline : Art378DateStatus :=
          match f.completeDossierSubmittedDay with
          | none => .pendingEvidence
          | some subDay =>
              match unwrapVerdictDay (cpcFreeDaysDeadlineVerdict subDay 60) with
              | none => .notApplicable
              | some due => .determined due
        let pending : Art381_382LifecycleResult :=
          { status := .needsEvidence
            issuanceDeadline60DaysArt381_1 := deadline
            validityStartDayArt381_4 := .pendingEvidence
            unlimitedValidityPeriodHg50_2 := .yes
            tacitApprovalAppliesArt381_2 := .no
            refusalAppealForumArt382_2 := .notApplicable
            missingFacts := [] }
        -- Check each known pair even if the remaining date is unavailable.
        let beforeDossier := fun day => f.completeDossierSubmittedDay.any (day < ·)
        let prematureProof := f.applicantIsAlsoAuthorizedWarehousekeeperArt381_4 == some false &&
          f.guaranteeProofSubmittedDayArt381_4.any fun day =>
            beforeDossier day || f.authorizationIssuedDay.any (day < ·)
        if f.authorizationIssuedDay.any beforeDossier || prematureProof then
          { pending with
            status := .invalidInput
            validityStartDayArt381_4 := .notApplicable
            unlimitedValidityPeriodHg50_2 := .notApplicable }
        else
          match deadline, f.authorizationIssuedDay with
          | .notApplicable, _ =>
              { pending with status := .outsideHolidayCalendar2025_2032, validityStartDayArt381_4 := .notApplicable }
          | .determined due, some issued =>
              let (startOut, startOk) : Art378DateStatus × Option Bool :=
                match f.applicantIsAlsoAuthorizedWarehousekeeperArt381_4 with
                | some true => (.determined issued, some true)
                | some false =>
                    match f.guaranteeProofSubmittedDayArt381_4, f.guaranteeInApprovedAmountAndFormArt381_4 with
                    | some proofDay, some true => (.determined (firstOfNextMonth proofDay), some true)
                    | _, some false => (.notApplicable, some false)
                    | _, _ => (.pendingEvidence, none)
                | none => (.pendingEvidence, none)
              let overall := optAnd (some (decide (issued ≤ due))) (optAnd f.allMandatoryArt381_3ElementsIncluded startOk)
              let st : Art381_382Status :=
                match overall with
                | some true => .compliantOrValid
                | some false => .proceduralOrDeadlineBreach
                | none => .needsEvidence
              { pending with status := st, validityStartDayArt381_4 := startOut }
          | _, _ => pending
    | .exOfficioAmendmentArt381_5_6 =>
        let st : Art381_382Status :=
          match optAnd f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment
              f.materialErrorCorrectedWithOriginalStartHg50_3 with
          | some true => .compliantOrValid
          | some false => .proceduralOrDeadlineBreach
          | none => .needsEvidence
        { status := st
          issuanceDeadline60DaysArt381_1 := .notApplicable
          validityStartDayArt381_4 := .notApplicable
          unlimitedValidityPeriodHg50_2 := .notApplicable
          tacitApprovalAppliesArt381_2 := .no
          refusalAppealForumArt382_2 := .notApplicable
          missingFacts := [] }
    | .amendmentOnRequestArt381_5_7 =>
        let st : Art381_382Status :=
          match f.amendmentRequestCompliantWithHg50_4 with
          | some true => .compliantOrValid
          | some false => .proceduralOrDeadlineBreach
          | none => .needsEvidence
        { status := st
          issuanceDeadline60DaysArt381_1 := .notApplicable
          validityStartDayArt381_4 := .notApplicable
          unlimitedValidityPeriodHg50_2 := .notApplicable
          tacitApprovalAppliesArt381_2 := .no
          refusalAppealForumArt382_2 := .notApplicable
          missingFacts := [] }
    | .authorizationRefusalAndAppealArt382_1_2 =>
        let st : Art381_382Status :=
          match f.refusalCommunicatedInWritingWithReasons with
          | some true => .compliantOrValid
          | some false => .proceduralOrDeadlineBreach
          | none => .needsEvidence
        { status := st
          issuanceDeadline60DaysArt381_1 := .notApplicable
          validityStartDayArt381_4 := .notApplicable
          unlimitedValidityPeriodHg50_2 := .notApplicable
          tacitApprovalAppliesArt381_2 := .no
          refusalAppealForumArt382_2 := .mfCentralAppealsStructureArt382_2
          missingFacts := [] }
  { res with missingFacts := if res.status == .needsEvidence then mf381 else [] }

/-!
## 6. Registered Consignor Obligations, Change Notices & Monthly Reporting (`Art. 383(1)-(3)` + `HG pct. 8(17),(19), 50(4), 52`)
-/

inductive Art383CheckKind where
  | preDispatchExciseGuaranteeArt383_1
  | newImportLocationAdvanceNoticeHg50_4_a
  | identificationChangeNoticeHg50_4_b
  | newProductTypeAdvanceNoticeHg50_4_c
  | monthlyDeliveryReportArt383_3
deriving DecidableEq, Repr

inductive Art383ObligationStatus where
  | compliant
  | nonCompliant
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art383ObligationFacts where
  checkKind : Art383CheckKind
  -- Art. 383(1) + HG pct. 8(17),(19)
  guaranteePostedBeforeDispatchArt383_1 : Option Bool
  warehousekeeperOwnImportToOwnWarehouseHg8_19 : Option Bool
  -- Art. 383(2) + HG pct. 50(4)(a)-(c)
  plannedReleaseForFreeCirculationDay : Option Day
  tradeRegisterChangeRegisteredDay : Option Day
  amendmentRequestSubmittedDay : Option Day
  tradeRegisterCertificateAttachedHg50_4_b : Option Bool
  holderAndAdministratorCriminalRecordsAttachedHg50_4_b : Option Bool
  -- Art. 383(3) + HG pct. 52(3)
  reportingYear : Option Nat
  reportingMonth : Option Nat
  reportSubmittedDay : Option Day
deriving DecidableEq, Repr

structure Art383ObligationResult where
  status : Art383ObligationStatus
  statutoryDeadline : Art378DateStatus
  submissionTimely : Art378BoolStatus
  breachExcludedFromArt385_1_aRevocation : Art378BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 383(1)-(3)` and `HG pct. 8(17),(19), 50(4), 52`:
    - `(1)`: mandatory excise guarantee before dispatch (for a warehousekeeper-consignor under `HG pct. 8(19)`,
      separate consignor guarantee is required only for dispatches to locations other than own tax warehouses).
    - `(2)` + `HG pct. 50(4)(a)-(c)`: 15-day advance notice for new import location, 15-day post-ONRC CPF Art. 75
      notice with the registration certificate and criminal records for identification changes,
      and 30-day advance notice for new excisable product types.
    - `(3)` + `HG pct. 52(3)`: monthly centralized delivery report (`Anexa nr. 21`) due online by the 15th
      of the following month (CPF Art. 75 adjusted within 2025–2032); expressly NOT listed in `Art. 385(1)(a)`
      revocation grounds (`Art. 385(1)(a)` covers only `Art. 383(1)` and `(2)`). -/
def evalArt383ConsignorObligationsAndReporting (f : Art383ObligationFacts) : Art383ObligationResult :=
  let mf383 : List FactKey :=
    match f.checkKind with
    | .preDispatchExciseGuaranteeArt383_1 =>
        missingIfNone (.inputFact "f_warehousekeeper_own_import_to_own_warehouse_hg8_19" [])
          f.warehousekeeperOwnImportToOwnWarehouseHg8_19 ++
        missingIfNone (.inputFact "f_guarantee_posted_before_dispatch_art383_1" [])
          f.guaranteePostedBeforeDispatchArt383_1
    | .newImportLocationAdvanceNoticeHg50_4_a | .newProductTypeAdvanceNoticeHg50_4_c =>
        missingIfNone (.inputFact "f_planned_release_for_free_circulation_date" [])
          f.plannedReleaseForFreeCirculationDay ++
        missingIfNone (.inputFact "f_amendment_request_submitted_date" []) f.amendmentRequestSubmittedDay
    | .identificationChangeNoticeHg50_4_b =>
        missingIfNone (.inputFact "f_trade_register_change_registered_date" []) f.tradeRegisterChangeRegisteredDay ++
        missingIfNone (.inputFact "f_amendment_request_submitted_date" []) f.amendmentRequestSubmittedDay ++
        missingIfNone (.inputFact "f_trade_register_certificate_attached_hg50_4_b" [])
          f.tradeRegisterCertificateAttachedHg50_4_b ++
        missingIfNone (.inputFact "f_holder_and_administrator_criminal_records_attached_hg50_4_b" [])
          f.holderAndAdministratorCriminalRecordsAttachedHg50_4_b
    | .monthlyDeliveryReportArt383_3 =>
        missingIfNone (.inputFact "f_reporting_year" []) f.reportingYear ++
        missingIfNone (.inputFact "f_reporting_month" []) f.reportingMonth ++
        missingIfNone (.inputFact "f_report_submitted_date" []) f.reportSubmittedDay
  let res : Art383ObligationResult :=
    match f.checkKind with
  | .preDispatchExciseGuaranteeArt383_1 =>
      let st : Art383ObligationStatus :=
        match optOr f.warehousekeeperOwnImportToOwnWarehouseHg8_19 f.guaranteePostedBeforeDispatchArt383_1 with
        | some true => .compliant
        | some false => .nonCompliant
        | none => .needsEvidence
      { status := st
        statutoryDeadline := .notApplicable
        submissionTimely := .notApplicable
        breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
  | .newImportLocationAdvanceNoticeHg50_4_a =>
      match f.plannedReleaseForFreeCirculationDay with
      | none =>
          { status := .needsEvidence
            statutoryDeadline := .pendingEvidence
            submissionTimely := .pendingEvidence
            breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
      | some relDay =>
          let latest := relDay - 15
          match f.amendmentRequestSubmittedDay with
          | none =>
              { status := .needsEvidence
                statutoryDeadline := .determined latest
                submissionTimely := .pendingEvidence
                breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
          | some sub =>
              let ok := decide (sub + 15 ≤ relDay)
              { status := if ok then .compliant else .nonCompliant
                statutoryDeadline := .determined latest
                submissionTimely := if ok then .yes else .no
                breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
  | .identificationChangeNoticeHg50_4_b =>
      match f.tradeRegisterChangeRegisteredDay with
      | none =>
          { status := .needsEvidence
            statutoryDeadline := .pendingEvidence
            submissionTimely := .pendingEvidence
            breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
      | some regDay =>
          match unwrapVerdictDay (cpcFreeDaysDeadlineVerdict regDay 15) with
          | none =>
              { status := .outsideHolidayCalendar2025_2032
                statutoryDeadline := .notApplicable
                submissionTimely := .notApplicable
                breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
          | some due =>
              match f.amendmentRequestSubmittedDay with
              | none =>
                  { status := .needsEvidence
                    statutoryDeadline := .determined due
                    submissionTimely := .pendingEvidence
                    breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
              | some sub =>
                  if sub < regDay then
                    { status := .invalidInput
                      statutoryDeadline := .determined due
                      submissionTimely := .notApplicable
                      breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
                  else
                    let timely := decide (sub ≤ due)
                    let enclosed := optAnd f.tradeRegisterCertificateAttachedHg50_4_b
                      f.holderAndAdministratorCriminalRecordsAttachedHg50_4_b
                    let st : Art383ObligationStatus :=
                      match optAnd (some timely) enclosed with
                      | some true => .compliant
                      | some false => .nonCompliant
                      | none => .needsEvidence
                    { status := st
                      statutoryDeadline := .determined due
                      submissionTimely := if timely then .yes else .no
                      breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
  | .newProductTypeAdvanceNoticeHg50_4_c =>
      match f.plannedReleaseForFreeCirculationDay with
      | none =>
          { status := .needsEvidence
            statutoryDeadline := .pendingEvidence
            submissionTimely := .pendingEvidence
            breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
      | some relDay =>
          let latest := relDay - 30
          match f.amendmentRequestSubmittedDay with
          | none =>
              { status := .needsEvidence
                statutoryDeadline := .determined latest
                submissionTimely := .pendingEvidence
                breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
          | some sub =>
              let ok := decide (sub + 30 ≤ relDay)
              { status := if ok then .compliant else .nonCompliant
                statutoryDeadline := .determined latest
                submissionTimely := if ok then .yes else .no
                breachExcludedFromArt385_1_aRevocation := .no, missingFacts := [] }
  | .monthlyDeliveryReportArt383_3 =>
      match f.reportingYear, f.reportingMonth with
      | some yr, some mo =>
          if mo < 1 || mo > 12 then
            { status := .invalidInput
              statutoryDeadline := .notApplicable
              submissionTimely := .notApplicable
              breachExcludedFromArt385_1_aRevocation := .yes, missingFacts := [] }
          else
            let rawDue := dayOfFollowingMonth (yr : Int) mo 15
            match unwrapVerdictDay (evalNextWorkingDayVerdict rawDue) with
            | none =>
                { status := .outsideHolidayCalendar2025_2032
                  statutoryDeadline := .notApplicable
                  submissionTimely := .notApplicable
                  breachExcludedFromArt385_1_aRevocation := .yes, missingFacts := [] }
            | some due =>
                match f.reportSubmittedDay with
                | none =>
                    { status := .needsEvidence
                      statutoryDeadline := .determined due
                      submissionTimely := .pendingEvidence
                      breachExcludedFromArt385_1_aRevocation := .yes, missingFacts := [] }
                | some sub =>
                    if sub < dayOfFollowingMonth (yr : Int) mo 1 then
                      { status := .invalidInput
                        statutoryDeadline := .determined due
                        submissionTimely := .notApplicable
                        breachExcludedFromArt385_1_aRevocation := .yes, missingFacts := [] }
                    else
                      let ok := decide (sub ≤ due)
                      { status := if ok then .compliant else .nonCompliant
                        statutoryDeadline := .determined due
                        submissionTimely := if ok then .yes else .no
                        breachExcludedFromArt385_1_aRevocation := .yes, missingFacts := [] }
      | _, _ =>
          { status := .needsEvidence
            statutoryDeadline := .pendingEvidence
            submissionTimely := .pendingEvidence
            breachExcludedFromArt385_1_aRevocation := .yes, missingFacts := [] }

  { res with missingFacts := if res.status == .needsEvidence then mf383 else [] }

/-!
## 7. Non-Transferability of Registered Consignor Authorization (`Art. 384`)
-/

inductive Art384TransferScenario where
  | attemptedTransferToAnotherPersonArt384
  | unchangedNamedConsignorOperating
deriving DecidableEq, Repr

inductive Art384TransferStatus where
  | authorizationRemainsWithNamedHolder
  | transferProhibitedNewAuthorizationRequired
deriving DecidableEq, Repr

structure Art384TransferFacts where
  scenario : Art384TransferScenario
deriving DecidableEq, Repr

structure Art384TransferResult where
  status : Art384TransferStatus
  issuedExclusivelyToNamedConsignorArt384 : Art378BoolStatus
  authorizationTransferableArt384 : Art378BoolStatus
deriving DecidableEq, Repr

/-- Evaluates `Art. 384`: registered consignor authorizations are issued exclusively to the named
    registered consignor and are strictly non-transferable. -/
def evalArt384ConsignorNonTransferability (f : Art384TransferFacts) : Art384TransferResult :=
  match f.scenario with
  | .unchangedNamedConsignorOperating =>
      { status := .authorizationRemainsWithNamedHolder
        issuedExclusivelyToNamedConsignorArt384 := .yes
        authorizationTransferableArt384 := .no }
  | .attemptedTransferToAnotherPersonArt384 =>
      { status := .transferProhibitedNewAuthorizationRequired
        issuedExclusivelyToNamedConsignorArt384 := .yes
        authorizationTransferableArt384 := .no }

/-!
## 8. Revocation, 60-Day Relinquishment Notice, SPV/Domicile Communication & Appeals (`Art. 385(1)-(5)`)
-/

inductive Art385CommunicationChannel where
  | anafSpvElectronicPlatformArt385_3
  | fiscalDomicileDeliveryCpf47_8_10
  | fiscalDomicileDoorNoticePostingCpf47_9
  | otherUnlistedChannel
deriving DecidableEq, Repr

inductive Art385RevocationMeasure where
  | noneEstablished
  | revocationArt385_1_a_d
  | voluntarySurrenderRevocationArt385_1_e_2
deriving DecidableEq, Repr

inductive Art385RevocationStatus where
  | revocationEstablished
  | surrenderNoticeNonCompliantArt385_2
  | invalidCommunicationArt385_3
  | invalidInput
  | noRevocationGround
  | needsEvidence
deriving DecidableEq, Repr

structure Art385RevocationFacts where
  -- Art. 385(1)(a)-(e)
  breachedArt383_1Or383_2Art385_1_a : Option Bool
  anafArrearsOverdueDaysArt385_1_b : Option Nat
  naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385_1_cd : Option Bool
  voluntarySurrenderRequestedArt385_1_e : Option Bool
  -- Art. 385(2) 60-day advance surrender notice
  surrenderNoticeSubmittedDay : Option Day
  intendedSurrenderEffectiveDay : Option Day
  -- Art. 385(3) communication (SPV, fiscal domicile delivery, or door notice posting)
  communicationChannel : Option Art385CommunicationChannel
  communicationOrDoorPostingDay : Option Day
  -- Art. 385(4)-(5) appeal
  administrativeAppealFiled : Option Bool
deriving DecidableEq, Repr

structure Art385RevocationResult where
  status : Art385RevocationStatus
  applicableMeasure : Art385RevocationMeasure
  surrenderNoticeLatestDayArt385_2 : Art378DateStatus
  communicationChannelValidArt385_3 : Art378BoolStatus
  effectiveFromDayArt385_3 : Art378DateStatus
  appealForumArt385_4 : Art382AppealForum
  appealSuspendsEffectsArt385_5 : Art378BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Without an established decision there are no effects for an appeal to suspend. -/
private def beforeDecision (status : Art385RevocationStatus) (measure : Art385RevocationMeasure)
    (latest : Art378DateStatus) : Art385RevocationResult :=
  { status := status
    applicableMeasure := measure
    surrenderNoticeLatestDayArt385_2 := latest
    communicationChannelValidArt385_3 := .notApplicable
    effectiveFromDayArt385_3 := .notApplicable
    appealForumArt385_4 := .notApplicable
    appealSuspendsEffectsArt385_5 := .notApplicable
    missingFacts := [] }

/-- Art. 385(3)-(5). A permitted channel and its service date establish the effects of a decision.
    Door posting under CPF 47(9) denotes refusal or absence and counts on the posting date. -/
private def servedDecision (f : Art385RevocationFacts) (measure : Art385RevocationMeasure)
    (latest : Art378DateStatus) (noticeDay : Option Day) : Art385RevocationResult :=
  let pending := beforeDecision .needsEvidence measure latest
  match f.communicationChannel with
  | none =>
      { pending with
        communicationChannelValidArt385_3 := .pendingEvidence
        effectiveFromDayArt385_3 := .pendingEvidence }
  | some .otherUnlistedChannel =>
      { beforeDecision .invalidCommunicationArt385_3 measure latest with
        communicationChannelValidArt385_3 := .no }
  | some .anafSpvElectronicPlatformArt385_3
  | some .fiscalDomicileDeliveryCpf47_8_10
  | some .fiscalDomicileDoorNoticePostingCpf47_9 =>
      match f.communicationOrDoorPostingDay with
      | none =>
          { pending with
            communicationChannelValidArt385_3 := .yes
            effectiveFromDayArt385_3 := .pendingEvidence }
      | some day =>
          if noticeDay.any (day < ·) then
            beforeDecision .invalidInput measure latest
          else
            { status := .revocationEstablished
              applicableMeasure := measure
              surrenderNoticeLatestDayArt385_2 := latest
              communicationChannelValidArt385_3 := .yes
              effectiveFromDayArt385_3 := .determined day
              appealForumArt385_4 := if f.administrativeAppealFiled == some true then
                .mfCentralAppealsStructureArt382_2 else .notApplicable
              appealSuspendsEffectsArt385_5 := .no
              missingFacts := [] }

/-- Art. 385(1) allows revocation. A ground alone does not establish a communicated decision.
    Evaluate (a)-(d) first so a request under (e) cannot mask unresolved independent grounds.
    The minimum lead time under (2) is measured backwards from the proposed surrender date. -/
def evalArt385ConsignorRevocationAndAppeals (f : Art385RevocationFacts) : Art385RevocationResult :=
  let res : Art385RevocationResult :=
    let arrears30Trig := f.anafArrearsOverdueDaysArt385_1_b.map (fun d => decide (d > 30))
    let stdGround := optOr f.breachedArt383_1Or383_2Art385_1_a
      (optOr arrears30Trig f.naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385_1_cd)
    match stdGround, f.voluntarySurrenderRequestedArt385_1_e with
    | some true, _ => servedDecision f .revocationArt385_1_a_d .notApplicable none
    | some false, some false => beforeDecision .noRevocationGround .noneEstablished .notApplicable
    | some false, some true =>
        let measure := Art385RevocationMeasure.voluntarySurrenderRevocationArt385_1_e_2
        match f.intendedSurrenderEffectiveDay with
        | none => beforeDecision .needsEvidence measure .pendingEvidence
        | some target =>
            let latest := target - 60
            match f.surrenderNoticeSubmittedDay with
            | none => beforeDecision .needsEvidence measure (.determined latest)
            | some submitted =>
                if submitted > latest then
                  beforeDecision .surrenderNoticeNonCompliantArt385_2 measure (.determined latest)
                else servedDecision f measure (.determined latest) (some submitted)
    | _, _ => beforeDecision .needsEvidence .noneEstablished .notApplicable
  let mf385 : List FactKey :=
    if res.status != .needsEvidence then []
    else if res.applicableMeasure == .noneEstablished then
      missingIfNone (.inputFact "f_breached_art383_1_or383_2_art385_1_a" []) f.breachedArt383_1Or383_2Art385_1_a ++
      missingIfNone (.inputFact "f_anaf_arrears_overdue_days_art385_1_b" []) f.anafArrearsOverdueDaysArt385_1_b ++
      missingIfNone (.inputFact "f_natural_or_legal_or_admin_art364_1_d_conviction_or_deferred_art385_1_cd" [])
        f.naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385_1_cd ++
      missingIfNone (.inputFact "f_voluntary_surrender_requested_art385_1_e" []) f.voluntarySurrenderRequestedArt385_1_e
    else if res.effectiveFromDayArt385_3 == .pendingEvidence then
      missingIfNone (.inputFact "f_communication_channel" []) f.communicationChannel ++
      missingIfNone (.inputFact "f_communication_or_door_posting_date" []) f.communicationOrDoorPostingDay
    else
      missingIfNone (.inputFact "f_intended_surrender_effective_date" []) f.intendedSurrenderEffectiveDay ++
      missingIfNone (.inputFact "f_surrender_notice_submitted_date" []) f.surrenderNoticeSubmittedDay
  { res with missingFacts := mf385 }

/-!
## 9. Universal Kernel-Checked Statutory Invariants & Boundary Proofs
-/

/-- **Universal Theorem (`Art. 378 / Art. 336 pct. 9`)**: A registered consignor in that capacity is never permitted
    to hold, store, or produce excisable goods under excise duty suspension, and may dispatch ONLY
    from the place of import upon release for free circulation. -/
theorem art378_consignor_cannot_hold_store_or_produce_under_suspension (f : Art378_379Facts) :
    (evalArt378And379ConsignorScopeAndActivity f).holdingStorageOrProductionUnderSuspensionPermitted = .no ∧
    (evalArt378And379ConsignorScopeAndActivity f).dispatchFromPlaceOfImportOnly = .yes := by
  cases f with
  | mk act _ _ _ => cases act <;> simp [evalArt378And379ConsignorScopeAndActivity]

/-- **Universal Theorem (`Art. 380(d)`)**: Positive ANAF tax arrears ALWAYS disqualify registered
    consignor authorization. -/
theorem art380_d_positive_anaf_arrears_disqualifies (f : Art380ConditionsFacts) (a : Rat)
    (hArr : f.anafTaxArrearsLeiArt380_d = some a)
    (hNotNeg : ¬ (a < 0)) (hNeZero : a ≠ 0) :
    (evalArt380ConsignorAuthorizationConditions f).status = .disqualifiedByArt380Condition ∧
    (evalArt380ConsignorAuthorizationConditions f).authorizationEligibleArt380 = .no := by
  have hOptAndFalse : ∀ x : Option Bool, optAnd x (some false) = some false := by
    intro x
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  unfold evalArt380ConsignorAuthorizationConditions
  simp [hArr, hNotNeg, hNeZero, hOptAndFalse, toBoolOut]

/-- **Universal Theorem (`Art. 381(2)`)**: Tacit approval NEVER applies to registered consignor
    authorization procedures. -/
theorem art381_2_tacit_approval_never_applies (f : Art381_382LifecycleFacts) :
    (evalArt381And382ConsignorIssuanceAmendmentAndRefusal f).tacitApprovalAppliesArt381_2 = .no := by
  unfold evalArt381And382ConsignorIssuanceAmendmentAndRefusal
  dsimp only
  repeat (first | rfl | split)

/-- **Universal Theorem (`Art. 384`)**: Registered consignor authorizations are NEVER transferable. -/
theorem art384_authorization_never_transferable (f : Art384TransferFacts) :
    (evalArt384ConsignorNonTransferability f).authorizationTransferableArt384 = .no ∧
    (evalArt384ConsignorNonTransferability f).issuedExclusivelyToNamedConsignorArt384 = .yes := by
  cases f with
  | mk s => cases s <;> simp [evalArt384ConsignorNonTransferability]

/-- **Universal Theorem (`Art. 385(5)`)**: Challenging a registered consignor revocation decision
    NEVER suspends its legal effects during administrative appeal resolution. -/
theorem art385_5_appeal_never_suspends_revocation (f : Art385RevocationFacts) :
    let r := evalArt385ConsignorRevocationAndAppeals f
    r.appealSuspendsEffectsArt385_5 =
      if r.status == .revocationEstablished then .no else .notApplicable := by
  unfold evalArt385ConsignorRevocationAndAppeals servedDecision beforeDecision
  dsimp only
  repeat (first | rfl | split)

/-- **Boundary Proofs (`Art. 381(4)`, `Art. 383(2)-(3)`, `Art. 385(1)(b),(2),(3)`)**:
    - Warehousekeeper-consignor validity starts on issuance day (`Art. 381(4)` sentence 2);
      non-warehousekeeper validity starts 1st of next month after approved guarantee proof.
    - Feb 2026 monthly delivery summary due 15 Mar (Sunday) rolls to Mon 16 Mar 2026 via CPF Art. 75
      and is excluded from `Art. 385(1)(a)` revocation.
    - `Art. 385(1)(b)` triggers at 31 days overdue (not 30); SPV & door-posting channels are valid. -/
theorem art378_385_statutory_boundaries :
    let whIss := evalArt381And382ConsignorIssuanceAmendmentAndRefusal {
      operationKind := .initialIssuanceArt381_1_4
      completeDossierSubmittedDay := some (ymd 2026 5 1)
      authorizationIssuedDay := some (ymd 2026 6 18)
      allMandatoryArt381_3ElementsIncluded := some true
      applicantIsAlsoAuthorizedWarehousekeeperArt381_4 := some true
      guaranteeProofSubmittedDayArt381_4 := none
      guaranteeInApprovedAmountAndFormArt381_4 := none
      priorNoticeAndReasonsGivenBeforeExOfficioAmendment := none
      materialErrorCorrectedWithOriginalStartHg50_3 := none
      amendmentRequestCompliantWithHg50_4 := none
      refusalCommunicatedInWritingWithReasons := none
    }
    let stdIss := evalArt381And382ConsignorIssuanceAmendmentAndRefusal {
      operationKind := .initialIssuanceArt381_1_4
      completeDossierSubmittedDay := some (ymd 2026 5 1)
      authorizationIssuedDay := some (ymd 2026 6 18)
      allMandatoryArt381_3ElementsIncluded := some true
      applicantIsAlsoAuthorizedWarehousekeeperArt381_4 := some false
      guaranteeProofSubmittedDayArt381_4 := some (ymd 2026 6 20)
      guaranteeInApprovedAmountAndFormArt381_4 := some true
      priorNoticeAndReasonsGivenBeforeExOfficioAmendment := none
      materialErrorCorrectedWithOriginalStartHg50_3 := none
      amendmentRequestCompliantWithHg50_4 := none
      refusalCommunicatedInWritingWithReasons := none
    }
    let febRep := evalArt383ConsignorObligationsAndReporting {
      checkKind := .monthlyDeliveryReportArt383_3
      guaranteePostedBeforeDispatchArt383_1 := none
      warehousekeeperOwnImportToOwnWarehouseHg8_19 := none
      plannedReleaseForFreeCirculationDay := none
      tradeRegisterChangeRegisteredDay := none
      amendmentRequestSubmittedDay := none
      tradeRegisterCertificateAttachedHg50_4_b := none
      holderAndAdministratorCriminalRecordsAttachedHg50_4_b := none
      reportingYear := some 2026
      reportingMonth := some 2
      reportSubmittedDay := some (ymd 2026 3 16)
    }
    let rev31 := evalArt385ConsignorRevocationAndAppeals {
      breachedArt383_1Or383_2Art385_1_a := some false
      anafArrearsOverdueDaysArt385_1_b := some 31
      naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385_1_cd := some false
      voluntarySurrenderRequestedArt385_1_e := some false
      surrenderNoticeSubmittedDay := none
      intendedSurrenderEffectiveDay := none
      communicationChannel := some .anafSpvElectronicPlatformArt385_3
      communicationOrDoorPostingDay := some (ymd 2026 7 1)
      administrativeAppealFiled := some true
    }
    whIss.status = .compliantOrValid ∧
    whIss.validityStartDayArt381_4 = .determined (ymd 2026 6 18) ∧
    stdIss.status = .compliantOrValid ∧
    stdIss.issuanceDeadline60DaysArt381_1 = .determined (ymd 2026 7 1) ∧
    stdIss.validityStartDayArt381_4 = .determined (ymd 2026 7 1) ∧
    febRep.status = .compliant ∧
    febRep.statutoryDeadline = .determined (ymd 2026 3 16) ∧
    febRep.breachExcludedFromArt385_1_aRevocation = .yes ∧
    rev31.status = .revocationEstablished ∧
    rev31.communicationChannelValidArt385_3 = .yes ∧
    rev31.effectiveFromDayArt385_3 = .determined (ymd 2026 7 1) := by
  decide +kernel

theorem art378_385_missing_facts_checks :
    let repMissing := evalArt383ConsignorObligationsAndReporting {
      checkKind := .monthlyDeliveryReportArt383_3
      guaranteePostedBeforeDispatchArt383_1 := none
      warehousekeeperOwnImportToOwnWarehouseHg8_19 := none
      plannedReleaseForFreeCirculationDay := none
      tradeRegisterChangeRegisteredDay := none
      amendmentRequestSubmittedDay := none
      tradeRegisterCertificateAttachedHg50_4_b := none
      holderAndAdministratorCriminalRecordsAttachedHg50_4_b := none
      reportingYear := some 2026
      reportingMonth := some 2
      reportSubmittedDay := none
    }
    let revMissing := evalArt385ConsignorRevocationAndAppeals {
      breachedArt383_1Or383_2Art385_1_a := some true
      anafArrearsOverdueDaysArt385_1_b := none
      naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385_1_cd := none
      voluntarySurrenderRequestedArt385_1_e := none
      surrenderNoticeSubmittedDay := none
      intendedSurrenderEffectiveDay := none
      communicationChannel := some .anafSpvElectronicPlatformArt385_3
      communicationOrDoorPostingDay := none
      administrativeAppealFiled := none
    }
    repMissing.missingFacts = [.inputFact "f_report_submitted_date" []] ∧
    revMissing.missingFacts = [.inputFact "f_communication_or_door_posting_date" []] := by
  decide +kernel

end RoFiscal.Articles.Art378_385
