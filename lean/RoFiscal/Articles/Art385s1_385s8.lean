-- ABOUTME: Implements Fiscal Code Arts. 385^1-385^8 (Titlul VIII Section 11^1: registered exporter general rules, application, registration conditions, certificate issuance/validity/amendments, refusals, obligations/reporting, non-transferability, and revocation).
-- ABOUTME: Pins all 22 active statutory leaves against RoFiscal.Generated.CF.T09.tree with CPF Art. 75 holiday-adjusted deadlines (2025-2032 guard), pending-vs-inapplicable outcomes, and universal kernel-checked Lean proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art385s1_385s8

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (cpcFreeDaysDeadlineVerdict evalNextWorkingDayVerdict)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 22 active leaves of Fiscal Code Arts. 385^1 (2), 385^2 (2), 385^3 (1), 385^4 (7), 385^5 (2),
385^6 (2), 385^7 (1), and 385^8 (5) from the 10 Dec 2026 snapshot pinned and kernel-verified against
`RoFiscal.Generated.CF.T09.tree`.
-/

private def art385s1_385s8Cites : List Cite := [
  -- Art. 385^1 (2 active leaves)
  { art := 38501, para := 100, textSha := 0xcc217184c3f41ce9f53a39e2e31f062b82721c6c7eda3f5b49f50187fa7ff2d7 }, -- Art. 385^1(1)
  { art := 38501, para := 200, textSha := 0x454864f57d32d739967ab254b2adf9824fa588069ab186009f59174c0328264c }, -- Art. 385^1(2)
  -- Art. 385^2 (2 active leaves)
  { art := 38502, para := 100, textSha := 0x7ccd8799e46e2065d5aafd5fb2ececffa33b100372f88d678ced9ad2646e1340 }, -- Art. 385^2(1)
  { art := 38502, para := 200, textSha := 0x7f8331e3e30e92a7e41c72a615a4a320667bfeb48b74a1c99e53f0e798e50ca3 }, -- Art. 385^2(2)
  -- Art. 385^3 (single-paragraph article)
  { art := 38503, para := 0,   textSha := 0x8265468e0515f86740b20526cbfcf29a203bd66759a235af3906336e15818332 }, -- Art. 385^3
  -- Art. 385^4 (7 active leaves)
  { art := 38504, para := 100, textSha := 0x33d1da4e91b2b3498a6b972e82cdb49e37ae2624dcbeb4eef964c8561b57a6e5 }, -- Art. 385^4(1)
  { art := 38504, para := 200, textSha := 0xe2d6942cc38e7f33ebf90f13201b4a9d26cfed4798e8e3e2ac1b97d790107e61 }, -- Art. 385^4(2)
  { art := 38504, para := 300, textSha := 0x7030e20da6fadf763e7e9fe8282eeca79e8ea9369ff8c54b99039b1f72476010 }, -- Art. 385^4(3)
  { art := 38504, para := 400, textSha := 0xf6d96aef674c1d3f976656afa7061d2388cb698507c254ed828f0325a278ab43 }, -- Art. 385^4(4)
  { art := 38504, para := 500, textSha := 0x1d9843a642ba65557d57222e1c8cc5ee717f1c27f2e1e8a61b8598add4af9b5c }, -- Art. 385^4(5)
  { art := 38504, para := 600, textSha := 0xcee03eeb4bfc0e542dddca3ee87cafb0d744ef1e1fbee80b8c5283908ec8a3ab }, -- Art. 385^4(6)
  { art := 38504, para := 700, textSha := 0x45a65f8a07e709be50d78d377b8775b2dc329b414dc26efb53e578127da9eb91 }, -- Art. 385^4(7)
  -- Art. 385^5 (2 active leaves)
  { art := 38505, para := 100, textSha := 0x8153c02655285c0a9a2aaab7aedd3f17e1af5b777157b97895ccb892ad95eaf0 }, -- Art. 385^5(1)
  { art := 38505, para := 200, textSha := 0x996083384d7746272de7d1d96e293881cc446aa28b637cd5ffd5139e60e54469 }, -- Art. 385^5(2)
  -- Art. 385^6 (2 active leaves)
  { art := 38506, para := 100, textSha := 0xf6e2a7e6d81f76a73b3c869c817e629c8088bbd37949cfc93734485126498914 }, -- Art. 385^6(1)
  { art := 38506, para := 200, textSha := 0xf310996472c1ae1f508149c8c51ab051a8b8f2f3c256c6783ca54bb66b1679ec }, -- Art. 385^6(2)
  -- Art. 385^7 (single-paragraph article)
  { art := 38507, para := 0,   textSha := 0x3ff0a02bce51c14abfa9a85690a3e452985cfa3e1ffe3493c1ee91e0989fde80 }, -- Art. 385^7
  -- Art. 385^8 (5 active leaves)
  { art := 38508, para := 100, textSha := 0x00899cdfc11fdd242bbb4a4f685be48e378ff8f89e859cb65a54c7248f20fb10 }, -- Art. 385^8(1)
  { art := 38508, para := 200, textSha := 0x67f912d6fef362e7551840cd81ceccfce7aceb59425297314636c496db29553b }, -- Art. 385^8(2)
  { art := 38508, para := 300, textSha := 0x8883e268fbd07e3dcb472aced2e50db18cfbee8b64442f3584ec01d8f5f1beea }, -- Art. 385^8(3)
  { art := 38508, para := 400, textSha := 0x1c8a5b16ae9794d584c138e8cc164c1c9343b7505886b20711c0cfde53c9a1e1 }, -- Art. 385^8(4)
  { art := 38508, para := 500, textSha := 0xde64789be6107886ffef7509fac6bb418a5b9fd1615406e33b3ea3d028f539b2 }  -- Art. 385^8(5)
]

theorem art385s1_385s8_cites_count : art385s1_385s8Cites.length = 22 := by
  decide +kernel

theorem art385s1_385s8_cites_fresh :
    art385s1_385s8Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art385s1_385s8_cites_catch_mutation :
    art385s1_385s8Cites.all (fun c =>
      !RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Shared Outcomes (Separating Pending Evidence from Inapplicable) & Calendar Helpers
-/

/-- Four-state boolean outcome separating unresolved missing facts (`pendingEvidence`) from
    genuinely inapplicable conditions (`notApplicable`). -/
inductive Art385s1BoolStatus where
  | yes
  | no
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact calendar date outcome separating determined dates from pending evidence and inapplicable rows. -/
inductive Art385s1DateStatus where
  | determined (day : Day)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

private def toBoolOut : Option Bool → Art385s1BoolStatus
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

private def add12Months (d : Day) : Day :=
  let (y, m, dom) := Core.dayToYmd d
  let ny := y + 1
  let maxDom := daysInMonth ny m
  let clampedDom := if dom > maxDom then maxDom else dom
  ymd ny m clampedDom

private def dayOfFollowingMonth (year : Int) (month : Nat) (dom : Nat) : Day :=
  if month == 12 then ymd (year + 1) 1 dom
  else ymd year (month + 1) dom

private def unwrapVerdictDay : Verdict Day → Option Day
  | .value d => some d
  | _ => none

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

/-!
## 3. Registered Exporter Scope, Warehousekeeper Exemption & Application (`Art. 385^1(1)-(2), 385^2(1)-(2)` + `Art. 435(3), HG pct. 52^1`)
-/

inductive Art385s1ExportProductCategory where
  | art435_3EnergyProductsPetrolDieselKeroseneLpgFuelOilBiofuels
  | otherEnergyOrExcisableProductsOutsideArt435_3
deriving DecidableEq, Repr

inductive Art385s1ScopeStatus where
  | activityPermittedCompliant
  | exemptAsAuthorizedWarehousekeeperArt385s1_2
  | registrationNotRequiredOutsideScope
  | unauthorizedOrMissingFormArt385s2
  | needsEvidence
deriving DecidableEq, Repr

structure Art385s1_385s2Facts where
  productCategory : Art385s1ExportProductCategory
  intendsToExport : Option Bool
  holdsAuthorizedWarehousekeeperStatusArt385s1_2 : Option Bool
  holdsValidExporterCertificateArt385s2_1 : Option Bool
  applicationFiledInHgAnnex18s1FormArt385s2_2 : Option Bool
deriving DecidableEq, Repr

structure Art385s1_385s2Result where
  status : Art385s1ScopeStatus
  registrationRequiredArt385s1 : Art385s1BoolStatus
  exemptAsAuthorizedWarehousekeeperArt385s1_2 : Art385s1BoolStatus
  validCertificateRequiredForActivityArt385s2_1 : Art385s1BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 385^1(1)-(2)`, `Art. 385^2(1)-(2)`, `Art. 435(3)`, and `HG pct. 52^1`:
    - `Art. 385^1(1)` + `Art. 435(3)`: any natural or legal person intending to export energy products
      listed in `Art. 435(3)` (petrol, diesel, kerosene, LPG, heavy fuel oil, biofuels) must register
      as a registered exporter with the territorial customs authority.
    - `Art. 385^1(2)`: economic operators holding authorized warehousekeeper status (`antrepozitari
      autorizati`) are unconditionally exempt from `Art. 385^1(1)` registration.
    - `Art. 385^2(1)-(2)` + `HG pct. 52^1`: operating as a registered exporter in Romania requires a
      valid registered exporter certificate (`atestat`) issued following an application filed in the
      prescribed `HG Annex 18^1` form. -/
def evalArt385s1_385s2ExporterScopeAndActivity (f : Art385s1_385s2Facts) : Art385s1_385s2Result :=
  let res : Art385s1_385s2Result :=
    match f.productCategory with
    | .otherEnergyOrExcisableProductsOutsideArt435_3 =>
        { status := .registrationNotRequiredOutsideScope
          registrationRequiredArt385s1 := .no
          exemptAsAuthorizedWarehousekeeperArt385s1_2 := .notApplicable
          validCertificateRequiredForActivityArt385s2_1 := .no
          missingFacts := [] }
    | .art435_3EnergyProductsPetrolDieselKeroseneLpgFuelOilBiofuels =>
        if f.intendsToExport == some false then
          { status := .registrationNotRequiredOutsideScope
            registrationRequiredArt385s1 := .no
            exemptAsAuthorizedWarehousekeeperArt385s1_2 := .notApplicable
            validCertificateRequiredForActivityArt385s2_1 := .no
            missingFacts := [] }
        else if f.holdsAuthorizedWarehousekeeperStatusArt385s1_2 == some true then
          { status := .exemptAsAuthorizedWarehousekeeperArt385s1_2
            registrationRequiredArt385s1 := .no
            exemptAsAuthorizedWarehousekeeperArt385s1_2 := .yes
            validCertificateRequiredForActivityArt385s2_1 := .no
            missingFacts := [] }
        else if f.intendsToExport == some true && f.holdsAuthorizedWarehousekeeperStatusArt385s1_2 == some false then
          let certAndForm := optAnd f.holdsValidExporterCertificateArt385s2_1 f.applicationFiledInHgAnnex18s1FormArt385s2_2
          let st : Art385s1ScopeStatus :=
            match certAndForm with
            | some true => .activityPermittedCompliant
            | some false => .unauthorizedOrMissingFormArt385s2
            | none => .needsEvidence
          { status := st
            registrationRequiredArt385s1 := .yes
            exemptAsAuthorizedWarehousekeeperArt385s1_2 := .no
            validCertificateRequiredForActivityArt385s2_1 := .yes
            missingFacts := [] }
        else
          { status := .needsEvidence
            registrationRequiredArt385s1 := .pendingEvidence
            exemptAsAuthorizedWarehousekeeperArt385s1_2 := toBoolOut f.holdsAuthorizedWarehousekeeperStatusArt385s1_2
            validCertificateRequiredForActivityArt385s2_1 := .pendingEvidence
            missingFacts := [] }
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        if f.intendsToExport.isNone || f.holdsAuthorizedWarehousekeeperStatusArt385s1_2.isNone then
          missingIfNone (.inputFact "f_intends_to_export" []) f.intendsToExport ++
          missingIfNone (.inputFact "f_holds_authorized_warehousekeeper_status_art385s1_2" []) f.holdsAuthorizedWarehousekeeperStatusArt385s1_2
        else
          missingIfNone (.inputFact "f_holds_valid_exporter_certificate_art385s2_1" []) f.holdsValidExporterCertificateArt385s2_1 ++
          missingIfNone (.inputFact "f_application_filed_in_hg_annex18s1_form_art385s2_2" []) f.applicationFiledInHgAnnex18s1FormArt385s2_2
      else [] }

/-!
## 4. Substantive Registration Conditions (`Art. 385^3(a)-(d)` + `HG pct. 52^2`)
-/

inductive Art385s3ApplicantLegalForm where
  | naturalPersonArt385s3_b
  | legalPersonArt385s3_c
deriving DecidableEq, Repr

inductive Art385s3ConditionsStatus where
  | eligibleForRegistration
  | disqualifiedByArt385s3Condition
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art385s3ConditionsFacts where
  applicantLegalForm : Art385s3ApplicantLegalForm
  hgAnnex18s1DocumentsSubmittedArt385s3_a : Option Bool
  naturalPersonIncapacitatedArt385s3_b : Option Bool
  naturalPersonArt364_1_dConvictionOrDeferredSentence : Option Bool
  -- For a legal person the evidence must cover the entity and every administrator.
  applicantOrAdminsIncapacitatedArt385s3_bc : Option Bool
  applicantOrAdminsArt364_1_dConvictionOrDeferredSentence : Option Bool
  anafTaxArrearsLeiArt385s3_d : Option Rat
deriving DecidableEq, Repr

structure Art385s3ConditionsResult where
  status : Art385s3ConditionsStatus
  criminalAndCapacityGatePassedArt385s3_bc : Art385s1BoolStatus
  zeroAnafArrearsGatePassedArt385s3_d : Art385s1BoolStatus
  registrationEligibleArt385s3 : Art385s1BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 385^3(a)-(d)` and `HG pct. 52^2`:
    - The applicable conditions are cumulative: `(a)` HG Annex `18^1` documents presented, `(b)/(c)` legal
      capacity and clean final-conviction / deferred-sentence record for `Art. 364(1)(d)` offences
      (natural person, or legal person AND all administrators), and `(d)` zero ANAF-administered
      consolidated state budget arrears (`anafTaxArrearsLeiArt385s3_d == 0`). -/
def evalArt385s3ExporterRegistrationConditions (f : Art385s3ConditionsFacts) : Art385s3ConditionsResult :=
  let res : Art385s3ConditionsResult :=
    let badArrears : Bool :=
      match f.anafTaxArrearsLeiArt385s3_d with | some a => decide (a < 0) | none => false
    if badArrears then
      { status := .invalidInput
        criminalAndCapacityGatePassedArt385s3_bc := .notApplicable
        zeroAnafArrearsGatePassedArt385s3_d := .notApplicable
        registrationEligibleArt385s3 := .notApplicable
        missingFacts := [] }
    else
      let disqualifyingRecord :=
        match f.applicantLegalForm with
        | .naturalPersonArt385s3_b =>
            optOr f.naturalPersonIncapacitatedArt385s3_b
              f.naturalPersonArt364_1_dConvictionOrDeferredSentence
        | .legalPersonArt385s3_c =>
            optOr f.applicantOrAdminsIncapacitatedArt385s3_bc
              f.applicantOrAdminsArt364_1_dConvictionOrDeferredSentence
      let crimCapOk := disqualifyingRecord.map (!·)
      let arrearsOk := f.anafTaxArrearsLeiArt385s3_d.map (fun a => decide (a == 0))
      let allOk := optAnd f.hgAnnex18s1DocumentsSubmittedArt385s3_a (optAnd crimCapOk arrearsOk)
      let st : Art385s3ConditionsStatus :=
        match allOk with
        | some true => .eligibleForRegistration
        | some false => .disqualifiedByArt385s3Condition
        | none => .needsEvidence
      { status := st
        criminalAndCapacityGatePassedArt385s3_bc := toBoolOut crimCapOk
        zeroAnafArrearsGatePassedArt385s3_d := toBoolOut arrearsOk
        registrationEligibleArt385s3 := toBoolOut allOk
        missingFacts := [] }
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        let record :=
          match f.applicantLegalForm with
          | .naturalPersonArt385s3_b =>
              missingIfNone (.inputFact "f_natural_person_incapacitated_art385s3_b" []) f.naturalPersonIncapacitatedArt385s3_b ++
              missingIfNone (.inputFact "f_natural_person_art364_1_d_conviction_or_deferred_sentence" []) f.naturalPersonArt364_1_dConvictionOrDeferredSentence
          | .legalPersonArt385s3_c =>
              missingIfNone (.inputFact "f_applicant_or_admins_incapacitated_art385s3_bc" []) f.applicantOrAdminsIncapacitatedArt385s3_bc ++
              missingIfNone (.inputFact "f_applicant_or_admins_art364_1_d_conviction_or_deferred_sentence" []) f.applicantOrAdminsArt364_1_dConvictionOrDeferredSentence
        missingIfNone (.inputFact "f_hg_annex18s1_documents_submitted_art385s3_a" []) f.hgAnnex18s1DocumentsSubmittedArt385s3_a ++
        record ++
        missingIfNone (.inputFact "f_anaf_tax_arrears_lei_art385s3_d_lei" []) f.anafTaxArrearsLeiArt385s3_d
      else [] }

/-!
## 5. Certificate Issuance, 12-Month Validity, Amendments & Refusal (`Art. 385^4(1)-(7), 385^5(1)-(2)` + `HG pct. 52^3, 52^4`)
-/

inductive Art385s4_385s5OperationKind where
  | initialIssuanceArt385s4_1_4
  | exOfficioAmendmentArt385s4_5_6
  | amendmentOnRequestArt385s4_5_7
  | registrationRefusalAndAppealArt385s5_1_2
deriving DecidableEq, Repr

inductive Art385s5AppealForum where
  | mfCentralAppealsStructureAdminLitigationArt385s5_2
  | notApplicable
deriving DecidableEq, Repr

inductive Art385s4_385s5Status where
  | compliantOrValid
  | proceduralOrDeadlineBreach
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art385s4_385s5LifecycleFacts where
  operationKind : Art385s4_385s5OperationKind
  -- Art. 385^4(1)-(4)
  completeDossierSubmittedDay : Option Day
  certificateIssuedDay : Option Day
  allMandatoryArt385s4_3ElementsIncluded : Option Bool
  -- Art. 385^4(6)-(7) amendments
  materialErrorFoundHg52s3_3 : Option Bool
  originalValidityStartDay : Option Day
  priorNoticeAndReasonsGivenBeforeExOfficioAmendment : Option Bool
  amendmentRequestCompliantWithHg52s3_4 : Option Bool
  -- Art. 385^5(1)-(2) refusal
  refusalCommunicatedInWritingWithReasons : Option Bool
deriving DecidableEq, Repr

structure Art385s4_385s5LifecycleResult where
  status : Art385s4_385s5Status
  issuanceDeadline60DaysArt385s4_1 : Art385s1DateStatus
  validityStartDayArt385s4_4 : Art385s1DateStatus
  -- Exclusive boundary. The last valid day precedes this clamped anniversary by one day.
  validityExpiryDay12MonthsFromIssuanceArt385s4_4 : Art385s1DateStatus
  tacitApprovalAppliesArt385s4_2 : Art385s1BoolStatus
  refusalAppealForumArt385s5_2 : Art385s5AppealForum
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 385^4(1)-(7)`, `Art. 385^5(1)-(2)`, and `HG pct. 52^3, 52^4`:
    - `(1)-(3)`: 60 free days under CPF Art. 75 and CPC Art. 181 (2025–2032 holiday guard), absolute exclusion
      of tacit approval (`tacitApprovalAppliesArt385s4_2 = .no`), and mandatory `(3)(a)-(d)` elements.
    - `(4)`: certificate validity starts on the **1st of the month following issuance**
      (`firstOfNextMonth issDay`) and lasts **12 consecutive months from the date of issuance**
      (exclusive end `add12Months issDay`).
    - `(5)-(7)` + `HG pct. 52^3(3)-(5)`: ex officio correction of material errors requires prior
      notice and reasons and preserves the original start. A requested amendment starts on issue.
    - `Art. 385^5(1)-(2)`: written motivated refusal; appealable to MF central appeals structure
      under administrative litigation legislation. -/
def evalArt385s4_385s5ExporterIssuanceAmendmentAndRefusal (f : Art385s4_385s5LifecycleFacts) :
    Art385s4_385s5LifecycleResult :=
  let res : Art385s4_385s5LifecycleResult :=
    match f.operationKind with
    | .initialIssuanceArt385s4_1_4 =>
        match f.completeDossierSubmittedDay with
        | none =>
            { status := .needsEvidence
              issuanceDeadline60DaysArt385s4_1 := .pendingEvidence
              validityStartDayArt385s4_4 := .pendingEvidence
              validityExpiryDay12MonthsFromIssuanceArt385s4_4 := .pendingEvidence
              tacitApprovalAppliesArt385s4_2 := .no
              refusalAppealForumArt385s5_2 := .notApplicable
              missingFacts := [] }
        | some subDay =>
            match unwrapVerdictDay (cpcFreeDaysDeadlineVerdict subDay 60) with
            | none =>
                { status := .outsideHolidayCalendar2025_2032
                  issuanceDeadline60DaysArt385s4_1 := .notApplicable
                  validityStartDayArt385s4_4 := .notApplicable
                  validityExpiryDay12MonthsFromIssuanceArt385s4_4 := .notApplicable
                  tacitApprovalAppliesArt385s4_2 := .no
                  refusalAppealForumArt385s5_2 := .notApplicable
                  missingFacts := [] }
            | some due60 =>
                match f.certificateIssuedDay with
                | none =>
                    { status := .needsEvidence
                      issuanceDeadline60DaysArt385s4_1 := .determined due60
                      validityStartDayArt385s4_4 := .pendingEvidence
                      validityExpiryDay12MonthsFromIssuanceArt385s4_4 := .pendingEvidence
                      tacitApprovalAppliesArt385s4_2 := .no
                      refusalAppealForumArt385s5_2 := .notApplicable
                      missingFacts := [] }
                | some issDay =>
                    if issDay < subDay then
                      { status := .invalidInput
                        issuanceDeadline60DaysArt385s4_1 := .determined due60
                        validityStartDayArt385s4_4 := .notApplicable
                        validityExpiryDay12MonthsFromIssuanceArt385s4_4 := .notApplicable
                        tacitApprovalAppliesArt385s4_2 := .no
                        refusalAppealForumArt385s5_2 := .notApplicable
                        missingFacts := [] }
                    else
                      let timely := decide (issDay ≤ due60)
                      let overall := optAnd (some timely) f.allMandatoryArt385s4_3ElementsIncluded
                      let st : Art385s4_385s5Status :=
                        match overall with
                        | some true => .compliantOrValid
                        | some false => .proceduralOrDeadlineBreach
                        | none => .needsEvidence
                      { status := st
                        issuanceDeadline60DaysArt385s4_1 := .determined due60
                        validityStartDayArt385s4_4 := .determined (firstOfNextMonth issDay)
                        validityExpiryDay12MonthsFromIssuanceArt385s4_4 := .determined (add12Months issDay)
                        tacitApprovalAppliesArt385s4_2 := .no
                        refusalAppealForumArt385s5_2 := .notApplicable
                        missingFacts := [] }
    | .exOfficioAmendmentArt385s4_5_6 =>
        let st : Art385s4_385s5Status :=
          match optAnd f.materialErrorFoundHg52s3_3 f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment with
          | some true => if f.originalValidityStartDay.isSome then .compliantOrValid else .needsEvidence
          | some false => .proceduralOrDeadlineBreach
          | none => .needsEvidence
        { status := st
          issuanceDeadline60DaysArt385s4_1 := .notApplicable
          validityStartDayArt385s4_4 := match f.originalValidityStartDay with
            | some d => .determined d
            | none => .pendingEvidence
          validityExpiryDay12MonthsFromIssuanceArt385s4_4 := .notApplicable
          tacitApprovalAppliesArt385s4_2 := .no
          refusalAppealForumArt385s5_2 := .notApplicable
          missingFacts := [] }
    | .amendmentOnRequestArt385s4_5_7 =>
        let st : Art385s4_385s5Status :=
          match f.amendmentRequestCompliantWithHg52s3_4 with
          | some true => if f.certificateIssuedDay.isSome then .compliantOrValid else .needsEvidence
          | some false => .proceduralOrDeadlineBreach
          | none => .needsEvidence
        { status := st
          issuanceDeadline60DaysArt385s4_1 := .notApplicable
          validityStartDayArt385s4_4 := match f.certificateIssuedDay with
            | some d => .determined d
            | none => .pendingEvidence
          validityExpiryDay12MonthsFromIssuanceArt385s4_4 := .notApplicable
          tacitApprovalAppliesArt385s4_2 := .no
          refusalAppealForumArt385s5_2 := .notApplicable
          missingFacts := [] }
    | .registrationRefusalAndAppealArt385s5_1_2 =>
        let st : Art385s4_385s5Status :=
          match f.refusalCommunicatedInWritingWithReasons with
          | some true => .compliantOrValid
          | some false => .proceduralOrDeadlineBreach
          | none => .needsEvidence
        { status := st
          issuanceDeadline60DaysArt385s4_1 := .notApplicable
          validityStartDayArt385s4_4 := .notApplicable
          validityExpiryDay12MonthsFromIssuanceArt385s4_4 := .notApplicable
          tacitApprovalAppliesArt385s4_2 := .no
          refusalAppealForumArt385s5_2 := .mfCentralAppealsStructureAdminLitigationArt385s5_2
          missingFacts := [] }
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        match f.operationKind with
        | .initialIssuanceArt385s4_1_4 =>
            missingIfNone (.inputFact "f_complete_dossier_submitted_date" []) f.completeDossierSubmittedDay ++
            missingIfNone (.inputFact "f_certificate_issued_date" []) f.certificateIssuedDay ++
            missingIfNone (.inputFact "f_all_mandatory_art385s4_3_elements_included" []) f.allMandatoryArt385s4_3ElementsIncluded
        | .exOfficioAmendmentArt385s4_5_6 =>
            missingIfNone (.inputFact "f_material_error_found_hg52s3_3" []) f.materialErrorFoundHg52s3_3 ++
            missingIfNone (.inputFact "f_prior_notice_and_reasons_given_before_ex_officio_amendment" []) f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment ++
            missingIfNone (.inputFact "f_original_validity_start_date" []) f.originalValidityStartDay
        | .amendmentOnRequestArt385s4_5_7 =>
            missingIfNone (.inputFact "f_amendment_request_compliant_with_hg52s3_4" []) f.amendmentRequestCompliantWithHg52s3_4 ++
            missingIfNone (.inputFact "f_certificate_issued_date" []) f.certificateIssuedDay
        | .registrationRefusalAndAppealArt385s5_1_2 =>
            missingIfNone (.inputFact "f_refusal_communicated_in_writing_with_reasons" []) f.refusalCommunicatedInWritingWithReasons
      else [] }

/-!
## 6. Registered Exporter Obligations, Change Applications & Monthly Reporting (`Art. 385^6(1)-(2)` + `HG pct. 52^3(4), 52^5`)
-/

inductive Art385s6CheckKind where
  | identificationChangeNoticeHg52s3_4_a
  | productTypeChangeAdvanceNoticeHg52s3_4_b
  | monthlyExportReportArt385s6_2
deriving DecidableEq, Repr

inductive Art385s6ObligationStatus where
  | compliant
  | nonCompliant
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art385s6ObligationFacts where
  checkKind : Art385s6CheckKind
  -- Art. 385^6(1) + HG pct. 52^3(4)(a)-(b)
  changeRegisteredDay : Option Day
  plannedExportDay : Option Day
  amendmentRequestSubmittedDay : Option Day
  criminalRecordCertificatesAttachedHg52s3_4_a : Option Bool
  productListWithCnAndExciseCodesAttachedHg52s3_4_b : Option Bool
  -- Art. 385^6(2) + HG pct. 52^5(2)
  reportingYear : Option Nat
  reportingMonth : Option Nat
  reportSubmittedDay : Option Day
deriving DecidableEq, Repr

structure Art385s6ObligationResult where
  status : Art385s6ObligationStatus
  statutoryDeadline : Art385s1DateStatus
  submissionTimely : Art385s1BoolStatus
  breachCanTriggerArt385s8_1_aRevocation : Art385s1BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 385^6(1)-(2)` and `HG pct. 52^3(4)(a)-(b), 52^5(1)-(2)`:
    - `(1)` + `HG pct. 52^3(4)(a)`: identification data changes require an amendment application within
      **15 free days** of change registration (CPF Art. 75 and CPC Art. 181) accompanied by criminal
      record certificates of the holder and administrators.
    - `(1)` + `HG pct. 52^3(4)(b)`: excisable product type changes require an amendment application at
      least **15 calendar days BEFORE** exporting the new products (`plannedExportDay - 15`) accompanied
      by the product list with CN and excise nomenclature codes.
    - `(2)` + `HG pct. 52^5(2)`: monthly centralized export report (`Anexa nr. 19^1`, paper format to
      territorial customs of registered office) due by the **15th inclusive of the following month**
      (CPF Art. 75 adjusted within 2025–2032).
    - Unlike Arts. 369/377/385, `Art. 385^8(1)(a)` covers **every** obligation in `Art. 385^6`
      (both `(1)` and `(2)`), so `breachCanTriggerArt385s8_1_aRevocation = .yes` across all checks. -/
def evalArt385s6ExporterObligationsAndReporting (f : Art385s6ObligationFacts) : Art385s6ObligationResult :=
  let res : Art385s6ObligationResult :=
    match f.checkKind with
    | .identificationChangeNoticeHg52s3_4_a =>
        match f.changeRegisteredDay with
        | none =>
            { status := .needsEvidence
              statutoryDeadline := .pendingEvidence
              submissionTimely := .pendingEvidence
              breachCanTriggerArt385s8_1_aRevocation := .yes
              missingFacts := [] }
        | some regDay =>
            match unwrapVerdictDay (cpcFreeDaysDeadlineVerdict regDay 15) with
            | none =>
                { status := .outsideHolidayCalendar2025_2032
                  statutoryDeadline := .notApplicable
                  submissionTimely := .notApplicable
                  breachCanTriggerArt385s8_1_aRevocation := .yes
                  missingFacts := [] }
            | some due =>
                match f.amendmentRequestSubmittedDay with
                | none =>
                    { status := .needsEvidence
                      statutoryDeadline := .determined due
                      submissionTimely := .pendingEvidence
                      breachCanTriggerArt385s8_1_aRevocation := .yes
                      missingFacts := [] }
                | some sub =>
                    if sub < regDay then
                      { status := .invalidInput
                        statutoryDeadline := .determined due
                        submissionTimely := .notApplicable
                        breachCanTriggerArt385s8_1_aRevocation := .yes
                        missingFacts := [] }
                    else
                      let timely := decide (sub ≤ due)
                      let overall := optAnd (some timely) f.criminalRecordCertificatesAttachedHg52s3_4_a
                      let st : Art385s6ObligationStatus :=
                        match overall with
                        | some true => .compliant
                        | some false => .nonCompliant
                        | none => .needsEvidence
                      { status := st
                        statutoryDeadline := .determined due
                        submissionTimely := if timely then .yes else .no
                        breachCanTriggerArt385s8_1_aRevocation := .yes
                        missingFacts := [] }
    | .productTypeChangeAdvanceNoticeHg52s3_4_b =>
        match f.plannedExportDay with
        | none =>
            { status := .needsEvidence
              statutoryDeadline := .pendingEvidence
              submissionTimely := .pendingEvidence
              breachCanTriggerArt385s8_1_aRevocation := .yes
              missingFacts := [] }
        | some expDay =>
            let latest := expDay - 15
            match f.amendmentRequestSubmittedDay with
            | none =>
                { status := .needsEvidence
                  statutoryDeadline := .determined latest
                  submissionTimely := .pendingEvidence
                  breachCanTriggerArt385s8_1_aRevocation := .yes
                  missingFacts := [] }
            | some sub =>
                let timely := decide (sub + 15 ≤ expDay)
                let overall := optAnd (some timely) f.productListWithCnAndExciseCodesAttachedHg52s3_4_b
                let st : Art385s6ObligationStatus :=
                  match overall with
                  | some true => .compliant
                  | some false => .nonCompliant
                  | none => .needsEvidence
                { status := st
                  statutoryDeadline := .determined latest
                  submissionTimely := if timely then .yes else .no
                  breachCanTriggerArt385s8_1_aRevocation := .yes
                  missingFacts := [] }
    | .monthlyExportReportArt385s6_2 =>
        match f.reportingYear, f.reportingMonth with
        | some yr, some mo =>
            if mo < 1 || mo > 12 then
              { status := .invalidInput
                statutoryDeadline := .notApplicable
                submissionTimely := .notApplicable
                breachCanTriggerArt385s8_1_aRevocation := .yes
                missingFacts := [] }
            else
              let rawDue := dayOfFollowingMonth (yr : Int) mo 15
              match unwrapVerdictDay (evalNextWorkingDayVerdict rawDue) with
              | none =>
                  { status := .outsideHolidayCalendar2025_2032
                    statutoryDeadline := .notApplicable
                    submissionTimely := .notApplicable
                    breachCanTriggerArt385s8_1_aRevocation := .yes
                    missingFacts := [] }
              | some due =>
                  match f.reportSubmittedDay with
                  | none =>
                      { status := .needsEvidence
                        statutoryDeadline := .determined due
                        submissionTimely := .pendingEvidence
                        breachCanTriggerArt385s8_1_aRevocation := .yes
                        missingFacts := [] }
                  | some sub =>
                      if sub < dayOfFollowingMonth (yr : Int) mo 1 then
                        { status := .invalidInput
                          statutoryDeadline := .determined due
                          submissionTimely := .notApplicable
                          breachCanTriggerArt385s8_1_aRevocation := .yes
                          missingFacts := [] }
                      else
                        let ok := decide (sub ≤ due)
                        { status := if ok then .compliant else .nonCompliant
                          statutoryDeadline := .determined due
                          submissionTimely := if ok then .yes else .no
                          breachCanTriggerArt385s8_1_aRevocation := .yes
                          missingFacts := [] }
        | _, _ =>
            { status := .needsEvidence
              statutoryDeadline := .pendingEvidence
              submissionTimely := .pendingEvidence
              breachCanTriggerArt385s8_1_aRevocation := .yes
              missingFacts := [] }
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        match f.checkKind with
        | .identificationChangeNoticeHg52s3_4_a =>
            missingIfNone (.inputFact "f_change_registered_date" []) f.changeRegisteredDay ++
            missingIfNone (.inputFact "f_amendment_request_submitted_date" []) f.amendmentRequestSubmittedDay ++
            missingIfNone (.inputFact "f_criminal_record_certificates_attached_hg52s3_4_a" []) f.criminalRecordCertificatesAttachedHg52s3_4_a
        | .productTypeChangeAdvanceNoticeHg52s3_4_b =>
            missingIfNone (.inputFact "f_planned_export_date" []) f.plannedExportDay ++
            missingIfNone (.inputFact "f_amendment_request_submitted_date" []) f.amendmentRequestSubmittedDay ++
            missingIfNone (.inputFact "f_product_list_with_cn_and_excise_codes_attached_hg52s3_4_b" []) f.productListWithCnAndExciseCodesAttachedHg52s3_4_b
        | .monthlyExportReportArt385s6_2 =>
            missingIfNone (.inputFact "f_reporting_year" []) f.reportingYear ++
            missingIfNone (.inputFact "f_reporting_month" []) f.reportingMonth ++
            missingIfNone (.inputFact "f_report_submitted_date" []) f.reportSubmittedDay
      else [] }

/-!
## 7. Non-Transferability of Registered Exporter Certificate (`Art. 385^7`)
-/

inductive Art385s7TransferScenario where
  | attemptedTransferToAnotherPersonArt385s7
  | unchangedNamedExporterOperating
deriving DecidableEq, Repr

inductive Art385s7TransferStatus where
  | certificateRemainsWithNamedHolder
  | transferProhibitedArt385s7
deriving DecidableEq, Repr

structure Art385s7TransferFacts where
  scenario : Art385s7TransferScenario
deriving DecidableEq, Repr

structure Art385s7TransferResult where
  status : Art385s7TransferStatus
  issuedExclusivelyToNamedExporterArt385s7 : Art385s1BoolStatus
  certificateTransferableArt385s7 : Art385s1BoolStatus
deriving DecidableEq, Repr

/-- Evaluates `Art. 385^7`: registered exporter certificates are issued exclusively to the named
    registered exporter and are strictly non-transferable. -/
def evalArt385s7ExporterNonTransferability (f : Art385s7TransferFacts) : Art385s7TransferResult :=
  match f.scenario with
  | .unchangedNamedExporterOperating =>
      { status := .certificateRemainsWithNamedHolder
        issuedExclusivelyToNamedExporterArt385s7 := .yes
        certificateTransferableArt385s7 := .no }
  | .attemptedTransferToAnotherPersonArt385s7 =>
      { status := .transferProhibitedArt385s7
        issuedExclusivelyToNamedExporterArt385s7 := .yes
        certificateTransferableArt385s7 := .no }

/-!
## 8. Revocation, 60-Day Relinquishment Notice, SPV/Domicile Communication & Appeals (`Art. 385^8(1)-(5)`)
-/

inductive Art385s8CommunicationChannel where
  | anafSpvElectronicPlatformArt385s8_3
  | fiscalDomicileDeliveryCpf47_8_10
  | fiscalDomicileDoorNoticePostingCpf47_9
  | otherUnlistedChannel
deriving DecidableEq, Repr

inductive Art385s8RevocationMeasure where
  | noneEstablished
  | revocationArt385s8_1_a_d
  | voluntarySurrenderRevocationArt385s8_1_e_2
deriving DecidableEq, Repr

inductive Art385s8RevocationStatus where
  | revocationEstablished
  | surrenderNoticeNonCompliantArt385s8_2
  | invalidInput
  | invalidCommunicationArt385s8_3
  | noRevocationGround
  | needsEvidence
deriving DecidableEq, Repr

structure Art385s8RevocationFacts where
  -- Art. 385^8(1)(a)-(e)
  breachedArt385s6RequirementArt385s8_1_a : Option Bool
  anafArrearsOverdueDaysArt385s8_1_b : Option Nat
  naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385s8_1_cd : Option Bool
  voluntarySurrenderRequestedArt385s8_1_e : Option Bool
  -- Art. 385^8(2) 60-day advance surrender notice
  surrenderNoticeSubmittedDay : Option Day
  intendedSurrenderEffectiveDay : Option Day
  -- Art. 385^8(3) communication (SPV, fiscal domicile delivery, or door notice posting)
  communicationChannel : Option Art385s8CommunicationChannel
  communicationOrDoorPostingDay : Option Day
  -- Art. 385^8(4)-(5) appeal
  administrativeAppealFiled : Option Bool
deriving DecidableEq, Repr

structure Art385s8RevocationResult where
  status : Art385s8RevocationStatus
  applicableMeasure : Art385s8RevocationMeasure
  surrenderNoticeLatestDayArt385s8_2 : Art385s1DateStatus
  communicationChannelValidArt385s8_3 : Art385s1BoolStatus
  effectiveFromDayArt385s8_3 : Art385s1DateStatus
  appealForumArt385s8_4 : Art385s5AppealForum
  appealSuspendsEffectsArt385s8_5 : Art385s1BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- The selected ground describes a possible revocation. A decision needs valid service to take
    effect. Under Art. 385^8(3) a CPF Art. 47(9) posting after refusal or absence counts that day. -/
private def serviceChannel : Option Art385s8CommunicationChannel → Art385s1BoolStatus
  | none => .pendingEvidence
  | some .otherUnlistedChannel => .no
  | some .anafSpvElectronicPlatformArt385s8_3
  | some .fiscalDomicileDeliveryCpf47_8_10
  | some .fiscalDomicileDoorNoticePostingCpf47_9 => .yes

private def serviceStatus (f : Art385s8RevocationFacts) : Art385s8RevocationStatus :=
  match serviceChannel f.communicationChannel, f.communicationOrDoorPostingDay with
  | .no, _ => .invalidCommunicationArt385s8_3
  | .yes, some _ => .revocationEstablished
  | _, _ => .needsEvidence

/-- Check the order of the surrender request, intended effect and service before assessing notice. -/
private def surrenderStatus (f : Art385s8RevocationFacts) : Art385s8RevocationStatus :=
  match f.surrenderNoticeSubmittedDay with
  | none => .needsEvidence
  | some notice =>
      if f.communicationOrDoorPostingDay.any (· < notice) then .invalidInput
      else match f.intendedSurrenderEffectiveDay with
      | none => .needsEvidence
      | some target =>
          if target < notice then .invalidInput
          else if target < notice + 60 then .surrenderNoticeNonCompliantArt385s8_2
          else serviceStatus f

/-- Art. 385^8(1)-(5). Assess (a)-(d) first, including monthly reports and arrears strictly over
    30 days. Only assess (e) alone once these other grounds have been excluded. A requested
    surrender date determines the advance notice deadline. Service determines the date of effect.
    An administrative challenge to an effective decision does not suspend its effects. -/
def evalArt385s8ExporterRevocationAndAppeals (f : Art385s8RevocationFacts) : Art385s8RevocationResult :=
  let arrears := f.anafArrearsOverdueDaysArt385s8_1_b.map (fun d => decide (d > 30))
  let stdGround := optOr f.breachedArt385s6RequirementArt385s8_1_a
    (optOr arrears f.naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385s8_1_cd)
  let measure : Art385s8RevocationMeasure :=
    match stdGround, f.voluntarySurrenderRequestedArt385s8_1_e with
    | some true, _ => .revocationArt385s8_1_a_d
    | some false, some true => .voluntarySurrenderRevocationArt385s8_1_e_2
    | _, _ => .noneEstablished
  let status : Art385s8RevocationStatus :=
    match measure with
    | .revocationArt385s8_1_a_d => serviceStatus f
    | .voluntarySurrenderRevocationArt385s8_1_e_2 => surrenderStatus f
    | .noneEstablished =>
        if stdGround == some false && f.voluntarySurrenderRequestedArt385s8_1_e == some false then
          .noRevocationGround
        else .needsEvidence
  let latest : Art385s1DateStatus :=
    if measure == .voluntarySurrenderRevocationArt385s8_1_e_2 then
      match f.intendedSurrenderEffectiveDay with
      | some target => .determined (target - 60)
      | none => .pendingEvidence
    else .notApplicable
  let channel : Art385s1BoolStatus :=
    if measure == .noneEstablished then .notApplicable
    else serviceChannel f.communicationChannel
  let effect : Art385s1DateStatus :=
    match status, f.communicationOrDoorPostingDay with
    | .revocationEstablished, some day => .determined day
    | .needsEvidence, _ => .pendingEvidence
    | _, _ => .notApplicable
  { status := status
    applicableMeasure := measure
    surrenderNoticeLatestDayArt385s8_2 := latest
    communicationChannelValidArt385s8_3 := channel
    effectiveFromDayArt385s8_3 := effect
    appealForumArt385s8_4 :=
      if status == .revocationEstablished && f.administrativeAppealFiled == some true then
        .mfCentralAppealsStructureAdminLitigationArt385s5_2
      else .notApplicable
    appealSuspendsEffectsArt385s8_5 :=
      match status with
      | .revocationEstablished => .no
      | .needsEvidence => .pendingEvidence
      | _ => .notApplicable
    missingFacts :=
      if status == .needsEvidence then
        match measure with
        | .noneEstablished =>
            missingIfNone (.inputFact "f_breached_art385s6_requirement_art385s8_1_a" []) f.breachedArt385s6RequirementArt385s8_1_a ++
            missingIfNone (.inputFact "f_anaf_arrears_overdue_days_art385s8_1_b" []) f.anafArrearsOverdueDaysArt385s8_1_b ++
            missingIfNone (.inputFact "f_natural_or_legal_or_admin_art364_1_d_conviction_or_deferred_art385s8_1_cd" []) f.naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385s8_1_cd ++
            missingIfNone (.inputFact "f_voluntary_surrender_requested_art385s8_1_e" []) f.voluntarySurrenderRequestedArt385s8_1_e
        | .voluntarySurrenderRevocationArt385s8_1_e_2 =>
            if f.intendedSurrenderEffectiveDay.isNone || f.surrenderNoticeSubmittedDay.isNone then
              missingIfNone (.inputFact "f_intended_surrender_effective_date" []) f.intendedSurrenderEffectiveDay ++
              missingIfNone (.inputFact "f_surrender_notice_submitted_date" []) f.surrenderNoticeSubmittedDay
            else
              missingIfNone (.inputFact "f_communication_channel" []) f.communicationChannel ++
              missingIfNone (.inputFact "f_communication_or_door_posting_date" []) f.communicationOrDoorPostingDay
        | .revocationArt385s8_1_a_d =>
            missingIfNone (.inputFact "f_communication_channel" []) f.communicationChannel ++
            missingIfNone (.inputFact "f_communication_or_door_posting_date" []) f.communicationOrDoorPostingDay
      else [] }

/-!
## 9. Universal Kernel-Checked Statutory Invariants & Boundary Proofs
-/

/-- **Universal Theorem (`Art. 385^1(2)`)**: Authorized warehousekeepers NEVER require registered
    exporter registration under `Art. 385^1(1)`. -/
theorem art385s1_2_warehousekeeper_always_exempt_from_exporter_registration (f : Art385s1_385s2Facts)
    (hWh : f.holdsAuthorizedWarehousekeeperStatusArt385s1_2 = some true) :
    (evalArt385s1_385s2ExporterScopeAndActivity f).registrationRequiredArt385s1 = .no ∧
    (evalArt385s1_385s2ExporterScopeAndActivity f).validCertificateRequiredForActivityArt385s2_1 = .no := by
  cases f with
  | mk cat exp wh cert form =>
      simp only at hWh
      subst hWh
      cases cat <;> cases exp with
      | none => simp [evalArt385s1_385s2ExporterScopeAndActivity]
      | some b => cases b <;> simp [evalArt385s1_385s2ExporterScopeAndActivity]

/-- **Universal Theorem (`Art. 385^3(d)`)**: Positive ANAF tax arrears ALWAYS disqualify registered
    exporter registration. -/
theorem art385s3_d_positive_anaf_arrears_disqualifies (f : Art385s3ConditionsFacts) (a : Rat)
    (hArr : f.anafTaxArrearsLeiArt385s3_d = some a)
    (hNotNeg : ¬ (a < 0)) (hNeZero : a ≠ 0) :
    (evalArt385s3ExporterRegistrationConditions f).status = .disqualifiedByArt385s3Condition ∧
    (evalArt385s3ExporterRegistrationConditions f).registrationEligibleArt385s3 = .no := by
  have hOptAndFalse : ∀ x : Option Bool, optAnd x (some false) = some false := by
    intro x
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  unfold evalArt385s3ExporterRegistrationConditions
  simp [hArr, hNotNeg, hNeZero, hOptAndFalse, toBoolOut]

/-- **Universal Theorem (`Art. 385^4(2)`)**: Tacit approval NEVER applies to registered exporter
    registration procedures. -/
theorem art385s4_2_tacit_approval_never_applies (f : Art385s4_385s5LifecycleFacts) :
    (evalArt385s4_385s5ExporterIssuanceAmendmentAndRefusal f).tacitApprovalAppliesArt385s4_2 = .no := by
  unfold evalArt385s4_385s5ExporterIssuanceAmendmentAndRefusal
  dsimp only
  repeat (first | rfl | split)

/-- **Universal Theorem (`Art. 385^7`)**: Registered exporter certificates are issued exclusively
    to named exporters and are NEVER transferable. -/
theorem art385s7_certificate_never_transferable (f : Art385s7TransferFacts) :
    (evalArt385s7ExporterNonTransferability f).issuedExclusivelyToNamedExporterArt385s7 = .yes ∧
    (evalArt385s7ExporterNonTransferability f).certificateTransferableArt385s7 = .no := by
  cases f with
  | mk s => cases s <;> decide

/-- **Universal Theorem (`Art. 385^8(5)`)**: Filing an administrative appeal NEVER suspends the
    legal effects of a registered exporter certificate revocation decision. -/
theorem art385s8_5_appeal_never_suspends_revocation (f : Art385s8RevocationFacts)
    (h : (evalArt385s8ExporterRevocationAndAppeals f).status = .revocationEstablished) :
    (evalArt385s8ExporterRevocationAndAppeals f).appealSuspendsEffectsArt385s8_5 = .no := by
  simp only [evalArt385s8ExporterRevocationAndAppeals] at h ⊢
  rw [h]

theorem art385s8_3_effect_requires_valid_service (f : Art385s8RevocationFacts) (d : Day)
    (h : (evalArt385s8ExporterRevocationAndAppeals f).effectiveFromDayArt385s8_3 = .determined d) :
    (evalArt385s8ExporterRevocationAndAppeals f).communicationChannelValidArt385s8_3 = .yes ∧
    f.communicationOrDoorPostingDay = some d := by
  unfold evalArt385s8ExporterRevocationAndAppeals at *
  dsimp only at *
  split at h <;> try contradiction
  rename_i hStatus hDay
  simp only [surrenderStatus, serviceStatus] at hStatus
  repeat' first | contradiction | split at hStatus | simp_all

/-- Kernel-checked boundary regression proofs across `Art. 385^1`–`385^8` and `HG pct. 52^1`–`52^5`:
    - `Art. 385^1(2)`: authorized warehousekeeper exporting `Art. 435(3)` fuel is exempt.
    - `Art. 385^4(1),(4)`: 2026-06-16 + 61 = 2026-08-16 (Sun) -> rolls to Mon 2026-08-17;
      certificate issued 2026-06-18 starts 2026-07-01 and ends before 2027-06-18;
      leap-year issuance 2028-02-29 has exclusive end 2029-02-28.
    - `Art. 385^6(2)`: the February 2026 report is due on Monday 16 March after rollover.
    - `Art. 385^8(1)(b),(3),(5)`: the arrears ground starts at 31 days overdue. An appeal
      against the decision served via SPV does not suspend its effects. -/
theorem art385s1_385s8_boundary_checks :
    let whExempt := evalArt385s1_385s2ExporterScopeAndActivity {
      productCategory := .art435_3EnergyProductsPetrolDieselKeroseneLpgFuelOilBiofuels
      intendsToExport := some true
      holdsAuthorizedWarehousekeeperStatusArt385s1_2 := some true
      holdsValidExporterCertificateArt385s2_1 := some false
      applicationFiledInHgAnnex18s1FormArt385s2_2 := some false
    }
    let iss12m := evalArt385s4_385s5ExporterIssuanceAmendmentAndRefusal {
      operationKind := .initialIssuanceArt385s4_1_4
      completeDossierSubmittedDay := some (ymd 2026 6 16)
      certificateIssuedDay := some (ymd 2026 6 18)
      allMandatoryArt385s4_3ElementsIncluded := some true
      materialErrorFoundHg52s3_3 := none
      originalValidityStartDay := none
      priorNoticeAndReasonsGivenBeforeExOfficioAmendment := none
      amendmentRequestCompliantWithHg52s3_4 := none
      refusalCommunicatedInWritingWithReasons := none
    }
    let issLeap := evalArt385s4_385s5ExporterIssuanceAmendmentAndRefusal {
      operationKind := .initialIssuanceArt385s4_1_4
      completeDossierSubmittedDay := some (ymd 2028 2 1)
      certificateIssuedDay := some (ymd 2028 2 29)
      allMandatoryArt385s4_3ElementsIncluded := some true
      materialErrorFoundHg52s3_3 := none
      originalValidityStartDay := none
      priorNoticeAndReasonsGivenBeforeExOfficioAmendment := none
      amendmentRequestCompliantWithHg52s3_4 := none
      refusalCommunicatedInWritingWithReasons := none
    }
    let febReport := evalArt385s6ExporterObligationsAndReporting {
      checkKind := .monthlyExportReportArt385s6_2
      changeRegisteredDay := none
      plannedExportDay := none
      amendmentRequestSubmittedDay := none
      criminalRecordCertificatesAttachedHg52s3_4_a := none
      productListWithCnAndExciseCodesAttachedHg52s3_4_b := none
      reportingYear := some 2026
      reportingMonth := some 2
      reportSubmittedDay := some (ymd 2026 3 16)
    }
    let rev30 := evalArt385s8ExporterRevocationAndAppeals {
      breachedArt385s6RequirementArt385s8_1_a := some false
      anafArrearsOverdueDaysArt385s8_1_b := some 30
      naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385s8_1_cd := some false
      voluntarySurrenderRequestedArt385s8_1_e := some false
      surrenderNoticeSubmittedDay := none
      intendedSurrenderEffectiveDay := none
      communicationChannel := none
      communicationOrDoorPostingDay := none
      administrativeAppealFiled := none
    }
    let rev31 := evalArt385s8ExporterRevocationAndAppeals {
      breachedArt385s6RequirementArt385s8_1_a := some false
      anafArrearsOverdueDaysArt385s8_1_b := some 31
      naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385s8_1_cd := some false
      voluntarySurrenderRequestedArt385s8_1_e := some true
      surrenderNoticeSubmittedDay := none
      intendedSurrenderEffectiveDay := none
      communicationChannel := some .anafSpvElectronicPlatformArt385s8_3
      communicationOrDoorPostingDay := some (ymd 2026 6 15)
      administrativeAppealFiled := some true
    }
    whExempt.status = .exemptAsAuthorizedWarehousekeeperArt385s1_2 ∧
    iss12m.status = .compliantOrValid ∧
    iss12m.issuanceDeadline60DaysArt385s4_1 = .determined (ymd 2026 8 17) ∧
    iss12m.validityStartDayArt385s4_4 = .determined (ymd 2026 7 1) ∧
    iss12m.validityExpiryDay12MonthsFromIssuanceArt385s4_4 = .determined (ymd 2027 6 18) ∧
    issLeap.validityStartDayArt385s4_4 = .determined (ymd 2028 3 1) ∧
    issLeap.validityExpiryDay12MonthsFromIssuanceArt385s4_4 = .determined (ymd 2029 2 28) ∧
    febReport.status = .compliant ∧
    febReport.statutoryDeadline = .determined (ymd 2026 3 16) ∧
    febReport.breachCanTriggerArt385s8_1_aRevocation = .yes ∧
    rev30.status = .noRevocationGround ∧
    rev30.appealSuspendsEffectsArt385s8_5 = .notApplicable ∧
    rev31.status = .revocationEstablished ∧
    rev31.applicableMeasure = .revocationArt385s8_1_a_d ∧
    rev31.appealSuspendsEffectsArt385s8_5 = .no := by
  decide +kernel

theorem art385s1_385s8_missing_facts_checks :
    let scopeMissing := evalArt385s1_385s2ExporterScopeAndActivity {
      productCategory := .art435_3EnergyProductsPetrolDieselKeroseneLpgFuelOilBiofuels
      intendsToExport := some true
      holdsAuthorizedWarehousekeeperStatusArt385s1_2 := some false
      holdsValidExporterCertificateArt385s2_1 := none
      applicationFiledInHgAnnex18s1FormArt385s2_2 := some true
    }
    let revMissing := evalArt385s8ExporterRevocationAndAppeals {
      breachedArt385s6RequirementArt385s8_1_a := some true
      anafArrearsOverdueDaysArt385s8_1_b := none
      naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt385s8_1_cd := none
      voluntarySurrenderRequestedArt385s8_1_e := none
      surrenderNoticeSubmittedDay := none
      intendedSurrenderEffectiveDay := none
      communicationChannel := some .anafSpvElectronicPlatformArt385s8_3
      communicationOrDoorPostingDay := none
      administrativeAppealFiled := none
    }
    scopeMissing.missingFacts = [.inputFact "f_holds_valid_exporter_certificate_art385s2_1" []] ∧
    revMissing.missingFacts = [.inputFact "f_communication_or_door_posting_date" []] := by
  decide +kernel

end RoFiscal.Articles.Art385s1_385s8
