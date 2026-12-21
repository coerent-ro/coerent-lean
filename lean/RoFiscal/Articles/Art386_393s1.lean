-- ABOUTME: Implements Fiscal Code Arts. 386-393^1 (Titlul VIII Section 12: authorized importer general rules, application, conditions, issuance/36-month validity/amendments, refusals, obligations/locations/high fiscal risk, non-transferability, and revocation).
-- ABOUTME: Pins all 37 active statutory leaves against RoFiscal.Generated.CF.T09.tree with CPF Art. 75 holiday-adjusted deadlines (2025-2032 guard), pending-vs-inapplicable outcomes, and universal kernel-checked Lean proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art386_393s1

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 37 active leaves of Fiscal Code Arts. 386 (3), 387 (2), 388 (4), 389 (7), 390 (2), 391 (10),
392 (1), 393 (7), and 393^1 (1) from the 10 Dec 2026 snapshot pinned and kernel-verified against
`RoFiscal.Generated.CF.T09.tree`.
-/

private def art386_393s1Cites : List Cite := [
  -- Art. 386 (3 active leaves)
  { art := 38600, para :=  100, textSha := 0xa3179f339f974039f7452be4a60d5fab36c93fe45635846a988eeddfa0da7edf }, -- Art. 386(1)
  { art := 38600, para :=  101, textSha := 0xfc369897afdb160e9bceb72033f0e413ea86da31f6b93a5e1fb39cf2558d7552 }, -- Art. 386(1^1)
  { art := 38600, para :=  200, textSha := 0x0643ef43899dc9e739d05bf6eff9245dc3826ca90261ebf216d9eaf504092ce0 }, -- Art. 386(2)
  -- Art. 387 (2 active leaves)
  { art := 38700, para :=  100, textSha := 0xcae5faafbecfbe9a6f06c7d60b2ed61f07d038233af686bd7652ee44e5de7ac1 }, -- Art. 387(1)
  { art := 38700, para :=  200, textSha := 0x1482317804b4172a24420d025049a9cc731ad51b0c142249cab077fe7de8f9b4 }, -- Art. 387(2)
  -- Art. 388 (4 active leaves)
  { art := 38800, para :=  100, textSha := 0x5b7b9aada8ed8db6697708353fdae7eee3adae7d7970d6c8279df154f4dbd1ae }, -- Art. 388(1)
  { art := 38800, para :=  200, textSha := 0xb736d7aaa3a5b81c43e56aa5b02d3d11a4a1514bfbc2d6c80942b2162bb21a82 }, -- Art. 388(2)
  { art := 38800, para :=  300, textSha := 0x48827c7c810d0537d7fc7f5dfe369cc43d2bf9103982db4d71348217846b8ffe }, -- Art. 388(3)
  { art := 38800, para :=  400, textSha := 0xe5541623069ea3a667c838fc32ac17e768c11b6c8668ecd831cb33e15fa459a2 }, -- Art. 388(4)
  -- Art. 389 (7 active leaves)
  { art := 38900, para :=  100, textSha := 0x05350e4c1ec6dadeb5226f7122d8fa0b1d04e317d524ff4f7aefad6c6495cb9a }, -- Art. 389(1)
  { art := 38900, para :=  200, textSha := 0x07872798096effee86228568d334ec699a8087641fe3ae9e1dc6e6ce95062e65 }, -- Art. 389(2)
  { art := 38900, para :=  300, textSha := 0x3e130b9466852ce11c413ac5a2a98c83a65cba0f53ea92abbc85f5874ffda2b0 }, -- Art. 389(3)
  { art := 38900, para :=  400, textSha := 0x4701cbefdc1e1ed42ebfd3f77c2b6a40778e4262e6612532be1ea2687cf6394b }, -- Art. 389(4)
  { art := 38900, para :=  500, textSha := 0x2e7b08bfc968df5f84ff9e303fe52bb120c05b1bda0ee399591e95facd66544f }, -- Art. 389(5)
  { art := 38900, para :=  600, textSha := 0xc76d7b87d5248503dd9ea3db65a631fce5bdc90267b9c0e91bb81db4e8edac4f }, -- Art. 389(6)
  { art := 38900, para :=  700, textSha := 0x9001a14b6e96fbd1d77753ab99813ab3cfa86f9a6caf42b297035c4441685704 }, -- Art. 389(7)
  -- Art. 390 (2 active leaves)
  { art := 39000, para :=  100, textSha := 0x359a61cd66a89b7d4e2625a77f95a3dd8502854614b94ae886d216557780febe }, -- Art. 390(1)
  { art := 39000, para :=  200, textSha := 0xab9f18f0c3368c3bbf2b5ad0cff7bdadc92512f25d316e4e4819dfe17514cba2 }, -- Art. 390(2)
  -- Art. 391 (10 active leaves)
  { art := 39100, para :=  100, textSha := 0xf0bbeed6b0deabf349cb003416665095cbc592ffba7e1c7c251ff2878513c2bd }, -- Art. 391(1)
  { art := 39100, para :=  200, textSha := 0x548916adae279824bd4042b10471a3b018f185fa140e21a6fb9a3f3ba3aa5413 }, -- Art. 391(2)
  { art := 39100, para :=  300, textSha := 0xdd4761cae12206d5c5d5489f671ded1ce5c45ed82769dae43d1cbbdbac8f53cd }, -- Art. 391(3)
  { art := 39100, para :=  400, textSha := 0x255c73245293456af0dd548a2cd222f2b7aafd9b46c5901429e2286947654f5c }, -- Art. 391(4)
  { art := 39100, para :=  500, textSha := 0xa58aa063ef7e70b3dab95502dd53cd96b2f01184a40979b455597045e428d4eb }, -- Art. 391(5)
  { art := 39100, para :=  600, textSha := 0x8b30baaa4a673410157b8aab48acc9635e9c7b93b9edc70501f9aa10a7c45387 }, -- Art. 391(6)
  { art := 39100, para :=  700, textSha := 0xb207f98a197c30f3729923675ae47de09fcbfa175c545b98b88675a5a030b14d }, -- Art. 391(7)
  { art := 39100, para :=  800, textSha := 0xc94a9384c928fc4132353df9e8b705d3167ca934095b5694afce402fe3550f9d }, -- Art. 391(8)
  { art := 39100, para :=  900, textSha := 0xd8e30642f99cb6f11e1038dbb1d5ff673387c79321d501ea5b3a05e22eccd65c }, -- Art. 391(9)
  { art := 39100, para := 1000, textSha := 0xc93da5340d8b2c671838804ce55b98b64bf3904a04dd8a239a45115fe9eea6ed }, -- Art. 391(10)
  -- Art. 392 (single-paragraph article)
  { art := 39200, para :=    0, textSha := 0xd97b17a40e27e3dae10e0f685837721f79c883b46b0f9a04f7a4fee076d30835 }, -- Art. 392
  -- Art. 393 (7 active leaves)
  { art := 39300, para :=  100, textSha := 0xb96af851fd63f85ce3848fe721ddab63b53fb3c43b3aa009b3eccfe2cd735904 }, -- Art. 393(1)
  { art := 39300, para :=  101, textSha := 0xbe0bbe3e6f8c684d517adf5aa38677149fbaedab14802708477841f15125c511 }, -- Art. 393(1^1)
  { art := 39300, para :=  102, textSha := 0x35f1fd01d62311d578e54b01b51394782b8a80d6dd28af2e6edf7730a69e64b6 }, -- Art. 393(1^2)
  { art := 39300, para :=  200, textSha := 0x2d200b9dc816718e0b04cf58eaed191e37df4bb092d87cf62a9dc757a7d67545 }, -- Art. 393(2)
  { art := 39300, para :=  300, textSha := 0xe989ab96e821d28ebf3f13e96cc9f8124b2e94c7a79bc42a40a1f72e7b6bf771 }, -- Art. 393(3)
  { art := 39300, para :=  400, textSha := 0x55c74fe6539fd2bea6bfb07ac56fd958cc07359802060cfe16e8332a89cf15ab }, -- Art. 393(4)
  { art := 39300, para :=  500, textSha := 0x85a4f83881531f6c70a2e37131bd19d3e3da560d5f197830c4652bcf7c06a8cf }, -- Art. 393(5)
  -- Art. 393^1 (single-paragraph article)
  { art := 39301, para :=    0, textSha := 0x4cdcce755ef4a1dd46626d8541abd83987c4992950b385de831461b5efbbe147 }  -- Art. 393^1
]

theorem art386_393s1_cites_count : art386_393s1Cites.length = 37 := by
  decide +kernel

theorem art386_393s1_cites_fresh :
    art386_393s1Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art386_393s1_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 39200, para := 0, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Outcomes (Separating Pending Evidence from Inapplicable) & Calendar Helpers
-/

/-- Four-state boolean outcome separating unresolved missing facts (`pendingEvidence`) from
    genuinely inapplicable conditions (`notApplicable`). -/
inductive Art386BoolStatus where
  | yes
  | no
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact calendar date outcome separating determined dates from pending evidence and inapplicable rows. -/
inductive Art386DateStatus where
  | determined (day : Day)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

private def toBoolOut : Option Bool → Art386BoolStatus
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

private def add36Months (d : Day) : Day :=
  let (y, m, dom) := Core.dayToYmd d
  let ny := y + 3
  let maxDom := daysInMonth ny m
  let clampedDom := if dom > maxDom then maxDom else dom
  ymd ny m clampedDom

private def dayOfFollowingMonth (year : Int) (month : Nat) (dom : Nat) : Day :=
  if month == 12 then ymd (year + 1) 1 dom
  else ymd year (month + 1) dom

private def unwrapVerdictDay : Verdict Day → Option Day
  | .value d => some d
  | _ => none

/-- `CPF Art. 75` + `CPC Art. 181(1) pct. 2, (2)`: a period of `n` days excludes both the starting day
    and the day it is fulfilled (`baseDay + n + 1`), then moves to the next working day. `none` outside
    the 2025-2032 public holiday calendar. The count is the same where the text says calendar days. -/
private def freeDaysDeadline (baseDay : Day) (n : Nat) : Option Day :=
  unwrapVerdictDay (evalNextWorkingDayVerdict (baseDay + (n : Int) + 1))

/-- Last day for an act due at least `n` days before an event. `CPC Art. 181(1) pct. 2` leaves `n` full
    days between the act and the event. The day is not moved when it is non-working, since a later
    filing would shorten the minimum period. -/
private def latestAdvanceNoticeDay (eventDay : Day) (n : Nat) : Day :=
  eventDay - (n : Int) - 1

/-- A supplied date before the Fiscal Code entered into force (1 January 2016). -/
private def outsideSupportedDates : Option Day → Bool
  | some d => decide (d < ymd 2016 1 1)
  | none => false

private def precedes : Option Day → Option Day → Bool
  | some a, some b => decide (a < b)
  | _, _ => false

private def toDateOut : Option Day → Art386DateStatus
  | some d => .determined d
  | none => .pendingEvidence

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

/-!
## 3. Authorized Importer Scope, Warehousekeeper/Consignor Exemption, Marking Right & Application (`Art. 386(1), (1^1), (2), 387(1)-(2)` + `Art. 435(3), HG pct. 54`)
-/

inductive Art386ImportProductCategory where
  | art435_3ExcisableProductsAlcoholTobaccoOrListedEnergy
  | otherExcisableProductsOutsideArt435_3
deriving DecidableEq, Repr

inductive Art386ScopeStatus where
  | activityPermittedCompliant
  | exemptAsWarehousekeeperOrConsignorArt386_1_1
  | authorizationNotRequiredOutsideScope
  | unauthorizedOrMissingFormArt387
  | needsEvidence
deriving DecidableEq, Repr

structure Art386_387Facts where
  productCategory : Art386ImportProductCategory
  intendsToImport : Option Bool
  holdsWarehousekeeperOrConsignorStatusArt386_1_1 : Option Bool
  holdsValidCommissionAuthorizationArt387_1 : Option Bool
  applicationFiledInHgAnnex20FormArt387_2 : Option Bool
  productsSubjectToMarkingArt421 : Option Bool
deriving DecidableEq, Repr

structure Art386_387Result where
  status : Art386ScopeStatus
  importerAuthorizationRequiredArt386_1 : Art386BoolStatus
  exemptFromAuthAndArt391_1GuaranteeArt386_1_1 : Art386BoolStatus
  taxMarkingRightConferredArt386_2 : Art386BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 386(1), (1^1), (2)`, `Art. 387(1)-(2)`, `Art. 435(3)`, and `HG pct. 54`:
    - `Art. 386(1)` + `Art. 435(3)`: importing `Art. 435(3)` excisable products (alcoholic beverages,
      manufactured tobacco, or listed energy products: petrol, diesel, kerosene, LPG, heavy fuel oil,
      biofuels) requires authorized importer authorization from the `Art. 359(1)` Commission.
    - `Art. 386(1^1)`: economic operators holding authorized warehousekeeper and/or registered
      consignor status are unconditionally exempt from BOTH `Art. 386(1)` authorization AND the
      `Art. 391(1)` excise guarantee obligation.
    - `Art. 386(2)`: holding valid authorized importer authorization confers the right to apply tax
      markings to products subject to the marking regime (`Art. 421(1)`: intermediate products, ethyl
      alcohol and manufactured tobacco). The right does not arise for other products, and is not
      applicable to an operator that neither needs nor holds the importer authorization. -/
def evalArt386And387ImporterScopeExemptionAndMarking (f : Art386_387Facts) : Art386_387Result :=
  let markingRight : Art386BoolStatus :=
    match f.holdsValidCommissionAuthorizationArt387_1, f.productsSubjectToMarkingArt421 with
    | _, some false => .notApplicable
    | some false, _ => .no
    | some true, some true => .yes
    | _, _ => .pendingEvidence
  let markingRightWithoutDuty : Art386BoolStatus :=
    if f.holdsValidCommissionAuthorizationArt387_1 == some true then markingRight else .notApplicable
  let res : Art386_387Result :=
    match f.productCategory with
    | .otherExcisableProductsOutsideArt435_3 =>
        { status := .authorizationNotRequiredOutsideScope
          importerAuthorizationRequiredArt386_1 := .no
          exemptFromAuthAndArt391_1GuaranteeArt386_1_1 := .notApplicable
          taxMarkingRightConferredArt386_2 := .notApplicable
          missingFacts := [] }
    | .art435_3ExcisableProductsAlcoholTobaccoOrListedEnergy =>
        if f.intendsToImport == some false then
          { status := .authorizationNotRequiredOutsideScope
            importerAuthorizationRequiredArt386_1 := .no
            exemptFromAuthAndArt391_1GuaranteeArt386_1_1 := .notApplicable
            taxMarkingRightConferredArt386_2 := markingRightWithoutDuty
            missingFacts := [] }
        else if f.holdsWarehousekeeperOrConsignorStatusArt386_1_1 == some true then
          { status := .exemptAsWarehousekeeperOrConsignorArt386_1_1
            importerAuthorizationRequiredArt386_1 := .no
            exemptFromAuthAndArt391_1GuaranteeArt386_1_1 := .yes
            taxMarkingRightConferredArt386_2 := markingRightWithoutDuty
            missingFacts := [] }
        else if f.intendsToImport == some true && f.holdsWarehousekeeperOrConsignorStatusArt386_1_1 == some false then
          let authAndForm := optAnd f.holdsValidCommissionAuthorizationArt387_1 f.applicationFiledInHgAnnex20FormArt387_2
          let st : Art386ScopeStatus :=
            match authAndForm with
            | some true => .activityPermittedCompliant
            | some false => .unauthorizedOrMissingFormArt387
            | none => .needsEvidence
          { status := st
            importerAuthorizationRequiredArt386_1 := .yes
            exemptFromAuthAndArt391_1GuaranteeArt386_1_1 := .no
            taxMarkingRightConferredArt386_2 := markingRight
            missingFacts := [] }
        else
          { status := .needsEvidence
            importerAuthorizationRequiredArt386_1 := .pendingEvidence
            exemptFromAuthAndArt391_1GuaranteeArt386_1_1 := toBoolOut f.holdsWarehousekeeperOrConsignorStatusArt386_1_1
            taxMarkingRightConferredArt386_2 := markingRight
            missingFacts := [] }
  let statusMissing : List FactKey :=
    if res.status == .needsEvidence then
      if f.intendsToImport.isNone || f.holdsWarehousekeeperOrConsignorStatusArt386_1_1.isNone then
        missingIfNone (.inputFact "f_intends_to_import" []) f.intendsToImport ++
        missingIfNone (.inputFact "f_holds_warehousekeeper_or_consignor_status_art386_1_1" []) f.holdsWarehousekeeperOrConsignorStatusArt386_1_1
      else
        missingIfNone (.inputFact "f_holds_valid_commission_authorization_art387_1" []) f.holdsValidCommissionAuthorizationArt387_1 ++
        missingIfNone (.inputFact "f_application_filed_in_hg_annex20_form_art387_2" []) f.applicationFiledInHgAnnex20FormArt387_2
    else []
  let markingMissing : List FactKey :=
    if res.taxMarkingRightConferredArt386_2 == .pendingEvidence &&
        f.holdsValidCommissionAuthorizationArt387_1 == some true then
      missingIfNone (.inputFact "f_products_subject_to_marking_art421" []) f.productsSubjectToMarkingArt421
    else []
  { res with missingFacts := statusMissing ++ markingMissing }

/-!
## 4. Substantive Authorization Conditions & Mandatory Location Rejection (`Art. 388(1)-(4)` + `HG pct. 55`)
-/

/-- The persons checked under `Art. 388(4)(b)` and `(c)`. A natural person answers only for itself.
    A legal person is checked together with each of its administrators. -/
inductive Art388ApplicantLegalForm where
  | naturalPersonArt388_4_b
      (personIncapacitated : Option Bool)
      (personConvictedOrDeferredArt364_1_d : Option Bool)
  | legalPersonArt388_4_c
      (entityIncapacitated : Option Bool)
      (entityConvictedOrDeferredArt364_1_d : Option Bool)
      (anyAdministratorIncapacitated : Option Bool)
      (anyAdministratorConvictedOrDeferredArt364_1_d : Option Bool)
deriving DecidableEq, Repr

/-- Whether incapacity or an `Art. 364(1)(d)` conviction or deferred sentence bars the applicant. -/
private def capacityOrRecordBar : Art388ApplicantLegalForm → Option Bool
  | .naturalPersonArt388_4_b incapacitated convicted => optOr incapacitated convicted
  | .legalPersonArt388_4_c incapacitated convicted adminIncapacitated adminConvicted =>
      optOr (optOr incapacitated convicted) (optOr adminIncapacitated adminConvicted)

inductive Art388ConditionsStatus where
  | eligibleForAuthorization
  | rejectedMissingLocationOrOnrcRegistrationArt388_3
  | disqualifiedByArt388_4Condition
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art388ConditionsFacts where
  applicantLegalForm : Art388ApplicantLegalForm
  numberOfDeclaredLocations : Nat
  multiLocationDeclarationAttachedArt388_2 : Option Bool
  onrcRegistrationProofForAllLocationsArt388_1_2 : Option Bool
  hgAnnex20DocumentsSubmittedArt388_4_a : Option Bool
  anafTaxArrearsLeiArt388_4_d : Option Rat
deriving DecidableEq, Repr

structure Art388ConditionsResult where
  status : Art388ConditionsStatus
  locationsAndOnrcConditionsMetArt388_1_3 : Art386BoolStatus
  criminalAndCapacityGatePassedArt388_4_bc : Art386BoolStatus
  zeroAnafArrearsGatePassedArt388_4_d : Art386BoolStatus
  authorizationEligibleArt388 : Art386BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 388(1)-(4)` and `HG pct. 55`:
    - `(1)-(3)`: mandatory rejection if zero receiving/dispatch locations are declared, ONRC
      workpoint registration proof is missing, or multiple locations lack the `Art. 388(2)`
      multi-location declaration.
    - `(4)(a)-(d)`: cumulative HG Annex 20 docs, legal capacity + clean `Art. 364(1)(d)`
      conviction/deferred-sentence record (the natural person under `(b)`, or the legal person and
      each administrator under `(c)`), and zero ANAF-administered consolidated state budget arrears
      (`anafTaxArrearsLeiArt388_4_d == 0`). -/
def evalArt388ImporterAuthorizationConditions (f : Art388ConditionsFacts) : Art388ConditionsResult :=
  let res : Art388ConditionsResult :=
    let badArrears : Bool :=
      match f.anafTaxArrearsLeiArt388_4_d with | some a => decide (a < 0) | none => false
    if badArrears then
      { status := .invalidInput
        locationsAndOnrcConditionsMetArt388_1_3 := .notApplicable
        criminalAndCapacityGatePassedArt388_4_bc := .notApplicable
        zeroAnafArrearsGatePassedArt388_4_d := .notApplicable
        authorizationEligibleArt388 := .notApplicable
        missingFacts := [] }
    else
      let multiOk : Option Bool :=
        if f.numberOfDeclaredLocations > 1 then f.multiLocationDeclarationAttachedArt388_2
        else some true
      let locOk : Option Bool :=
        if f.numberOfDeclaredLocations == 0 then some false
        else optAnd multiOk f.onrcRegistrationProofForAllLocationsArt388_1_2
      let crimCapOk := (capacityOrRecordBar f.applicantLegalForm).map (fun b => !b)
      let arrearsOk := f.anafTaxArrearsLeiArt388_4_d.map (fun a => decide (a == 0))
      let gate4Ok := optAnd f.hgAnnex20DocumentsSubmittedArt388_4_a (optAnd crimCapOk arrearsOk)
      let allOk := optAnd locOk gate4Ok
      let st : Art388ConditionsStatus :=
        if locOk == some false then .rejectedMissingLocationOrOnrcRegistrationArt388_3
        else if gate4Ok == some false then .disqualifiedByArt388_4Condition
        else if allOk == some true then .eligibleForAuthorization
        else .needsEvidence
      { status := st
        locationsAndOnrcConditionsMetArt388_1_3 := toBoolOut locOk
        criminalAndCapacityGatePassedArt388_4_bc := toBoolOut crimCapOk
        zeroAnafArrearsGatePassedArt388_4_d := toBoolOut arrearsOk
        authorizationEligibleArt388 := toBoolOut allOk
        missingFacts := [] }
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        let multiMissing :=
          if f.numberOfDeclaredLocations > 1 then
            missingIfNone (.inputFact "f_multi_location_declaration_attached_art388_2" []) f.multiLocationDeclarationAttachedArt388_2
          else []
        let personsMissing :=
          match f.applicantLegalForm with
          | .naturalPersonArt388_4_b inc conv =>
              missingIfNone (.inputFact "f_applicant_legal_form_natural_person_art388_4_b_person_incapacitated" []) inc ++
              missingIfNone (.inputFact "f_applicant_legal_form_natural_person_art388_4_b_person_convicted_or_deferred_art364_1_d" []) conv
          | .legalPersonArt388_4_c inc conv adminInc adminConv =>
              missingIfNone (.inputFact "f_applicant_legal_form_legal_person_art388_4_c_entity_incapacitated" []) inc ++
              missingIfNone (.inputFact "f_applicant_legal_form_legal_person_art388_4_c_entity_convicted_or_deferred_art364_1_d" []) conv ++
              missingIfNone (.inputFact "f_applicant_legal_form_legal_person_art388_4_c_any_administrator_incapacitated" []) adminInc ++
              missingIfNone (.inputFact "f_applicant_legal_form_legal_person_art388_4_c_any_administrator_convicted_or_deferred_art364_1_d" []) adminConv
        multiMissing ++
        missingIfNone (.inputFact "f_onrc_registration_proof_for_all_locations_art388_1_2" []) f.onrcRegistrationProofForAllLocationsArt388_1_2 ++
        missingIfNone (.inputFact "f_hg_annex20_documents_submitted_art388_4_a" []) f.hgAnnex20DocumentsSubmittedArt388_4_a ++
        personsMissing ++
        missingIfNone (.inputFact "f_anaf_tax_arrears_lei_art388_4_d_lei" []) f.anafTaxArrearsLeiArt388_4_d
      else [] }

/-!
## 5. Authorization Issuance, 36-Month Validity, Amendments & Refusal (`Art. 389(1)-(7), 390(1)-(2)` + `HG pct. 56-57`)
-/

inductive Art389_390OperationKind where
  | initialIssuanceArt389_1_4
  | exOfficioAmendmentArt389_5_6
  | amendmentOnRequestArt389_5_7
  | authorizationRefusalAndAppealArt390_1_2
deriving DecidableEq, Repr

inductive Art390AppealForum where
  | mfCentralAppealsStructureAdminLitigationArt390_2
  | notApplicable
deriving DecidableEq, Repr

inductive Art389_390Status where
  | compliantOrValid
  | proceduralOrDeadlineBreach
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art389_390LifecycleFacts where
  operationKind : Art389_390OperationKind
  -- Art. 389(1)-(4)
  completeDossierSubmittedDay : Option Day
  authorizationIssuedDay : Option Day
  allMandatoryArt389_3ElementsIncluded : Option Bool
  guaranteeProofSubmittedDayArt389_4 : Option Day
  guaranteeInApprovedAmountAndFormArt389_4 : Option Bool
  -- Art. 389(6)-(7) amendments
  priorNoticeAndReasonsGivenBeforeExOfficioAmendment : Option Bool
  amendmentRequestCompliantWithHg56_4 : Option Bool
  -- Art. 390(1)-(2) refusal
  refusalCommunicatedInWritingWithReasons : Option Bool
deriving DecidableEq, Repr

structure Art389_390LifecycleResult where
  status : Art389_390Status
  issuanceDeadline60DaysArt389_1 : Art386DateStatus
  validityStartDayArt389_4 : Art386DateStatus
  lastValidDay36MonthsHg56_2 : Art386DateStatus
  tacitApprovalAppliesArt389_2 : Art386BoolStatus
  refusalAppealForumArt390_2 : Art390AppealForum
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 389(1)-(7)`, `Art. 390(1)-(2)`, and `HG pct. 56-57`:
    - `(1)-(3)`: 60 free days from the complete dossier, moved to a working day under CPF Art. 75
      (2025–2032 holiday guard), absolute exclusion of tacit approval
      (`tacitApprovalAppliesArt389_2 = .no`), and mandatory `(3)(a)-(g)` contents.
    - `(4)` + `HG pct. 56(2)`: validity starts on the **1st of the month following proof of approved
      guarantee constitution** (`firstOfNextMonth gDay`) and lasts **36 months**. The reported end is the
      last valid day, inclusive (`add36Months startDay - 1`).
    - Dates are rejected when the authorization or the guarantee proof precedes the complete dossier, or
      when validity would begin before the authorization exists. `(3)(d)-(e)` enter the guarantee and the
      validity date in the authorization, so proof in the month of issuance may come first.
    - `(5)-(7)`: ex officio amendment requires prior notice + reasons; on-request amendment follows `HG pct. 56(4)`.
    - `Art. 390(1)-(2)`: written motivated refusal; appealable to MF central appeals structure under
      administrative litigation legislation. -/
def evalArt389And390ImporterIssuanceAmendmentAndRefusal (f : Art389_390LifecycleFacts) :
    Art389_390LifecycleResult :=
  let res : Art389_390LifecycleResult :=
    match f.operationKind with
    | .initialIssuanceArt389_1_4 =>
        let startDay : Option Day := f.guaranteeProofSubmittedDayArt389_4.map firstOfNextMonth
        let badDates : Bool :=
          precedes f.authorizationIssuedDay f.completeDossierSubmittedDay ||
          precedes f.guaranteeProofSubmittedDayArt389_4 f.completeDossierSubmittedDay ||
          precedes startDay f.authorizationIssuedDay ||
          outsideSupportedDates f.completeDossierSubmittedDay ||
          outsideSupportedDates f.authorizationIssuedDay ||
          outsideSupportedDates f.guaranteeProofSubmittedDayArt389_4
        if badDates then
          { status := .invalidInput
            issuanceDeadline60DaysArt389_1 := .notApplicable
            validityStartDayArt389_4 := .notApplicable
            lastValidDay36MonthsHg56_2 := .notApplicable
            tacitApprovalAppliesArt389_2 := .no
            refusalAppealForumArt390_2 := .notApplicable
            missingFacts := [] }
        else
          let (startOut, lastOut, startOk) : Art386DateStatus × Art386DateStatus × Option Bool :=
            match startDay, f.guaranteeInApprovedAmountAndFormArt389_4 with
            | some sDay, some true => (.determined sDay, .determined (add36Months sDay - 1), some true)
            | _, some false => (.notApplicable, .notApplicable, some false)
            | _, _ => (.pendingEvidence, .pendingEvidence, none)
          let deadline : Option Day :=
            f.completeDossierSubmittedDay.bind (fun subDay => freeDaysDeadline subDay 60)
          let timely : Option Bool :=
            match f.authorizationIssuedDay, deadline with
            | some issDay, some due => some (decide (issDay ≤ due))
            | _, _ => none
          let outsideCalendar : Bool := f.completeDossierSubmittedDay.isSome && deadline.isNone
          let st : Art389_390Status :=
            if outsideCalendar then .outsideHolidayCalendar2025_2032
            else
              match optAnd timely (optAnd f.allMandatoryArt389_3ElementsIncluded startOk) with
              | some true => .compliantOrValid
              | some false => .proceduralOrDeadlineBreach
              | none => .needsEvidence
          { status := st
            issuanceDeadline60DaysArt389_1 := if outsideCalendar then .notApplicable else toDateOut deadline
            validityStartDayArt389_4 := startOut
            lastValidDay36MonthsHg56_2 := lastOut
            tacitApprovalAppliesArt389_2 := .no
            refusalAppealForumArt390_2 := .notApplicable
            missingFacts := [] }
    | .exOfficioAmendmentArt389_5_6 =>
        let st : Art389_390Status :=
          match f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment with
          | some true => .compliantOrValid
          | some false => .proceduralOrDeadlineBreach
          | none => .needsEvidence
        { status := st
          issuanceDeadline60DaysArt389_1 := .notApplicable
          validityStartDayArt389_4 := .notApplicable
          lastValidDay36MonthsHg56_2 := .notApplicable
          tacitApprovalAppliesArt389_2 := .no
          refusalAppealForumArt390_2 := .notApplicable
          missingFacts := [] }
    | .amendmentOnRequestArt389_5_7 =>
        let st : Art389_390Status :=
          match f.amendmentRequestCompliantWithHg56_4 with
          | some true => .compliantOrValid
          | some false => .proceduralOrDeadlineBreach
          | none => .needsEvidence
        { status := st
          issuanceDeadline60DaysArt389_1 := .notApplicable
          validityStartDayArt389_4 := .notApplicable
          lastValidDay36MonthsHg56_2 := .notApplicable
          tacitApprovalAppliesArt389_2 := .no
          refusalAppealForumArt390_2 := .notApplicable
          missingFacts := [] }
    | .authorizationRefusalAndAppealArt390_1_2 =>
        let st : Art389_390Status :=
          match f.refusalCommunicatedInWritingWithReasons with
          | some true => .compliantOrValid
          | some false => .proceduralOrDeadlineBreach
          | none => .needsEvidence
        { status := st
          issuanceDeadline60DaysArt389_1 := .notApplicable
          validityStartDayArt389_4 := .notApplicable
          lastValidDay36MonthsHg56_2 := .notApplicable
          tacitApprovalAppliesArt389_2 := .no
          refusalAppealForumArt390_2 := .mfCentralAppealsStructureAdminLitigationArt390_2
          missingFacts := [] }
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        match f.operationKind with
        | .initialIssuanceArt389_1_4 =>
            missingIfNone (.inputFact "f_complete_dossier_submitted_date" []) f.completeDossierSubmittedDay ++
            missingIfNone (.inputFact "f_authorization_issued_date" []) f.authorizationIssuedDay ++
            missingIfNone (.inputFact "f_all_mandatory_art389_3_elements_included" []) f.allMandatoryArt389_3ElementsIncluded ++
            missingIfNone (.inputFact "f_guarantee_proof_submitted_day_art389_4_date" []) f.guaranteeProofSubmittedDayArt389_4 ++
            missingIfNone (.inputFact "f_guarantee_in_approved_amount_and_form_art389_4" []) f.guaranteeInApprovedAmountAndFormArt389_4
        | .exOfficioAmendmentArt389_5_6 =>
            missingIfNone (.inputFact "f_prior_notice_and_reasons_given_before_ex_officio_amendment" []) f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment
        | .amendmentOnRequestArt389_5_7 =>
            missingIfNone (.inputFact "f_amendment_request_compliant_with_hg56_4" []) f.amendmentRequestCompliantWithHg56_4
        | .authorizationRefusalAndAppealArt390_1_2 =>
            missingIfNone (.inputFact "f_refusal_communicated_in_writing_with_reasons" []) f.refusalCommunicatedInWritingWithReasons
      else [] }

/-!
## 6. Core Obligations, Change Deadlines, Monthly Reporting & Declared Locations (`Art. 391(1)-(4)` + `HG pct. 56(4), 58`)
-/

inductive Art391CheckKind where
  | preImportExciseGuaranteeArt391_1
  | identificationChangeNoticeHg56_4_a
  | productTypeChangeAdvanceNoticeHg56_4_b
  | newImportLocationAdvanceNoticeHg56_4_c
  | newDeclaredLocationAdvanceNoticeHg56_4_d
  | monthlyImportReportArt391_3
  | receiptOrDeliveryLocationCheckArt391_4
deriving DecidableEq, Repr

inductive Art391ObligationStatus where
  | compliant
  | nonCompliant
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art391CoreFacts where
  checkKind : Art391CheckKind
  -- Art. 391(1) + Art. 386(1^1)
  guaranteePostedArt391_1 : Option Bool
  exemptAsWarehousekeeperOrConsignorArt386_1_1 : Option Bool
  -- Art. 391(2) + HG pct. 56(4)(a)-(d)
  changeRegisteredDay : Option Day
  plannedOperationDay : Option Day
  amendmentRequestSubmittedDay : Option Day
  criminalRecordCertificatesAttachedHg56_4_a : Option Bool
  -- Art. 391(3) + HG pct. 58(3)
  reportingYear : Option Nat
  reportingMonth : Option Nat
  reportSubmittedDay : Option Day
  -- Art. 391(4)
  locationDeclaredInAuthorizationArt391_4 : Option Bool
deriving DecidableEq, Repr

structure Art391CoreResult where
  status : Art391ObligationStatus
  statutoryDeadline : Art386DateStatus
  submissionTimely : Art386BoolStatus
  receiptAndDeliveryPermittedArt391_4 : Art386BoolStatus
  breachExcludedFromArt393_1_aRevocation : Art386BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 391(1)-(4)` and `HG pct. 56(4)(a)-(d), 58(1)-(3)`:
    - `(1)`: mandatory excise guarantee (exempt for warehousekeepers / registered consignors per
      `Art. 386(1^1)`). A missing guarantee is a breach only once that exemption is ruled out.
    - `(2)` + `HG pct. 56(4)(a)-(d)`: 15 free days after registration (CPF Art. 75 + criminal record
      certificates) for ID changes, at least **60 days** before import for product-type changes, at least
      **15 days** before release for free circulation for new import locations, and at least **30 days**
      before receipt for new declared locations.
    - `(3)` + `HG pct. 58(3)`: monthly centralized import report (`Anexa nr. 19`, paper format) due 15th
      inclusive of following month (CPF Art. 75 adjusted within 2025–2032); **expressly excluded** from
      `Art. 393(1)(a)` revocation (`Art. 393(1)(a)` covers only `Art. 391(1), (2), (4)`). A filing dated
      before the last day of the reported month cannot cover that month and is rejected.
    - `(4)`: strict prohibition on receiving/delivering from undeclared locations. -/
def evalArt391CoreObligationsLocationsAndReporting (f : Art391CoreFacts) : Art391CoreResult :=
  let base : Art391CoreResult :=
    { status := .needsEvidence
      statutoryDeadline := .notApplicable
      submissionTimely := .notApplicable
      receiptAndDeliveryPermittedArt391_4 := .notApplicable
      breachExcludedFromArt393_1_aRevocation :=
        if f.checkKind = .monthlyImportReportArt391_3 then .yes else .no
      missingFacts := [] }
  let invalid : Art391CoreResult :=
    { base with status := .invalidInput, breachExcludedFromArt393_1_aRevocation := .notApplicable }
  let ofCheck : Option Bool → Art391ObligationStatus
    | some true => .compliant
    | some false => .nonCompliant
    | none => .needsEvidence
  let res : Art391CoreResult :=
    match f.checkKind with
    | .preImportExciseGuaranteeArt391_1 =>
        match f.exemptAsWarehousekeeperOrConsignorArt386_1_1, f.guaranteePostedArt391_1 with
        | some true, _ =>
            { base with status := .compliant, breachExcludedFromArt393_1_aRevocation := .notApplicable }
        | _, some true => { base with status := .compliant }
        | some false, some false => { base with status := .nonCompliant }
        | _, _ => base
    | .identificationChangeNoticeHg56_4_a =>
        match f.changeRegisteredDay with
        | none => { base with statutoryDeadline := .pendingEvidence, submissionTimely := .pendingEvidence }
        | some regDay =>
            if precedes f.amendmentRequestSubmittedDay (some regDay) then invalid
            else
              match freeDaysDeadline regDay 15 with
              | none => { base with status := .outsideHolidayCalendar2025_2032 }
              | some due =>
                  match f.amendmentRequestSubmittedDay with
                  | none => { base with statutoryDeadline := .determined due, submissionTimely := .pendingEvidence }
                  | some sub =>
                      let timely := decide (sub ≤ due)
                      { base with
                        status := ofCheck (optAnd (some timely) f.criminalRecordCertificatesAttachedHg56_4_a)
                        statutoryDeadline := .determined due
                        submissionTimely := toBoolOut (some timely) }
    | .productTypeChangeAdvanceNoticeHg56_4_b
    | .newImportLocationAdvanceNoticeHg56_4_c
    | .newDeclaredLocationAdvanceNoticeHg56_4_d =>
        let leadDays : Nat :=
          match f.checkKind with
          | .productTypeChangeAdvanceNoticeHg56_4_b => 60
          | .newImportLocationAdvanceNoticeHg56_4_c => 15
          | _ => 30
        if outsideSupportedDates f.plannedOperationDay then invalid
        else
          let latest : Option Day := f.plannedOperationDay.map (latestAdvanceNoticeDay · leadDays)
          let timely : Option Bool :=
            match f.amendmentRequestSubmittedDay, latest with
            | some sub, some last => some (decide (sub ≤ last))
            | _, _ => none
          { base with
            status := ofCheck timely
            statutoryDeadline := toDateOut latest
            submissionTimely := toBoolOut timely }
    | .monthlyImportReportArt391_3 =>
        match f.reportingYear, f.reportingMonth with
        | some yr, some mo =>
            if mo < 1 || mo > 12 ||
               precedes f.reportSubmittedDay (some (dayOfFollowingMonth (yr : Int) mo 1 - 1)) then invalid
            else
              match unwrapVerdictDay (evalNextWorkingDayVerdict (dayOfFollowingMonth (yr : Int) mo 15)) with
              | none => { base with status := .outsideHolidayCalendar2025_2032 }
              | some due =>
                  let timely : Option Bool := f.reportSubmittedDay.map (fun sub => decide (sub ≤ due))
                  { base with
                    status := ofCheck timely
                    statutoryDeadline := .determined due
                    submissionTimely := toBoolOut timely }
        | _, _ => { base with statutoryDeadline := .pendingEvidence, submissionTimely := .pendingEvidence }
    | .receiptOrDeliveryLocationCheckArt391_4 =>
        { base with
          status := ofCheck f.locationDeclaredInAuthorizationArt391_4
          receiptAndDeliveryPermittedArt391_4 := toBoolOut f.locationDeclaredInAuthorizationArt391_4 }
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        match f.checkKind with
        | .preImportExciseGuaranteeArt391_1 =>
            missingIfNone (.inputFact "f_exempt_as_warehousekeeper_or_consignor_art386_1_1" []) f.exemptAsWarehousekeeperOrConsignorArt386_1_1 ++
            missingIfNone (.inputFact "f_guarantee_posted_art391_1" []) f.guaranteePostedArt391_1
        | .identificationChangeNoticeHg56_4_a =>
            missingIfNone (.inputFact "f_change_registered_date" []) f.changeRegisteredDay ++
            missingIfNone (.inputFact "f_amendment_request_submitted_date" []) f.amendmentRequestSubmittedDay ++
            missingIfNone (.inputFact "f_criminal_record_certificates_attached_hg56_4_a" []) f.criminalRecordCertificatesAttachedHg56_4_a
        | .productTypeChangeAdvanceNoticeHg56_4_b
        | .newImportLocationAdvanceNoticeHg56_4_c
        | .newDeclaredLocationAdvanceNoticeHg56_4_d =>
            missingIfNone (.inputFact "f_planned_operation_date" []) f.plannedOperationDay ++
            missingIfNone (.inputFact "f_amendment_request_submitted_date" []) f.amendmentRequestSubmittedDay
        | .monthlyImportReportArt391_3 =>
            missingIfNone (.inputFact "f_reporting_year" []) f.reportingYear ++
            missingIfNone (.inputFact "f_reporting_month" []) f.reportingMonth ++
            missingIfNone (.inputFact "f_report_submitted_date" []) f.reportSubmittedDay
        | .receiptOrDeliveryLocationCheckArt391_4 =>
            missingIfNone (.inputFact "f_location_declared_in_authorization_art391_4" []) f.locationDeclaredInAuthorizationArt391_4
      else [] }

/-!
## 7. High Fiscal Risk Authorized Importer & 36-Month Cessation (`Art. 391(5)-(9)` + `Art. 367(1^3)`)
-/

inductive Art391HighRiskNotifyingAuthority where
  | commissionArt359_1
  | notApplicable
deriving DecidableEq, Repr

inductive Art391HighRiskStatus where
  | highRiskCompliant
  | highRiskNonCompliant
  | highRiskCeasedAfter36MonthsArt391_9
  | notHighFiscalRisk
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art391HighRiskFacts where
  asOfDay : Day
  -- The 11 active Art. 367(1^3) risk criteria incorporated by Art. 391(7) (pct. 5 is repealed)
  newlyEstablishedOrShareTransferLast12M : Option Bool
  noEconomicActivityLast12M : Option Bool
  inactiveAndReactivatedLast12M : Option Bool
  fiscalDomicileAtLawFirm : Option Bool
  noExciseActivityLast36M : Option Bool
  anafArrearsGuaranteeExecutedLast5Y : Option Bool
  maxTaxReturnDelayDaysLast12M : Option Nat
  instalmentOrRestructuringDefaultLast5Y : Option Bool
  majorityOwnerOrAdminRevokedExciseCompanyLast10Y : Option Bool
  refundRequestedLei : Option Rat
  refundDisallowedByAuditLei : Option Rat
  availableFundsLei : Option Rat
  monthlyExciseImportsLei : Option Rat
  -- Art. 391(5)-(6) obligations
  swornQuantityDeclarationFiledArt391_5 : Option Bool
  exhaustionForeseenArt391_6 : Option Bool
  declaredQuantityExhaustionDay : Option Day
  exhaustionNoticeToAuthorityDay : Option Day
  -- Art. 391(9) 36-month cessation
  firstSwornDeclarationDay : Option Day
  anafArrearsUnderEnforcementDuring36M : Option Bool
deriving DecidableEq, Repr

structure Art391HighRiskResult where
  status : Art391HighRiskStatus
  anyArt367_1_3CriterionTriggered : Art386BoolStatus
  notifyingAuthorityArt391_8 : Art391HighRiskNotifyingAuthority
  exhaustionNoticeLatestDayArt391_6 : Art386DateStatus
  exhaustionNoticeTimelyArt391_6 : Art386BoolStatus
  cessationEligibleFromDayArt391_9 : Art386DateStatus
  highRiskCeasedArt391_9 : Art386BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 391(5)-(9)` and incorporated `Art. 367(1^3)` high fiscal risk criteria for
    authorized importers:
    - Evaluates the 11 active `Art. 367(1^3)` criteria, including tax return delays of **more than 15
      days** (`pct. 7 lit. b)`), a disallowed refund or offset of **at least 25%** of the amount requested
      (`pct. 7 lit. e)`), and available funds **below the level of monthly excisable purchases**
      (`pct. 7 lit. f)`).
    - `Art. 391(5)-(6)`: sworn quantity declaration to territorial customs and notification at least
      **3 calendar days** before the declared quantity is exhausted. The notice is not applicable only
      when the importer states that no exhaustion is foreseen.
    - `Art. 391(8)`: Commission (`Art. 359(1)`) notifies the operator.
    - `Art. 391(9)`: high fiscal risk ceases after **36 consecutive months** (`add36Months firstDeclDay`)
      with no ANAF arrears subject to enforcement under `CPF Art. 157`. The `(5)-(6)` obligations are
      judged only once cessation is ruled out. -/
def evalArt391HighRiskImporterAndCessation (f : Art391HighRiskFacts) : Art391HighRiskResult :=
  let invalid : Art391HighRiskResult :=
    { status := .invalidInput
      anyArt367_1_3CriterionTriggered := .notApplicable
      notifyingAuthorityArt391_8 := .notApplicable
      exhaustionNoticeLatestDayArt391_6 := .notApplicable
      exhaustionNoticeTimelyArt391_6 := .notApplicable
      cessationEligibleFromDayArt391_9 := .notApplicable
      highRiskCeasedArt391_9 := .notApplicable
      missingFacts := [] }
  let negOpt (o : Option Rat) : Bool := match o with | some v => decide (v < 0) | none => false
  let badAmounts : Bool :=
    negOpt f.refundRequestedLei || negOpt f.refundDisallowedByAuditLei ||
    negOpt f.availableFundsLei || negOpt f.monthlyExciseImportsLei ||
    (match f.refundRequestedLei, f.refundDisallowedByAuditLei with
     | some req, some dis => decide (req < dis)
     | _, _ => false)
  let badFacts : Bool :=
    (f.swornQuantityDeclarationFiledArt391_5 == some false && f.firstSwornDeclarationDay.isSome) ||
    (f.exhaustionForeseenArt391_6 == some false && f.declaredQuantityExhaustionDay.isSome)
  let badDates : Bool :=
    precedes (some f.asOfDay) f.firstSwornDeclarationDay ||
    precedes f.declaredQuantityExhaustionDay f.firstSwornDeclarationDay ||
    outsideSupportedDates (some f.asOfDay) ||
    outsideSupportedDates f.firstSwornDeclarationDay ||
    outsideSupportedDates f.declaredQuantityExhaustionDay
  let res : Art391HighRiskResult :=
    if badAmounts || badFacts || badDates then invalid
    else
      let delayCrit : Option Bool := f.maxTaxReturnDelayDaysLast12M.map (fun d => decide (d > 15))
      let refundCrit : Option Bool :=
        match f.refundRequestedLei, f.refundDisallowedByAuditLei with
        | some req, some dis => some (decide (0 < req) && decide (req ≤ dis * 4))
        | some req, none => if req == 0 then some false else none
        | none, _ => none
      let fundsCrit : Option Bool :=
        match f.availableFundsLei, f.monthlyExciseImportsLei with
        | some funds, some imp => some (decide (funds < imp))
        | none, some imp => if imp == 0 then some false else none
        | _, none => none
      let anyCrit : Option Bool :=
        optOr f.newlyEstablishedOrShareTransferLast12M
          (optOr f.noEconomicActivityLast12M
            (optOr f.inactiveAndReactivatedLast12M
              (optOr f.fiscalDomicileAtLawFirm
                (optOr f.noExciseActivityLast36M
                  (optOr f.anafArrearsGuaranteeExecutedLast5Y
                    (optOr delayCrit
                      (optOr f.instalmentOrRestructuringDefaultLast5Y
                        (optOr f.majorityOwnerOrAdminRevokedExciseCompanyLast10Y
                          (optOr refundCrit fundsCrit)))))))))
      match anyCrit with
      | some false =>
          { invalid with status := .notHighFiscalRisk, anyArt367_1_3CriterionTriggered := .no }
      | none =>
          { status := .needsEvidence
            anyArt367_1_3CriterionTriggered := .pendingEvidence
            notifyingAuthorityArt391_8 := .notApplicable
            exhaustionNoticeLatestDayArt391_6 := .pendingEvidence
            exhaustionNoticeTimelyArt391_6 := .pendingEvidence
            cessationEligibleFromDayArt391_9 := .pendingEvidence
            highRiskCeasedArt391_9 := .pendingEvidence
            missingFacts := [] }
      | some true =>
          -- A first declaration date is itself proof that a declaration was filed.
          let filed : Option Bool :=
            if f.firstSwornDeclarationDay.isSome then some true else f.swornQuantityDeclarationFiledArt391_5
          let cessDay : Option Day := f.firstSwornDeclarationDay.map add36Months
          let ceased : Option Bool :=
            if filed == some false then some false
            else
              match cessDay, f.anafArrearsUnderEnforcementDuring36M with
              | some cDay, some hasEnf => some (decide (cDay ≤ f.asOfDay) && !hasEnf)
              | some cDay, none => if f.asOfDay < cDay then some false else none
              | none, some true => some false
              | none, _ => none
          let (exhLatest, exhTimely, exhOk) : Art386DateStatus × Art386BoolStatus × Option Bool :=
            match f.declaredQuantityExhaustionDay, f.exhaustionForeseenArt391_6 with
            | some eDay, _ =>
                let latest := latestAdvanceNoticeDay eDay 3
                let ok : Option Bool := f.exhaustionNoticeToAuthorityDay.map (fun n => decide (n ≤ latest))
                (.determined latest, toBoolOut ok, ok)
            | none, some false => (.notApplicable, .notApplicable, some true)
            | none, _ => (.pendingEvidence, .pendingEvidence, none)
          if ceased == some true then
            { invalid with
              status := .highRiskCeasedAfter36MonthsArt391_9
              anyArt367_1_3CriterionTriggered := .yes
              cessationEligibleFromDayArt391_9 := toDateOut cessDay
              highRiskCeasedArt391_9 := .yes }
          else
            let st : Art391HighRiskStatus :=
              match ceased, optAnd filed exhOk with
              | some false, some true => .highRiskCompliant
              | some false, some false => .highRiskNonCompliant
              | _, _ => .needsEvidence
            { status := st
              anyArt367_1_3CriterionTriggered := .yes
              notifyingAuthorityArt391_8 := .commissionArt359_1
              exhaustionNoticeLatestDayArt391_6 := exhLatest
              exhaustionNoticeTimelyArt391_6 := exhTimely
              cessationEligibleFromDayArt391_9 :=
                if filed == some false then .notApplicable else toDateOut cessDay
              highRiskCeasedArt391_9 := toBoolOut ceased
              missingFacts := [] }
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        if res.anyArt367_1_3CriterionTriggered == .yes then
          (if f.firstSwornDeclarationDay.isNone then
            missingIfNone (.inputFact "f_sworn_quantity_declaration_filed_art391_5" []) f.swornQuantityDeclarationFiledArt391_5
          else []) ++
          (if res.highRiskCeasedArt391_9 == .pendingEvidence then
            missingIfNone (.inputFact "f_first_sworn_declaration_date" []) f.firstSwornDeclarationDay ++
            missingIfNone (.inputFact "f_anaf_arrears_under_enforcement_during36_m" []) f.anafArrearsUnderEnforcementDuring36M
          else []) ++
          (if f.declaredQuantityExhaustionDay.isSome then
            missingIfNone (.inputFact "f_exhaustion_notice_to_authority_date" []) f.exhaustionNoticeToAuthorityDay
          else if f.exhaustionForeseenArt391_6 == some true then
            missingIfNone (.inputFact "f_declared_quantity_exhaustion_date" []) f.declaredQuantityExhaustionDay ++
            missingIfNone (.inputFact "f_exhaustion_notice_to_authority_date" []) f.exhaustionNoticeToAuthorityDay
          else
            missingIfNone (.inputFact "f_exhaustion_foreseen_art391_6" []) f.exhaustionForeseenArt391_6)
        else
          let refundZero : Bool := match f.refundRequestedLei with | some r => decide (r ≤ 0) | none => false
          let importsZero : Bool := match f.monthlyExciseImportsLei with | some r => decide (r ≤ 0) | none => false
          missingIfNone (.inputFact "f_newly_established_or_share_transfer_last12_m" []) f.newlyEstablishedOrShareTransferLast12M ++
          missingIfNone (.inputFact "f_no_economic_activity_last12_m" []) f.noEconomicActivityLast12M ++
          missingIfNone (.inputFact "f_inactive_and_reactivated_last12_m" []) f.inactiveAndReactivatedLast12M ++
          missingIfNone (.inputFact "f_fiscal_domicile_at_law_firm" []) f.fiscalDomicileAtLawFirm ++
          missingIfNone (.inputFact "f_no_excise_activity_last36_m" []) f.noExciseActivityLast36M ++
          missingIfNone (.inputFact "f_anaf_arrears_guarantee_executed_last5_y" []) f.anafArrearsGuaranteeExecutedLast5Y ++
          missingIfNone (.inputFact "f_max_tax_return_delay_days_last12_m" []) f.maxTaxReturnDelayDaysLast12M ++
          missingIfNone (.inputFact "f_instalment_or_restructuring_default_last5_y" []) f.instalmentOrRestructuringDefaultLast5Y ++
          missingIfNone (.inputFact "f_majority_owner_or_admin_revoked_excise_company_last10_y" []) f.majorityOwnerOrAdminRevokedExciseCompanyLast10Y ++
          missingIfNone (.inputFact "f_refund_requested_lei" []) f.refundRequestedLei ++
          (if refundZero then [] else missingIfNone (.inputFact "f_refund_disallowed_by_audit_lei" []) f.refundDisallowedByAuditLei) ++
          (if importsZero then [] else missingIfNone (.inputFact "f_available_funds_lei" []) f.availableFundsLei) ++
          missingIfNone (.inputFact "f_monthly_excise_imports_lei" []) f.monthlyExciseImportsLei
      else [] }

/-!
## 8. Non-Transferability of Authorized Importer Authorization (`Art. 392`)
-/

inductive Art392TransferScenario where
  | attemptedTransferToAnotherPersonArt392
  | unchangedNamedImporterOperating
deriving DecidableEq, Repr

inductive Art392TransferStatus where
  | authorizationRemainsWithNamedHolder
  | transferProhibitedNewAuthorizationRequired
deriving DecidableEq, Repr

structure Art392TransferFacts where
  scenario : Art392TransferScenario
deriving DecidableEq, Repr

structure Art392TransferResult where
  status : Art392TransferStatus
  issuedExclusivelyToNamedImporterArt392 : Art386BoolStatus
  authorizationTransferableArt392 : Art386BoolStatus
deriving DecidableEq, Repr

/-- Evaluates `Art. 392`: authorized importer authorizations are issued exclusively to the named
    authorized importer and are strictly non-transferable. -/
def evalArt392ImporterNonTransferability (f : Art392TransferFacts) : Art392TransferResult :=
  match f.scenario with
  | .unchangedNamedImporterOperating =>
      { status := .authorizationRemainsWithNamedHolder
        issuedExclusivelyToNamedImporterArt392 := .yes
        authorizationTransferableArt392 := .no }
  | .attemptedTransferToAnotherPersonArt392 =>
      { status := .transferProhibitedNewAuthorizationRequired
        issuedExclusivelyToNamedImporterArt392 := .yes
        authorizationTransferableArt392 := .no }

/-!
## 9. Revocation, Mandatory 3-Day High-Risk Revocation, 60-Day Relinquishment, SPV Service & Appeals (`Art. 393(1)-(5)`)
-/

inductive Art393CommunicationChannel where
  | anafSpvElectronicPlatformArt393_1_2_3
  | fiscalDomicileDeliveryCpf47_8_10
  | fiscalDomicileDoorNoticePostingCpf47_9
  | otherUnlistedChannel
deriving DecidableEq, Repr

inductive Art393RevocationMeasure where
  | noneEstablished
  | mandatoryHighRiskRevocation3DaysArt393_1_1
  | revocationArt393_1_a_d
  | voluntarySurrenderRevocationArt393_1_e_2
deriving DecidableEq, Repr

inductive Art393RevocationStatus where
  | revocationEstablished
  | surrenderNoticeNonCompliantArt393_2
  | noRevocationGround
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art393RevocationFacts where
  isHighFiscalRiskImporter : Bool
  -- Art. 393(1^1) mandatory 3-day high-risk revocation
  controlBodyProposedHighRiskRevocation : Option Bool
  breachedArt391_4Or391_5Art393_1_1_a : Option Bool
  exceededDeclaredQuantityArt393_1_1_b : Option Bool
  controlProposalReceivedDay : Option Day
  -- Art. 393(1)(a)-(e) standard revocation
  breachedArt391_1_2Or4Art393_1_a : Option Bool
  anafArrearsOverdueDaysArt393_1_b : Option Nat
  naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt393_1_cd : Option Bool
  voluntarySurrenderRequestedArt393_1_e : Option Bool
  -- Art. 393(2) 60-day advance surrender notice
  surrenderNoticeSubmittedDay : Option Day
  intendedSurrenderEffectiveDay : Option Day
  -- Art. 393(1^2), (3) revocation decision and its communication
  revocationDecisionIssued : Option Bool
  revocationDecisionIssuedDay : Option Day
  communicationChannel : Option Art393CommunicationChannel
  communicationOrDoorPostingDay : Option Day
deriving DecidableEq, Repr

structure Art393RevocationResult where
  status : Art393RevocationStatus
  applicableMeasure : Art393RevocationMeasure
  mandatory3DayDecisionDeadlineArt393_1_1 : Art386DateStatus
  decisionIssuedWithin3DaysArt393_1_1 : Art386BoolStatus
  surrenderNoticeLatestDayArt393_2 : Art386DateStatus
  communicationChannelValidArt393_1_2_3 : Art386BoolStatus
  effectiveFromDayArt393_1_2_3 : Art386DateStatus
  appealForumArt393_4 : Art390AppealForum
  appealSuspendsEffectsArt393_5 : Art386BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 393(1), (1^1), (1^2), (2), (3), (4), (5)`:
    - `(1^1)`: mandatory high-risk revocation within **maximum 3 calendar days** of receiving the control
      body proposal (CPF Art. 75 free days, moved to a working day within 2025–2032) for breach of
      `Art. 391(4)` or `(5)` OR exceeding the declared quantity; takes precedence over `(1)(a)-(e)`,
      which are reached only once it is ruled out.
    - `(1)(a)-(d)`: grounds on which the Commission **may** revoke (`Art. 391(1), (2), (4)` breach
      excluding `(3)` monthly reporting, ANAF arrears strictly `> 30` days, `Art. 364(1)(d)`
      conviction/deferred sentence in Romania or abroad). They take precedence over `(1)(e)` voluntary
      surrender, which is reached only once they are ruled out.
    - `(2)`: relinquishment notice to the Commission at least 60 days before it takes effect.
    - `(1^2), (3)`: the decision takes effect when communicated via ANAF SPV, by fiscal-domicile delivery
      (`CPF Art. 47(8)-(10)`), or by door-notice posting (`CPF Art. 47(9)`, deemed communicated on the
      posting date). Any other channel establishes no effective date.
    - `(4), (5)`: a revocation decision can be challenged at the MF central appeals structure under
      administrative litigation law, and the challenge does not suspend its effects. Both rows are not
      applicable when no ground and no decision exist. -/
def evalArt393ImporterRevocationAndAppeals (f : Art393RevocationFacts) : Art393RevocationResult :=
  let inapplicable : Art393RevocationResult :=
    { status := .noRevocationGround
      applicableMeasure := .noneEstablished
      mandatory3DayDecisionDeadlineArt393_1_1 := .notApplicable
      decisionIssuedWithin3DaysArt393_1_1 := .notApplicable
      surrenderNoticeLatestDayArt393_2 := .notApplicable
      communicationChannelValidArt393_1_2_3 := .notApplicable
      effectiveFromDayArt393_1_2_3 := .notApplicable
      appealForumArt393_4 := .notApplicable
      appealSuspendsEffectsArt393_5 := .notApplicable
      missingFacts := [] }
  let invalid : Art393RevocationResult := { inapplicable with status := .invalidInput }
  let decisionDetails : Bool :=
    f.revocationDecisionIssuedDay.isSome || f.communicationChannel.isSome ||
    f.communicationOrDoorPostingDay.isSome
  let decisionIssued : Option Bool :=
    if decisionDetails then some true else f.revocationDecisionIssued
  let badDecision : Bool :=
    (f.revocationDecisionIssued == some false && decisionDetails) ||
    precedes f.communicationOrDoorPostingDay f.revocationDecisionIssuedDay ||
    outsideSupportedDates f.intendedSurrenderEffectiveDay
  let res : Art393RevocationResult :=
    if badDecision then invalid
    else
      let (chanValid, effOut) : Art386BoolStatus × Art386DateStatus :=
        match decisionIssued, f.communicationChannel with
        | some false, _ => (.notApplicable, .notApplicable)
        | _, some .otherUnlistedChannel => (.no, .notApplicable)
        | _, some _ => (.yes, toDateOut f.communicationOrDoorPostingDay)
        | _, none => (.pendingEvidence, .pendingEvidence)
      let base : Art393RevocationResult :=
        { inapplicable with
          status := .needsEvidence
          communicationChannelValidArt393_1_2_3 := chanValid
          effectiveFromDayArt393_1_2_3 := effOut
          appealForumArt393_4 := .mfCentralAppealsStructureAdminLitigationArt390_2
          appealSuspendsEffectsArt393_5 := .no }
      let hrTrig : Option Bool :=
        if !f.isHighFiscalRiskImporter then some false
        else
          optAnd f.controlBodyProposedHighRiskRevocation
            (optOr f.breachedArt391_4Or391_5Art393_1_1_a f.exceededDeclaredQuantityArt393_1_1_b)
      let arrears30Trig : Option Bool := f.anafArrearsOverdueDaysArt393_1_b.map (fun d => decide (d > 30))
      let stdGround : Option Bool :=
        optOr f.breachedArt391_1_2Or4Art393_1_a
          (optOr arrears30Trig f.naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt393_1_cd)
      match hrTrig, stdGround, f.voluntarySurrenderRequestedArt393_1_e with
      | some true, _, _ =>
          let mandatory : Art393RevocationResult :=
            { base with
              status := .revocationEstablished
              applicableMeasure := .mandatoryHighRiskRevocation3DaysArt393_1_1 }
          if precedes f.revocationDecisionIssuedDay f.controlProposalReceivedDay ||
             precedes f.communicationOrDoorPostingDay f.controlProposalReceivedDay then invalid
          else
            match f.controlProposalReceivedDay with
            | none =>
                { mandatory with
                  mandatory3DayDecisionDeadlineArt393_1_1 := .pendingEvidence
                  decisionIssuedWithin3DaysArt393_1_1 := .pendingEvidence }
            | some pDay =>
                match freeDaysDeadline pDay 3 with
                | none => { mandatory with status := .outsideHolidayCalendar2025_2032 }
                | some due =>
                    { mandatory with
                      mandatory3DayDecisionDeadlineArt393_1_1 := .determined due
                      decisionIssuedWithin3DaysArt393_1_1 :=
                        if decisionIssued == some false then .notApplicable
                        else toBoolOut (f.revocationDecisionIssuedDay.map (fun d => decide (d ≤ due))) }
      | some false, some true, _ =>
          { base with status := .revocationEstablished, applicableMeasure := .revocationArt393_1_a_d }
      | some false, some false, some true =>
          if precedes f.revocationDecisionIssuedDay f.surrenderNoticeSubmittedDay then invalid
          else
            let latest : Option Day := f.intendedSurrenderEffectiveDay.map (latestAdvanceNoticeDay · 60)
            let st : Art393RevocationStatus :=
              match f.surrenderNoticeSubmittedDay, latest with
              | some sub, some last =>
                  if sub ≤ last then .revocationEstablished else .surrenderNoticeNonCompliantArt393_2
              | _, _ => .needsEvidence
            { base with
              status := st
              applicableMeasure := .voluntarySurrenderRevocationArt393_1_e_2
              surrenderNoticeLatestDayArt393_2 := toDateOut latest }
      | some false, some false, some false =>
          -- A decision issued without a statutory ground still has effects and can still be challenged.
          if decisionIssued == some true then { base with status := .noRevocationGround } else inapplicable
      | _, _, _ => base
  { res with
    missingFacts :=
      if res.status == .invalidInput || res.status == .noRevocationGround then []
      else if res.status == .needsEvidence then
        let mandatory : List FactKey :=
          if f.isHighFiscalRiskImporter && f.controlBodyProposedHighRiskRevocation != some false then
            if f.breachedArt391_4Or391_5Art393_1_1_a == some true ||
                f.exceededDeclaredQuantityArt393_1_1_b == some true then
              missingIfNone (.inputFact "f_control_body_proposed_high_risk_revocation" []) f.controlBodyProposedHighRiskRevocation
            else if f.breachedArt391_4Or391_5Art393_1_1_a.isNone ||
                f.exceededDeclaredQuantityArt393_1_1_b.isNone then
              missingIfNone (.inputFact "f_control_body_proposed_high_risk_revocation" []) f.controlBodyProposedHighRiskRevocation ++
              missingIfNone (.inputFact "f_breached_art391_4_or391_5_art393_1_1_a" []) f.breachedArt391_4Or391_5Art393_1_1_a ++
              missingIfNone (.inputFact "f_exceeded_declared_quantity_art393_1_1_b" []) f.exceededDeclaredQuantityArt393_1_1_b
            else []
          else []
        if !mandatory.isEmpty then mandatory
        else
          missingIfNone (.inputFact "f_breached_art391_1_2_or4_art393_1_a" []) f.breachedArt391_1_2Or4Art393_1_a ++
          missingIfNone (.inputFact "f_anaf_arrears_overdue_days_art393_1_b" []) f.anafArrearsOverdueDaysArt393_1_b ++
          missingIfNone (.inputFact "f_natural_or_legal_or_admin_art364_1_d_conviction_or_deferred_art393_1_cd" []) f.naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt393_1_cd ++
          missingIfNone (.inputFact "f_voluntary_surrender_requested_art393_1_e" []) f.voluntarySurrenderRequestedArt393_1_e ++
          (if f.voluntarySurrenderRequestedArt393_1_e == some true then
            missingIfNone (.inputFact "f_intended_surrender_effective_date" []) f.intendedSurrenderEffectiveDay ++
            missingIfNone (.inputFact "f_surrender_notice_submitted_date" []) f.surrenderNoticeSubmittedDay
          else [])
      else
        (if res.mandatory3DayDecisionDeadlineArt393_1_1 == .pendingEvidence then
          missingIfNone (.inputFact "f_control_proposal_received_date" []) f.controlProposalReceivedDay
        else []) ++
        (if f.revocationDecisionIssued.isNone && !decisionDetails then
          [.inputFact "f_revocation_decision_issued" []]
        else
          (if res.decisionIssuedWithin3DaysArt393_1_1 == .pendingEvidence then
            missingIfNone (.inputFact "f_revocation_decision_issued_date" []) f.revocationDecisionIssuedDay
          else []) ++
          (if res.communicationChannelValidArt393_1_2_3 == .pendingEvidence then
            missingIfNone (.inputFact "f_communication_channel" []) f.communicationChannel
          else []) ++
          (if res.effectiveFromDayArt393_1_2_3 == .pendingEvidence then
            missingIfNone (.inputFact "f_communication_or_door_posting_date" []) f.communicationOrDoorPostingDay
          else [])) }

/-!
## 10. Universal Kernel-Checked Statutory Invariants & Boundary Proofs
-/

/-- **Universal Theorem (`Art. 386(1^1)`)**: Economic operators holding authorized warehousekeeper
    and/or registered consignor status NEVER require authorized importer authorization under `Art. 386(1)`. -/
theorem art386_1_1_warehousekeeper_or_consignor_exempt_from_importer_auth (f : Art386_387Facts)
    (hEx : f.holdsWarehousekeeperOrConsignorStatusArt386_1_1 = some true) :
    (evalArt386And387ImporterScopeExemptionAndMarking f).importerAuthorizationRequiredArt386_1 = .no := by
  cases f with
  | mk cat imp ex auth form marking =>
      simp only at hEx
      subst hEx
      cases cat <;> cases imp with
      | none => simp [evalArt386And387ImporterScopeExemptionAndMarking]
      | some b => cases b <;> simp [evalArt386And387ImporterScopeExemptionAndMarking]

/-- **Universal Theorem (`Art. 388(3)`)**: An authorized importer application declaring zero receiving
    and dispatch locations (`numberOfDeclaredLocations = 0`) is ALWAYS rejected (when arrears are non-negative). -/
theorem art388_3_zero_locations_always_rejected (f : Art388ConditionsFacts)
    (hZero : f.numberOfDeclaredLocations = 0)
    (hNotNeg : match f.anafTaxArrearsLeiArt388_4_d with | some a => ¬ (a < 0) | none => True) :
    (evalArt388ImporterAuthorizationConditions f).status = .rejectedMissingLocationOrOnrcRegistrationArt388_3 ∧
    (evalArt388ImporterAuthorizationConditions f).authorizationEligibleArt388 = .no := by
  unfold evalArt388ImporterAuthorizationConditions
  cases hA : f.anafTaxArrearsLeiArt388_4_d with
  | none =>
      simp [hZero, optAnd, toBoolOut]
  | some a =>
      rw [hA] at hNotNeg
      simp [hZero, hNotNeg, optAnd, toBoolOut]

/-- **Universal Theorem (`Art. 388(4)(d)`)**: Positive ANAF tax arrears ALWAYS disqualify authorized
    importer authorization. -/
theorem art388_4_d_positive_anaf_arrears_disqualifies (f : Art388ConditionsFacts) (a : Rat)
    (hArr : f.anafTaxArrearsLeiArt388_4_d = some a)
    (hNotNeg : ¬ (a < 0)) (hNeZero : a ≠ 0) :
    (evalArt388ImporterAuthorizationConditions f).authorizationEligibleArt388 = .no := by
  have hOptAndFalse : ∀ x : Option Bool, optAnd x (some false) = some false := by
    intro x
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  unfold evalArt388ImporterAuthorizationConditions
  simp [hArr, hNotNeg, hNeZero, hOptAndFalse, toBoolOut]

/-- **Universal Theorem (`Art. 389(2)`)**: Tacit approval NEVER applies to authorized importer
    authorization procedures. -/
theorem art389_2_tacit_approval_never_applies (f : Art389_390LifecycleFacts) :
    (evalArt389And390ImporterIssuanceAmendmentAndRefusal f).tacitApprovalAppliesArt389_2 = .no := by
  unfold evalArt389And390ImporterIssuanceAmendmentAndRefusal
  dsimp only
  repeat (first | rfl | split)

/-- **Universal Theorem (`Art. 392`)**: Authorized importer authorizations are issued exclusively
    to named holders and are NEVER transferable. -/
theorem art392_authorization_never_transferable (f : Art392TransferFacts) :
    (evalArt392ImporterNonTransferability f).issuedExclusivelyToNamedImporterArt392 = .yes ∧
    (evalArt392ImporterNonTransferability f).authorizationTransferableArt392 = .no := by
  cases f with
  | mk s => cases s <;> decide

/-- **Universal Theorem (`Art. 388(4)(c)`)**: An administrator's incapacity, conviction or deferred
    sentence ALWAYS disqualifies a legal person, whatever is known about the entity itself. -/
theorem art388_4_c_any_administrator_bar_disqualifies (f : Art388ConditionsFacts)
    (incapacitated convicted adminIncapacitated adminConvicted : Option Bool)
    (hForm : f.applicantLegalForm =
      .legalPersonArt388_4_c incapacitated convicted adminIncapacitated adminConvicted)
    (hBar : adminIncapacitated = some true ∨ adminConvicted = some true)
    (hNotNeg : ∀ a, f.anafTaxArrearsLeiArt388_4_d = some a → ¬ (a < 0)) :
    (evalArt388ImporterAuthorizationConditions f).authorizationEligibleArt388 = .no := by
  have hOrTrue : ∀ x : Option Bool, optOr x (some true) = some true := by
    intro x; rcases x with _ | _ | _ <;> rfl
  have hAndFalse : ∀ x : Option Bool, optAnd x (some false) = some false := by
    intro x; rcases x with _ | _ | _ <;> rfl
  have hFalseAnd : ∀ x : Option Bool, optAnd (some false) x = some false := by
    intro x; rcases x with _ | _ | _ <;> rfl
  have hTrueOr : ∀ x : Option Bool, optOr (some true) x = some true := by
    intro x; rcases x with _ | _ | _ <;> rfl
  have hB : capacityOrRecordBar f.applicantLegalForm = some true := by
    rw [hForm]
    rcases hBar with h | h <;> subst h <;> simp [capacityOrRecordBar, hOrTrue, hTrueOr]
  unfold evalArt388ImporterAuthorizationConditions
  cases hA : f.anafTaxArrearsLeiArt388_4_d with
  | none => simp [hB, hAndFalse, hFalseAnd, toBoolOut]
  | some a => simp [hB, hNotNeg a hA, hAndFalse, hFalseAnd, toBoolOut]

/-- **Universal Theorem (`Art. 393(5)`)**: Challenging a revocation decision NEVER suspends its effects. -/
theorem art393_5_appeal_never_suspends_revocation (f : Art393RevocationFacts) :
    (evalArt393ImporterRevocationAndAppeals f).appealSuspendsEffectsArt393_5 ≠ .yes := by
  unfold evalArt393ImporterRevocationAndAppeals
  dsimp only
  repeat (first | exact Art386BoolStatus.noConfusion | split)

/-- **Universal Theorem (`Art. 393(5)`)**: Whenever a revocation ground is established, the answer is an
    explicit no rather than an inapplicable row. -/
theorem art393_5_established_revocation_is_not_suspended (f : Art393RevocationFacts)
    (hSt : (evalArt393ImporterRevocationAndAppeals f).status = .revocationEstablished) :
    (evalArt393ImporterRevocationAndAppeals f).appealSuspendsEffectsArt393_5 = .no := by
  revert hSt
  unfold evalArt393ImporterRevocationAndAppeals
  dsimp only
  repeat (first | exact fun _ => rfl | exact fun h => Art393RevocationStatus.noConfusion h | split)

/-- **Universal Theorem (`Art. 393(1^2), (3)`)**: A communication channel the law does not list NEVER
    establishes an effective date. -/
theorem art393_3_unlisted_channel_has_no_effective_date (f : Art393RevocationFacts) (d : Day)
    (hCh : f.communicationChannel = some .otherUnlistedChannel) :
    (evalArt393ImporterRevocationAndAppeals f).effectiveFromDayArt393_1_2_3 ≠ .determined d := by
  unfold evalArt393ImporterRevocationAndAppeals
  simp only [hCh, Option.isSome_some, Bool.or_true, Bool.true_or, ite_true]
  repeat (first | exact Art386DateStatus.noConfusion | split)

/-- A notice `n` days ahead leaves `n` full days between its latest filing day and the event. -/
theorem latest_advance_notice_leaves_full_days (eventDay : Day) (n : Nat) :
    eventDay - latestAdvanceNoticeDay eventDay n - 1 = (n : Int) := by
  simp only [latestAdvanceNoticeDay, Day] at *
  omega

private def noRiskFacts (requested disallowed funds purchases : Rat) : Art391HighRiskFacts := {
  asOfDay := ymd 2026 6 1
  newlyEstablishedOrShareTransferLast12M := some false
  noEconomicActivityLast12M := some false
  inactiveAndReactivatedLast12M := some false
  fiscalDomicileAtLawFirm := some false
  noExciseActivityLast36M := some false
  anafArrearsGuaranteeExecutedLast5Y := some false
  maxTaxReturnDelayDaysLast12M := some 15
  instalmentOrRestructuringDefaultLast5Y := some false
  majorityOwnerOrAdminRevokedExciseCompanyLast10Y := some false
  refundRequestedLei := some requested
  refundDisallowedByAuditLei := some disallowed
  availableFundsLei := some funds
  monthlyExciseImportsLei := some purchases
  swornQuantityDeclarationFiledArt391_5 := none
  exhaustionForeseenArt391_6 := none
  declaredQuantityExhaustionDay := none
  exhaustionNoticeToAuthorityDay := none
  firstSwornDeclarationDay := none
  anafArrearsUnderEnforcementDuring36M := none }

/-- Kernel-checked `Art. 367(1^3)` thresholds applied through `Art. 391(7)`: the 25% refund criterion
    includes exactly 25%, funds must reach the full monthly purchases, and a disallowed amount above the
    requested amount is rejected. -/
theorem art391_7_risk_threshold_boundaries :
    let risk (requested disallowed funds purchases : Rat) :=
      (evalArt391HighRiskImporterAndCessation (noRiskFacts requested disallowed funds purchases)).status
    risk 100000 24999 1000000 1000000 = .notHighFiscalRisk ∧
    risk 100000 25000 1000000 1000000 = .needsEvidence ∧
    risk 0 0 999999 1000000 = .needsEvidence ∧
    risk 0 0 200000 1000000 = .needsEvidence ∧
    risk 0 50000 1000000 1000000 = .invalidInput := by
  decide +kernel

/-- Kernel-checked boundary regression proofs across `Art. 386`–`393` and `HG pct. 54`–`58`:
    - `Art. 389(1),(4)` + `HG pct. 56(2)`: 60 free days from `2026-06-16` fall on Sunday `2026-08-16` and
      move to `2026-08-17`; validity runs from `2026-07-01` through `2029-06-30` inclusive.
    - `Art. 391(2)-(4)` + `HG pct. 56(4)(b)`: 60 full days before `2026-09-01` end the filing window on
      `2026-07-02`; Feb 2026 monthly report rolling `2026-03-15 -> 2026-03-16` and excluded from
      `Art. 393(1)(a)` revocation.
    - `Art. 391(9)`: 36-month high-risk cessation.
    - `Art. 393(1^1)`: mandatory 3-calendar-day high-risk revocation takes precedence over
      standard/surrender grounds; a proposal of `2026-06-03` rolls `2026-06-07 -> 2026-06-08`. -/
theorem art386_393s1_boundary_checks :
    let iss36m := evalArt389And390ImporterIssuanceAmendmentAndRefusal {
      operationKind := .initialIssuanceArt389_1_4
      completeDossierSubmittedDay := some (ymd 2026 6 16)
      authorizationIssuedDay := some (ymd 2026 6 18)
      allMandatoryArt389_3ElementsIncluded := some true
      guaranteeProofSubmittedDayArt389_4 := some (ymd 2026 6 20)
      guaranteeInApprovedAmountAndFormArt389_4 := some true
      priorNoticeAndReasonsGivenBeforeExOfficioAmendment := none
      amendmentRequestCompliantWithHg56_4 := none
      refusalCommunicatedInWritingWithReasons := none
    }
    let prod60 (sub : Day) := evalArt391CoreObligationsLocationsAndReporting {
      checkKind := .productTypeChangeAdvanceNoticeHg56_4_b
      guaranteePostedArt391_1 := none
      exemptAsWarehousekeeperOrConsignorArt386_1_1 := none
      changeRegisteredDay := none
      plannedOperationDay := some (ymd 2026 9 1)
      amendmentRequestSubmittedDay := some sub
      criminalRecordCertificatesAttachedHg56_4_a := none
      reportingYear := none
      reportingMonth := none
      reportSubmittedDay := none
      locationDeclaredInAuthorizationArt391_4 := none
    }
    let febRep := evalArt391CoreObligationsLocationsAndReporting {
      checkKind := .monthlyImportReportArt391_3
      guaranteePostedArt391_1 := none
      exemptAsWarehousekeeperOrConsignorArt386_1_1 := none
      changeRegisteredDay := none
      plannedOperationDay := none
      amendmentRequestSubmittedDay := none
      criminalRecordCertificatesAttachedHg56_4_a := none
      reportingYear := some 2026
      reportingMonth := some 2
      reportSubmittedDay := some (ymd 2026 3 16)
      locationDeclaredInAuthorizationArt391_4 := none
    }
    let hrCeased := evalArt391HighRiskImporterAndCessation {
      noRiskFacts 0 0 0 0 with
      asOfDay := ymd 2029 4 1
      fiscalDomicileAtLawFirm := some true
      firstSwornDeclarationDay := some (ymd 2026 4 1)
      anafArrearsUnderEnforcementDuring36M := some false
    }
    let hrRev3d := evalArt393ImporterRevocationAndAppeals {
      isHighFiscalRiskImporter := true
      controlBodyProposedHighRiskRevocation := some true
      breachedArt391_4Or391_5Art393_1_1_a := some false
      exceededDeclaredQuantityArt393_1_1_b := some true
      controlProposalReceivedDay := some (ymd 2026 6 3)
      breachedArt391_1_2Or4Art393_1_a := some true
      anafArrearsOverdueDaysArt393_1_b := some 0
      naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt393_1_cd := some false
      voluntarySurrenderRequestedArt393_1_e := some true
      surrenderNoticeSubmittedDay := none
      intendedSurrenderEffectiveDay := none
      revocationDecisionIssued := none
      revocationDecisionIssuedDay := some (ymd 2026 6 8)
      communicationChannel := some .fiscalDomicileDoorNoticePostingCpf47_9
      communicationOrDoorPostingDay := some (ymd 2026 6 9)
    }
    iss36m.status = .compliantOrValid ∧
    iss36m.issuanceDeadline60DaysArt389_1 = .determined (ymd 2026 8 17) ∧
    iss36m.validityStartDayArt389_4 = .determined (ymd 2026 7 1) ∧
    iss36m.lastValidDay36MonthsHg56_2 = .determined (ymd 2029 6 30) ∧
    (prod60 (ymd 2026 7 2)).status = .compliant ∧
    (prod60 (ymd 2026 7 3)).status = .nonCompliant ∧
    (prod60 (ymd 2026 7 3)).statutoryDeadline = .determined (ymd 2026 7 2) ∧
    febRep.status = .compliant ∧
    febRep.statutoryDeadline = .determined (ymd 2026 3 16) ∧
    febRep.breachExcludedFromArt393_1_aRevocation = .yes ∧
    hrCeased.status = .highRiskCeasedAfter36MonthsArt391_9 ∧
    hrCeased.highRiskCeasedArt391_9 = .yes ∧
    hrRev3d.status = .revocationEstablished ∧
    hrRev3d.applicableMeasure = .mandatoryHighRiskRevocation3DaysArt393_1_1 ∧
    hrRev3d.mandatory3DayDecisionDeadlineArt393_1_1 = .determined (ymd 2026 6 8) ∧
    hrRev3d.decisionIssuedWithin3DaysArt393_1_1 = .yes ∧
    hrRev3d.effectiveFromDayArt393_1_2_3 = .determined (ymd 2026 6 9) ∧
    hrRev3d.appealSuspendsEffectsArt393_5 = .no := by
  decide +kernel

theorem art386_393s1_missing_facts_checks :
    let markingMissing := evalArt386And387ImporterScopeExemptionAndMarking {
      productCategory := .art435_3ExcisableProductsAlcoholTobaccoOrListedEnergy
      intendsToImport := some true
      holdsWarehousekeeperOrConsignorStatusArt386_1_1 := some false
      holdsValidCommissionAuthorizationArt387_1 := some true
      applicationFiledInHgAnnex20FormArt387_2 := some true
      productsSubjectToMarkingArt421 := none
    }
    let condMissing := evalArt388ImporterAuthorizationConditions {
      applicantLegalForm := .naturalPersonArt388_4_b none (some false)
      numberOfDeclaredLocations := 2
      multiLocationDeclarationAttachedArt388_2 := none
      onrcRegistrationProofForAllLocationsArt388_1_2 := some true
      hgAnnex20DocumentsSubmittedArt388_4_a := some true
      anafTaxArrearsLeiArt388_4_d := some 0
    }
    let revCommMissing := evalArt393ImporterRevocationAndAppeals {
      isHighFiscalRiskImporter := false
      controlBodyProposedHighRiskRevocation := none
      breachedArt391_4Or391_5Art393_1_1_a := none
      exceededDeclaredQuantityArt393_1_1_b := none
      controlProposalReceivedDay := none
      breachedArt391_1_2Or4Art393_1_a := some true
      anafArrearsOverdueDaysArt393_1_b := none
      naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt393_1_cd := none
      voluntarySurrenderRequestedArt393_1_e := none
      surrenderNoticeSubmittedDay := none
      intendedSurrenderEffectiveDay := none
      revocationDecisionIssued := none
      revocationDecisionIssuedDay := none
      communicationChannel := none
      communicationOrDoorPostingDay := none
    }
    markingMissing.status = .activityPermittedCompliant ∧
    markingMissing.missingFacts = [.inputFact "f_products_subject_to_marking_art421" []] ∧
    condMissing.missingFacts = [
      .inputFact "f_multi_location_declaration_attached_art388_2" [],
      .inputFact "f_applicant_legal_form_natural_person_art388_4_b_person_incapacitated" []
    ] ∧
    revCommMissing.status = .revocationEstablished ∧
    revCommMissing.missingFacts = [.inputFact "f_revocation_decision_issued" []] := by
  decide +kernel

end RoFiscal.Articles.Art386_393s1
