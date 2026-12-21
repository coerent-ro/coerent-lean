-- ABOUTME: Implements Fiscal Code Arts. 370-377 (Titlul VIII Section 10: registered consignee general rules, occasional authorization, authorization conditions, issuance/validity/amendments, refusals, obligations, high fiscal risk, non-transferability, and revocation).
-- ABOUTME: Pins all 36 active statutory leaves against RoFiscal.Generated.CF.T09.tree with CPF Art. 75 holiday-adjusted deadlines (2025-2032 guard), pending-vs-inapplicable outcomes, and universal kernel-checked Lean proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art370_377

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 36 active leaves of Fiscal Code Arts. 370 (2), 371 (3), 372 (4), 373 (8), 374 (2), 375 (9),
376 (2), and 377 (6; para 300 repealed) from the 10 Dec 2026 snapshot pinned and kernel-verified
against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art370_377Cites : List Cite := [
  -- Art. 370 (2 active leaves)
  { art := 37000, para := 100, textSha := 0xabf088319116b640f708361071f906c3fdea799e22502094887276d941c16704 }, -- Art. 370(1)
  { art := 37000, para := 200, textSha := 0x7c592aaf176fc657ee57fa77c3f11fed74bc49cf4ed60bfc80dcf350563615da }, -- Art. 370(2)
  -- Art. 371 (3 active leaves)
  { art := 37100, para := 100, textSha := 0xfa4a5d51500dedcd9db5611055667fc8c452bea48c6bd09c42430f24c5e94960 }, -- Art. 371(1)
  { art := 37100, para := 200, textSha := 0x29344fa2f1eb751c85468d5751b070d5f43b8449b500b3c20199bbca4ec336b8 }, -- Art. 371(2)
  { art := 37100, para := 300, textSha := 0xa051c9894d3cb4c1b6d5f1a77540b02104b5ea69e53c7555fd08f2f3512a3a64 }, -- Art. 371(3)
  -- Art. 372 (4 active leaves)
  { art := 37200, para := 100, textSha := 0xad1c23c14b79c85d6c02a7ef1979fc0cb663fcc9d0c6a70c638a35ed8867e048 }, -- Art. 372(1)
  { art := 37200, para := 200, textSha := 0x96cf5e3d5c388ede21c212f406582302b297fd739699ca6fee9b124351aab553 }, -- Art. 372(2)
  { art := 37200, para := 300, textSha := 0x48827c7c810d0537d7fc7f5dfe369cc43d2bf9103982db4d71348217846b8ffe }, -- Art. 372(3)
  { art := 37200, para := 400, textSha := 0x07effaec4573e144924cae19bc168745461bf37090a142636d12af5b23c77083 }, -- Art. 372(4)
  -- Art. 373 (8 active leaves)
  { art := 37300, para := 100, textSha := 0x73d1d751623823611ad41688bd3ccb41fff85a63c446129e2080672bfaac44c8 }, -- Art. 373(1)
  { art := 37300, para := 200, textSha := 0x41c3a317138040f975308bb50f5f5cf63ae7cd570b37268967551b785dbec217 }, -- Art. 373(2)
  { art := 37300, para := 300, textSha := 0xacf3892d3838d7a006cbf43620520344699a5fda054e472a4c65e222a7480a77 }, -- Art. 373(3)
  { art := 37300, para := 400, textSha := 0x23e7388c8cb3d19ef07853df467fb9b806b4cea78f16ecf85d1f8ca82fba1871 }, -- Art. 373(4)
  { art := 37300, para := 500, textSha := 0xc47e4d6efa39b7994f884aceb06e5c523c22a57bd3db51c6165a2cd3445b6eaf }, -- Art. 373(5)
  { art := 37300, para := 600, textSha := 0xe362942a4927aaa6e23e3fb8ce62cc1d9ceeee6ae2a6f82dc35b8bb93bd97972 }, -- Art. 373(6)
  { art := 37300, para := 700, textSha := 0xc0181bc6c780f24ad9ff1ec010addddb97ac86184b22f712a884ee0fd73ef118 }, -- Art. 373(7)
  { art := 37300, para := 800, textSha := 0x8329039f63cc82b1aa405af570e1d65a7b05c162de8a474bf2ed503b9d42f4f2 }, -- Art. 373(8)
  -- Art. 374 (2 active leaves)
  { art := 37400, para := 100, textSha := 0x359a61cd66a89b7d4e2625a77f95a3dd8502854614b94ae886d216557780febe }, -- Art. 374(1)
  { art := 37400, para := 200, textSha := 0xaabd3e0cfeb11b39fd15a5ab11f84ec8191da6a3f2fecb7f85d9d59f001df725 }, -- Art. 374(2)
  -- Art. 375 (9 active leaves)
  { art := 37500, para := 100, textSha := 0x10222f012e20cd078db7815269d877cec45d0433ca9fdd6cc5d54189d4fedafc }, -- Art. 375(1)
  { art := 37500, para := 101, textSha := 0xd941fe3525327015741ba19bf10151806081b82c074c41f5e527a4ae9c86957c }, -- Art. 375(1^1)
  { art := 37500, para := 102, textSha := 0x8b9d333a4f4482b5a33a466fd1ac85fece43d203a726ca0926fe3f75814924bc }, -- Art. 375(1^2)
  { art := 37500, para := 103, textSha := 0x9f020ee87a0b8a1f9d5a4780ddaf5340b58d79b7a3b36de67503e5e64d8d38f9 }, -- Art. 375(1^3)
  { art := 37500, para := 104, textSha := 0x057141836f8fa14fadf4a936e08d0fef93641cd1bc7312dcbed59be681792e88 }, -- Art. 375(1^4)
  { art := 37500, para := 105, textSha := 0x7ebff6c15fa92d20ffa32cb577ab29cb68ae856c44af3837b33b447f860630ab }, -- Art. 375(1^5)
  { art := 37500, para := 106, textSha := 0x1d43fe25a6bffc4cd957b0955eecb70b7acbceddc663792f77edf5bfd6dde320 }, -- Art. 375(1^6)
  { art := 37500, para := 200, textSha := 0x0842742106c56dda0a291e92fb7e40366a32c72789e65510cbc3abb4a6573cb9 }, -- Art. 375(2)
  { art := 37500, para := 300, textSha := 0x1cd200913d02bfc0fd09ab9c4336c0523ea8c7d3c84c53a4bc62ada896fc459a }, -- Art. 375(3)
  -- Art. 376 (2 active leaves)
  { art := 37600, para := 100, textSha := 0x00ac97e7f7fcd0af8de8ad5eb455605355a7cb9ed751933faaf37d09ed9dabb1 }, -- Art. 376(1)
  { art := 37600, para := 200, textSha := 0xd6456f91ff26182ea1259f9823432aa454856708699b39da635cebe6b50ea74d }, -- Art. 376(2)
  -- Art. 377 (6 active leaves; para 300 repealed)
  { art := 37700, para := 100, textSha := 0xec425118cbca73807ef20855b251cfbe3b60594d57c9420499489bef1babeffe }, -- Art. 377(1)
  { art := 37700, para := 101, textSha := 0xe72cdf7e067ab1bf6baf3b2dad11c403c333ce61478ab6b1b3b859ceb1ec4e9c }, -- Art. 377(1^1)
  { art := 37700, para := 102, textSha := 0xb4fa6277ea22cfabae1bcb7cc879313f4dfe4e384a1817453dc876de728a5888 }, -- Art. 377(1^2)
  { art := 37700, para := 200, textSha := 0x43d6b1c41bc749202ee5734760a65bd56519778014c9191b2df299c265303549 }, -- Art. 377(2)
  { art := 37700, para := 400, textSha := 0xca9270f0c88e49740086d5fac404cbe2da3c7f384c6d057dcdec10a62e73adaf }, -- Art. 377(4)
  { art := 37700, para := 500, textSha := 0xa96ebb0412eea7eef6d96a8ea30b07dd3289b685df26cc67e3c9997fa481558d }  -- Art. 377(5)
]

theorem art370_377_cites_count : art370_377Cites.length = 36 := by
  decide +kernel

theorem art370_377_cites_fresh :
    art370_377Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art370_377_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 37600, para := 100, textSha := 0x00ac97e7f7fcd0af8de8ad5eb455605355a7cb9ed751933faaf37d09ed9dabb1 ^^^ 1 } = false := by
  decide +kernel

/-!
## 2. Shared Outcomes (Separating Pending Evidence from Inapplicable) & Calendar Helpers
-/

/-- Four-state boolean outcome separating unresolved missing facts (`pendingEvidence`) from
    genuinely inapplicable conditions (`notApplicable`). -/
inductive Art370BoolStatus where
  | yes
  | no
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact calendar date outcome separating determined dates from pending evidence and inapplicable rows. -/
inductive Art370DateStatus where
  | determined (day : Day)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

private def toBoolOut : Option Bool → Art370BoolStatus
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

private def addMonths (d : Day) (months : Nat) : Day :=
  let (y, m, dom) := Core.dayToYmd d
  let totalM := (m - 1) + months
  let newY := y + ((totalM / 12 : Nat) : Int)
  let newM := (totalM % 12) + 1
  let maxDom := daysInMonth newY newM
  let newDom := if dom ≤ maxDom then dom else maxDom
  ymd newY newM newDom

private def unwrapVerdictDay : Verdict Day → Option Day
  | .value d => some d
  | _ => none

private def precedes (a b : Option Day) : Bool :=
  match a, b with
  | some x, some y => decide (x < y)
  | _, _ => false

/-- CPF Art. 75 and CPC Art. 181(1) point 2 exclude both endpoints for terms in days. -/
private def freeDayDeadline (start : Day) (days : Nat) : Option Day :=
  unwrapVerdictDay (evalNextWorkingDayVerdict (start + days + 1))

private def dayOfFollowingMonth (year : Int) (month : Nat) (dom : Nat) : Day :=
  if month == 12 then ymd (year + 1) 1 dom
  else ymd year (month + 1) dom

/-!
## 3. Registered Consignee Scope, Prohibited Suspended Activities & Occasional Authorization (`Art. 370(1)-(2), 371(1)-(3)` + `HG pct. 42, 43(4)`)
-/

inductive Art370ConsigneeMode where
  | standardRegisteredConsigneeArt371_1
  | occasionalRegisteredConsigneeArt371_2
  | endUserRegisteredConsigneeHg42_3
deriving DecidableEq, Repr

inductive Art370ActivityKind where
  | receiveSuspendedFromOtherEuMemberStateArt370_1
  | produceOrProcessUnderSuspensionArt370_2
  | holdOrStoreUnderSuspensionArt370_2
  | dispatchUnderSuspensionArt370_2
  | directDeliveryUnderSuspensionHg43_3_4
deriving DecidableEq, Repr

inductive Art370ScopeStatus where
  | activityPermittedCompliant
  | prohibitedSuspendedActivityArt370_2
  | directDeliveryProhibitedForOccasionalHg43_4
  | unauthorizedOrScopeBreach
  | needsEvidence
deriving DecidableEq, Repr

structure Art370_371Facts where
  consigneeMode : Art370ConsigneeMode
  activityKind : Art370ActivityKind
  holdsValidCommissionAuthorizationArt371_1 : Option Bool
  applicationFiledInPrescribedFormArt371_3 : Option Bool
  -- HG pct. 42(3) derogates from both the ordinary filing office and Annex 18.
  endUserAuthorizationValidHg42_3 : Option Bool
  withinEndUserTypesAndQuantitiesHg42_3 : Option Bool
  applicationAtCommissionSecretariatHg42_3 : Option Bool
  euWarehousekeeperContractsAndExciseCodesHg42_3 : Option Bool
  otherEndUserEnclosuresHg42_3 : Option Bool
  directDeliveryRequirementsMetHg124 : Option Bool
  -- Art. 371(2) occasional registered consignee limits
  singleConsignorOnlyArt371_2 : Option Bool
  withinAuthorizedQuantityLimitArt371_2 : Option Bool
  withinLimitedAuthorizedPeriodArt371_2 : Option Bool
deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

structure Art370_371Result where
  status : Art370ScopeStatus
  registeredConsigneeAuthorizationRequiredArt370_1 : Art370BoolStatus
  suspendedProductionStorageOrDispatchPermittedArt370_2 : Art370BoolStatus
  directDeliveryPermittedHg43_3_4 : Art370BoolStatus
  occasionalLimitsMetArt371_2 : Art370BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 370(1)-(2)`, `Art. 371(1)-(3)`, and `HG 1/2016 Title VIII pct. 42, 43(3)-(4)`:
    - `Art. 370(1)`: receiving excisable goods moving under duty suspension from another Member State in the
      course of business requires registered consignee authorization.
    - `Art. 370(2)`: a registered consignee NEVER has the right to produce, transform, hold, store, or
      dispatch excisable goods under excise duty suspension (`suspendedProductionStorageOrDispatchPermittedArt370_2 = .no`).
    - `Art. 371(1), (3)`: activity requires valid authorization issued by the `Art. 359(1)` Commission
      following application in the HG pct. 42 form.
    - `Art. 371(2)` + `HG pct. 43(4)`: occasional registered consignees are strictly restricted to a single
      consignor, a quantity limit, and a limited period (12 months per Art. 373(5)), and CANNOT use direct delivery. -/
def evalArt370And371ConsigneeScopeAndActivity (f : Art370_371Facts) : Art370_371Result :=
  let mf : List FactKey :=
    missingIfNone (.inputFact "f_holds_valid_commission_authorization_art371_1" [])
      f.holdsValidCommissionAuthorizationArt371_1 ++
    (if f.consigneeMode == .endUserRegisteredConsigneeHg42_3 then
      missingIfNone (.inputFact "f_end_user_authorization_valid_hg42_3" []) f.endUserAuthorizationValidHg42_3 ++
      missingIfNone (.inputFact "f_within_end_user_types_and_quantities_hg42_3" [])
        f.withinEndUserTypesAndQuantitiesHg42_3 ++
      missingIfNone (.inputFact "f_application_at_commission_secretariat_hg42_3" [])
        f.applicationAtCommissionSecretariatHg42_3 ++
      missingIfNone (.inputFact "f_eu_warehousekeeper_contracts_and_excise_codes_hg42_3" [])
        f.euWarehousekeeperContractsAndExciseCodesHg42_3 ++
      missingIfNone (.inputFact "f_other_end_user_enclosures_hg42_3" []) f.otherEndUserEnclosuresHg42_3
    else
      missingIfNone (.inputFact "f_application_filed_in_prescribed_form_art371_3" [])
        f.applicationFiledInPrescribedFormArt371_3) ++
    (if f.consigneeMode == .occasionalRegisteredConsigneeArt371_2 then
      missingIfNone (.inputFact "f_single_consignor_only_art371_2" []) f.singleConsignorOnlyArt371_2 ++
      missingIfNone (.inputFact "f_within_authorized_quantity_limit_art371_2" [])
        f.withinAuthorizedQuantityLimitArt371_2 ++
      missingIfNone (.inputFact "f_within_limited_authorized_period_art371_2" [])
        f.withinLimitedAuthorizedPeriodArt371_2
    else if f.activityKind == .directDeliveryUnderSuspensionHg43_3_4 then
      missingIfNone (.inputFact "f_direct_delivery_requirements_met_hg124" []) f.directDeliveryRequirementsMetHg124
    else [])
  let filing :=
    if f.consigneeMode == .endUserRegisteredConsigneeHg42_3 then
      optAnd f.endUserAuthorizationValidHg42_3
        (optAnd f.withinEndUserTypesAndQuantitiesHg42_3
          (optAnd f.applicationAtCommissionSecretariatHg42_3
            (optAnd f.euWarehousekeeperContractsAndExciseCodesHg42_3 f.otherEndUserEnclosuresHg42_3)))
    else f.applicationFiledInPrescribedFormArt371_3
  let authorized := optAnd f.holdsValidCommissionAuthorizationArt371_1 filing
  match f.activityKind with
  | .produceOrProcessUnderSuspensionArt370_2
  | .holdOrStoreUnderSuspensionArt370_2
  | .dispatchUnderSuspensionArt370_2 =>
      { status := .prohibitedSuspendedActivityArt370_2
        registeredConsigneeAuthorizationRequiredArt370_1 := .notApplicable
        suspendedProductionStorageOrDispatchPermittedArt370_2 := .no
        directDeliveryPermittedHg43_3_4 := .notApplicable
        occasionalLimitsMetArt371_2 := .notApplicable
        missingFacts := [] }
  | .directDeliveryUnderSuspensionHg43_3_4 =>
      if f.consigneeMode == .occasionalRegisteredConsigneeArt371_2 then
        { status := .directDeliveryProhibitedForOccasionalHg43_4
          registeredConsigneeAuthorizationRequiredArt370_1 := .yes
          suspendedProductionStorageOrDispatchPermittedArt370_2 := .no
          directDeliveryPermittedHg43_3_4 := .no
          occasionalLimitsMetArt371_2 := .notApplicable
          missingFacts := [] }
      else
        let authOk := optAnd authorized f.directDeliveryRequirementsMetHg124
        let st : Art370ScopeStatus :=
          match authOk with
          | some true => .activityPermittedCompliant
          | some false => .unauthorizedOrScopeBreach
          | none => .needsEvidence
        { status := st
          registeredConsigneeAuthorizationRequiredArt370_1 := .yes
          suspendedProductionStorageOrDispatchPermittedArt370_2 := .no
          directDeliveryPermittedHg43_3_4 := toBoolOut authOk
          occasionalLimitsMetArt371_2 := .notApplicable
          missingFacts := if st == .needsEvidence then mf else [] }
  | .receiveSuspendedFromOtherEuMemberStateArt370_1 =>
      let authOk := authorized
      match f.consigneeMode with
      | .occasionalRegisteredConsigneeArt371_2 =>
          let occOk :=
            optAnd f.singleConsignorOnlyArt371_2
              (optAnd f.withinAuthorizedQuantityLimitArt371_2 f.withinLimitedAuthorizedPeriodArt371_2)
          let overall := optAnd authOk occOk
          let st : Art370ScopeStatus :=
            match overall with
            | some true => .activityPermittedCompliant
            | some false => .unauthorizedOrScopeBreach
            | none => .needsEvidence
          { status := st
            registeredConsigneeAuthorizationRequiredArt370_1 := .yes
            suspendedProductionStorageOrDispatchPermittedArt370_2 := .no
            directDeliveryPermittedHg43_3_4 := .no
            occasionalLimitsMetArt371_2 := toBoolOut occOk
            missingFacts := if st == .needsEvidence then mf else [] }
      | .standardRegisteredConsigneeArt371_1 | .endUserRegisteredConsigneeHg42_3 =>
          let st : Art370ScopeStatus :=
            match authOk with
            | some true => .activityPermittedCompliant
            | some false => .unauthorizedOrScopeBreach
            | none => .needsEvidence
          { status := st
            registeredConsigneeAuthorizationRequiredArt370_1 := .yes
            suspendedProductionStorageOrDispatchPermittedArt370_2 := .no
            directDeliveryPermittedHg43_3_4 := .notApplicable
            occasionalLimitsMetArt371_2 := .notApplicable
            missingFacts := if st == .needsEvidence then mf else [] }

/-!
## 4. Substantive Authorization Conditions & Location Declarations (`Art. 372(1)-(4)` + `HG pct. 43`)
-/

inductive Art372ApplicantLegalForm where
  | naturalPersonArt372_4_b
  | legalPersonArt372_4_c
deriving DecidableEq, Repr

inductive Art372ConditionsStatus where
  | eligibleForAuthorization
  | rejectedMissingLocationOrRegistrationArt372_3
  | disqualifiedByArt372_4Condition
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art372ConditionsFacts where
  applicantLegalForm : Art372ApplicantLegalForm
  numberOfDeclaredReceiptLocations : Nat
  multiLocationDeclarationAttachedArt372_2 : Option Bool
  onrcRegistrationProofForAllLocationsArt372_1_2 : Option Bool
  -- Art. 372(4)(a)-(e) cumulative substantive conditions
  hgRequiredDocumentsSubmittedArt372_4_a : Option Bool
  naturalApplicantIncapacitatedArt372_4_b : Option Bool
  naturalApplicantArt364_1_dConvictionOrDeferredSentence : Option Bool
  applicantOrAdminsIncapacitatedArt372_4_bc : Option Bool
  applicantOrAdminsArt364_1_dConvictionOrDeferredSentence : Option Bool
  anafTaxArrearsLeiArt372_4_d : Option Rat
  computerizedExciseRecordSystemHeldArt372_4_e : Option Bool
deriving DecidableEq, Repr

structure Art372ConditionsResult where
  status : Art372ConditionsStatus
  locationsAndOnrcConditionsMetArt372_1_3 : Art370BoolStatus
  criminalAndCapacityGatePassedArt372_4_bc : Art370BoolStatus
  zeroAnafArrearsGatePassedArt372_4_d : Art370BoolStatus
  computerizedRecordsGatePassedArt372_4_e : Art370BoolStatus
  authorizationEligibleArt372 : Art370BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 372(1), (2), (3), (4)` and `HG pct. 43`:
    - `(1)-(3)`: applicant must declare at least 1 receipt location with ONRC registration proof (and for
      `> 1` locations, attach the multi-location declaration + ONRC registration proof for every location);
      otherwise the application MUST be rejected under `(3)`.
    - `(4)(a)-(e)`: ALL five gates are cumulative — HG documents, legal capacity & clean criminal/deferred
      sentence record across `Art. 364(1)(d)` offence groups (natural person or legal person AND all
      administrators), zero ANAF-administered consolidated state budget arrears (`anafTaxArrearsLeiArt372_4_d == 0`),
      and a computerized excise record system for receipts, deliveries, and stocks. -/
def evalArt372ConsigneeAuthorizationConditions (f : Art372ConditionsFacts) : Art372ConditionsResult :=
  let badArrears : Bool :=
    match f.anafTaxArrearsLeiArt372_4_d with | some a => decide (a < 0) | none => false
  if badArrears then
    { status := .invalidInput
      locationsAndOnrcConditionsMetArt372_1_3 := .notApplicable
      criminalAndCapacityGatePassedArt372_4_bc := .notApplicable
      zeroAnafArrearsGatePassedArt372_4_d := .notApplicable
      computerizedRecordsGatePassedArt372_4_e := .notApplicable
      authorizationEligibleArt372 := .notApplicable
      missingFacts := [] }
  else if f.numberOfDeclaredReceiptLocations == 0 then
    { status := .rejectedMissingLocationOrRegistrationArt372_3
      locationsAndOnrcConditionsMetArt372_1_3 := .no
      criminalAndCapacityGatePassedArt372_4_bc := .notApplicable
      zeroAnafArrearsGatePassedArt372_4_d := .notApplicable
      computerizedRecordsGatePassedArt372_4_e := .notApplicable
      authorizationEligibleArt372 := .no
      missingFacts := [] }
  else
    let multiDeclOk : Option Bool :=
      if f.numberOfDeclaredReceiptLocations > 1 then f.multiLocationDeclarationAttachedArt372_2
      else some true
    let locOk := optAnd multiDeclOk f.onrcRegistrationProofForAllLocationsArt372_1_2
    let disqualifyingRecord :=
      match f.applicantLegalForm with
      | .naturalPersonArt372_4_b =>
          optOr f.naturalApplicantIncapacitatedArt372_4_b
            f.naturalApplicantArt364_1_dConvictionOrDeferredSentence
      | .legalPersonArt372_4_c =>
          optOr f.applicantOrAdminsIncapacitatedArt372_4_bc
            f.applicantOrAdminsArt364_1_dConvictionOrDeferredSentence
    let crimCapOk := disqualifyingRecord.map (!·)
    let arrearsOk := f.anafTaxArrearsLeiArt372_4_d.map (fun a => decide (a == 0))
    let gate4Ok :=
      optAnd f.hgRequiredDocumentsSubmittedArt372_4_a
        (optAnd crimCapOk (optAnd arrearsOk f.computerizedExciseRecordSystemHeldArt372_4_e))
    let mf372 : List FactKey :=
      (if f.numberOfDeclaredReceiptLocations > 1 then
        missingIfNone (.inputFact "f_multi_location_declaration_attached_art372_2" [])
          f.multiLocationDeclarationAttachedArt372_2
      else []) ++
      missingIfNone (.inputFact "f_onrc_registration_proof_for_all_locations_art372_1_2" [])
        f.onrcRegistrationProofForAllLocationsArt372_1_2 ++
      missingIfNone (.inputFact "f_hg_required_documents_submitted_art372_4_a" [])
        f.hgRequiredDocumentsSubmittedArt372_4_a ++
      (match f.applicantLegalForm with
       | .naturalPersonArt372_4_b =>
           missingIfNone (.inputFact "f_natural_applicant_incapacitated_art372_4_b" [])
             f.naturalApplicantIncapacitatedArt372_4_b ++
           missingIfNone (.inputFact "f_natural_applicant_art364_1_d_conviction_or_deferred_sentence" [])
             f.naturalApplicantArt364_1_dConvictionOrDeferredSentence
       | .legalPersonArt372_4_c =>
           missingIfNone (.inputFact "f_applicant_or_admins_incapacitated_art372_4_bc" [])
             f.applicantOrAdminsIncapacitatedArt372_4_bc ++
           missingIfNone (.inputFact "f_applicant_or_admins_art364_1_d_conviction_or_deferred_sentence" [])
             f.applicantOrAdminsArt364_1_dConvictionOrDeferredSentence) ++
      missingIfNone (.inputFact "f_anaf_tax_arrears_lei_art372_4_d_lei" []) f.anafTaxArrearsLeiArt372_4_d ++
      missingIfNone (.inputFact "f_computerized_excise_record_system_held_art372_4_e" [])
        f.computerizedExciseRecordSystemHeldArt372_4_e
    match locOk with
    | some false =>
        { status := .rejectedMissingLocationOrRegistrationArt372_3
          locationsAndOnrcConditionsMetArt372_1_3 := .no
          criminalAndCapacityGatePassedArt372_4_bc := toBoolOut crimCapOk
          zeroAnafArrearsGatePassedArt372_4_d := toBoolOut arrearsOk
          computerizedRecordsGatePassedArt372_4_e := toBoolOut f.computerizedExciseRecordSystemHeldArt372_4_e
          authorizationEligibleArt372 := .no
          missingFacts := [] }
    | _ =>
        match gate4Ok with
        | some false =>
            { status := .disqualifiedByArt372_4Condition
              locationsAndOnrcConditionsMetArt372_1_3 := toBoolOut locOk
              criminalAndCapacityGatePassedArt372_4_bc := toBoolOut crimCapOk
              zeroAnafArrearsGatePassedArt372_4_d := toBoolOut arrearsOk
              computerizedRecordsGatePassedArt372_4_e := toBoolOut f.computerizedExciseRecordSystemHeldArt372_4_e
              authorizationEligibleArt372 := .no
              missingFacts := [] }
        | some true =>
            match locOk with
            | some true =>
                { status := .eligibleForAuthorization
                  locationsAndOnrcConditionsMetArt372_1_3 := .yes
                  criminalAndCapacityGatePassedArt372_4_bc := .yes
                  zeroAnafArrearsGatePassedArt372_4_d := .yes
                  computerizedRecordsGatePassedArt372_4_e := .yes
                  authorizationEligibleArt372 := .yes
                  missingFacts := [] }
            | _ =>
                { status := .needsEvidence
                  locationsAndOnrcConditionsMetArt372_1_3 := .pendingEvidence
                  criminalAndCapacityGatePassedArt372_4_bc := .yes
                  zeroAnafArrearsGatePassedArt372_4_d := .yes
                  computerizedRecordsGatePassedArt372_4_e := .yes
                  authorizationEligibleArt372 := .pendingEvidence
                  missingFacts := mf372 }
        | none =>
            { status := .needsEvidence
              locationsAndOnrcConditionsMetArt372_1_3 := toBoolOut locOk
              criminalAndCapacityGatePassedArt372_4_bc := toBoolOut crimCapOk
              zeroAnafArrearsGatePassedArt372_4_d := toBoolOut arrearsOk
              computerizedRecordsGatePassedArt372_4_e := toBoolOut f.computerizedExciseRecordSystemHeldArt372_4_e
              authorizationEligibleArt372 := .pendingEvidence
              missingFacts := mf372 }

/-!
## 5. Authorization Issuance, Validity Start/End, Amendments & Refusal (`Art. 373(1)-(8), 374(1)-(2)` + `HG pct. 44-45`)
-/

inductive Art373_374OperationKind where
  | initialIssuanceStandardArt373_1_4
  | initialIssuanceEndUserHg44_3
  | initialIssuanceOccasionalArt373_1_5
  | exOfficioAmendmentArt373_6_7
  | amendmentOnRequestArt373_6_8
  | authorizationRefusalAndAppealArt374_1_2
deriving DecidableEq, Repr

inductive Art374AppealForum where
  | mfCentralAppealsStructureArt374_2
  | notApplicable
deriving DecidableEq, Repr

inductive Art373_374Status where
  | compliantOrValid
  | proceduralOrDeadlineBreach
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art373_374LifecycleFacts where
  operationKind : Art373_374OperationKind
  completeDossierSubmittedDay : Option Day
  authorizationIssuedDay : Option Day
  allMandatoryArt373_3ElementsIncluded : Option Bool
  -- Art. 373(4) standard validity starts 1st of month following proof of approved guarantee
  guaranteeProofSubmittedDayArt373_4 : Option Day
  guaranteeInApprovedAmountAndFormArt373_4 : Option Bool
  endUserAuthorizationLastValidDayHg44_3 : Option Day
  -- Art. 373(7)-(8) amendments
  priorNoticeAndReasonsGivenBeforeExOfficioAmendment : Option Bool
  materialErrorAndOriginalStartPreservedHg44_6 : Option Bool
  amendmentRequestCompliantWithHg44_7 : Option Bool
  -- Art. 374(1)-(2) refusal
  refusalCommunicatedInWritingWithReasons : Option Bool
deriving DecidableEq, Repr

structure Art373_374LifecycleResult where
  status : Art373_374Status
  issuanceDeadline60DaysArt373_1 : Art370DateStatus
  validityStartDayArt373_4_5 : Art370DateStatus
  validityExpiryDayArt373_5OrHg44_2 : Art370DateStatus
  tacitApprovalAppliesArt373_2 : Art370BoolStatus
  refusalAppealForumArt374_2 : Art374AppealForum
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 373(1)-(8)`, `Art. 374(1)-(2)`, and `HG 1/2016 pct. 44-45`:
    - `(1), (2), (3)`: 60-day issuance deadline from complete dossier (CPF Art. 75 rollover with 2025–2032
      holiday calendar guard), mandatory `(3)(a)-(f)` contents, and absolute exclusion of tacit approval
      (`tacitApprovalAppliesArt373_2 = .no`).
    - `(4)` + `HG pct. 44(2)`: standard registered consignee authorization takes effect on the 1st of the
      month following proof of constitution of the approved guarantee, with 36-month validity (HG 184/2026).
    - `HG pct. 44(3)`: end-user validity ends with the underlying authorization.
    - `(5)`: occasional registered consignee authorization is valid for 12 consecutive months from issuance.
    - `(6)-(8)`: ex officio corrections preserve the start date and require prior notice and reasons. Requested amendments
      follow HG pct. 44(7).
    - `Art. 374(1)-(2)`: written motivated refusal; appealable to MF central appeals structure. -/
def evalArt373And374IssuanceAmendmentAndRefusal (f : Art373_374LifecycleFacts) : Art373_374LifecycleResult :=
  let mf373 : List FactKey :=
    match f.operationKind with
    | .initialIssuanceStandardArt373_1_4 | .initialIssuanceEndUserHg44_3 =>
        missingIfNone (.inputFact "f_complete_dossier_submitted_date" []) f.completeDossierSubmittedDay ++
        missingIfNone (.inputFact "f_authorization_issued_date" []) f.authorizationIssuedDay ++
        missingIfNone (.inputFact "f_all_mandatory_art373_3_elements_included" [])
          f.allMandatoryArt373_3ElementsIncluded ++
        missingIfNone (.inputFact "f_guarantee_proof_submitted_day_art373_4_date" [])
          f.guaranteeProofSubmittedDayArt373_4 ++
        missingIfNone (.inputFact "f_guarantee_in_approved_amount_and_form_art373_4" [])
          f.guaranteeInApprovedAmountAndFormArt373_4 ++
        (if f.operationKind == .initialIssuanceEndUserHg44_3 then
          missingIfNone (.inputFact "f_end_user_authorization_last_valid_day_hg44_3_date" [])
            f.endUserAuthorizationLastValidDayHg44_3
        else [])
    | .initialIssuanceOccasionalArt373_1_5 =>
        missingIfNone (.inputFact "f_complete_dossier_submitted_date" []) f.completeDossierSubmittedDay ++
        missingIfNone (.inputFact "f_authorization_issued_date" []) f.authorizationIssuedDay ++
        missingIfNone (.inputFact "f_all_mandatory_art373_3_elements_included" [])
          f.allMandatoryArt373_3ElementsIncluded
    | .exOfficioAmendmentArt373_6_7 =>
        missingIfNone (.inputFact "f_prior_notice_and_reasons_given_before_ex_officio_amendment" [])
          f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment ++
        missingIfNone (.inputFact "f_material_error_and_original_start_preserved_hg44_6" [])
          f.materialErrorAndOriginalStartPreservedHg44_6
    | .amendmentOnRequestArt373_6_8 =>
        missingIfNone (.inputFact "f_amendment_request_compliant_with_hg44_7" [])
          f.amendmentRequestCompliantWithHg44_7
    | .authorizationRefusalAndAppealArt374_1_2 =>
        missingIfNone (.inputFact "f_refusal_communicated_in_writing_with_reasons" [])
          f.refusalCommunicatedInWritingWithReasons
  let result (status : Art373_374Status) (deadline start last : Art370DateStatus)
      (forum : Art374AppealForum := .notApplicable) : Art373_374LifecycleResult :=
    ⟨status, deadline, start, last, .no, forum, if status == .needsEvidence then mf373 else []⟩
  let outcome : Option Bool → Art373_374Status
    | some true => .compliantOrValid
    | some false => .proceduralOrDeadlineBreach
    | none => .needsEvidence
  match f.operationKind with
  | .initialIssuanceStandardArt373_1_4 | .initialIssuanceEndUserHg44_3 | .initialIssuanceOccasionalArt373_1_5 =>
    let occasional := f.operationKind == .initialIssuanceOccasionalArt373_1_5
    let endUser := f.operationKind == .initialIssuanceEndUserHg44_3
    let proof := f.guaranteeProofSubmittedDayArt373_4
    let invalid := result .invalidInput .notApplicable .notApplicable .notApplicable
    if precedes f.authorizationIssuedDay f.completeDossierSubmittedDay ||
        (!occasional && (precedes proof f.completeDossierSubmittedDay || precedes proof f.authorizationIssuedDay)) then
      invalid
    else
      match f.completeDossierSubmittedDay with
      | none => result .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence
      | some subDay =>
        match freeDayDeadline subDay 60 with
        | none => result .outsideHolidayCalendar2025_2032 .notApplicable .notApplicable .notApplicable
        | some due =>
          let pending := result .needsEvidence (.determined due) .pendingEvidence .pendingEvidence
          match f.authorizationIssuedDay with
          | none => pending
          | some issued =>
            let issuance := optAnd (some (decide (issued ≤ due))) f.allMandatoryArt373_3ElementsIncluded
            -- Count the first day of validity. The anniversary is the exclusive upper bound.
            if occasional then
              result (outcome issuance) (.determined due) (.determined issued) (.determined (addMonths issued 12 - 1))
            else
              let breach := result .proceduralOrDeadlineBreach (.determined due) .notApplicable .notApplicable
              match proof, f.guaranteeInApprovedAmountAndFormArt373_4 with
              | _, some false => breach
              | some day, some true =>
                let start := firstOfNextMonth day
                let last := if endUser then f.endUserAuthorizationLastValidDayHg44_3 else some (addMonths start 36 - 1)
                match last with
                | none => if issuance == some false then breach else pending
                | some finish =>
                  if finish < start then breach
                  else result (outcome issuance) (.determined due) (.determined start) (.determined finish)
              | _, _ => if issuance == some false then breach else pending
  | .exOfficioAmendmentArt373_6_7 =>
    let ok := optAnd f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment f.materialErrorAndOriginalStartPreservedHg44_6
    result (outcome ok) .notApplicable .notApplicable .notApplicable
  | .amendmentOnRequestArt373_6_8 =>
    result (outcome f.amendmentRequestCompliantWithHg44_7) .notApplicable .notApplicable .notApplicable
  | .authorizationRefusalAndAppealArt374_1_2 =>
    result (outcome f.refusalCommunicatedInWritingWithReasons) .notApplicable .notApplicable .notApplicable
      .mfCentralAppealsStructureArt374_2

/-!
## 6. Registered Consignee Core Obligations, Monthly Reporting, Change Notices & Undeclared Locations (`Art. 375(1), (2), (3)` + `HG pct. 46, 44(7)`)
-/

inductive Art375CheckKind where
  | coreReceiptAndGuaranteeObligationsArt375_1_a_d
  | monthlyAcquisitionReportArt375_1_e
  | identificationChangeNoticeHg44_7_b
  | newProductTypeAdvanceNoticeHg44_7_c
  | receiptAtNewLocationArt375_3
deriving DecidableEq, Repr

inductive Art375CoreStatus where
  | compliant
  | nonCompliant
  | prohibitedUndeclaredLocationArt375_3
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art375CoreObligationFacts where
  checkKind : Art375CheckKind
  -- Art. 375(1)(a)-(d) core ongoing requirements
  guaranteePostedBeforeDispatchArt375_1_a : Option Bool
  receivedGoodsRecordedAtMovementEndArt375_1_b : Option Bool
  authorityReceiptControlAcceptedArt375_1_c : Option Bool
  art372ConditionsMaintainedContinuouslyArt375_1_d : Option Bool
  -- Art. 375(1)(e) monthly reporting (15th of following month, CPF Art. 75 adjusted)
  reportingYear : Option Nat
  reportingMonth : Option Nat
  reportSubmittedDay : Option Day
  -- Art. 375(2) + HG pct. 44(7)(b)-(c) amendment notifications
  tradeRegisterChangeRegisteredDay : Option Day
  intendedNewProductReceiptDay : Option Day
  changeNoticeSubmittedDay : Option Day
  addendumOrResolutionAttachedHg44_7_b : Option Bool
  onrcMentionsCertificateAttachedHg44_7_b : Option Bool
  applicableRecordsAndRegistrationAttachedHg44_7_b : Option Bool
  productListWithCodesAndAnnualQuantityHg44_7_c : Option Bool
  -- Art. 375(3) new receipt location
  newLocationPreviouslyDeclared : Option Bool
deriving DecidableEq, Repr

structure Art375CoreObligationResult where
  status : Art375CoreStatus
  statutoryDeadline : Art370DateStatus
  submissionTimely : Art370BoolStatus
  receiptPermittedAtLocationArt375_3 : Art370BoolStatus
  breachExcludedFromArt377_1_aRevocation : Art370BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 375(1), (2), (3)` and `HG 1/2016 pct. 46, 44(7)`:
    - `(1)(a)-(d)`: guarantee before dispatch, recording received goods at movement end, accepting receipt
      controls, and maintaining `Art. 372` authorization conditions throughout operation.
    - `(1)(e)` + `HG pct. 46(2)`: monthly acquisition summary (`Anexa nr. 19`) due by the 15th of the
      following month (CPF Art. 75 rollover with 2025–2032 holiday guard); breach is expressly excluded
      from `Art. 377(1)(a)` revocation.
    - `(2)` + `HG pct. 44(7)(b)-(c)`: 30-day post-ONRC deadline for identification changes (CPF Art. 75
      rollover) and 60-calendar-day advance notice before receiving new excisable product types.
    - `(3)`: strictly prohibits receiving excisable goods at any undeclared new location. -/
def evalArt375CoreObligationsAndLocations (f : Art375CoreObligationFacts) : Art375CoreObligationResult :=
  let mf375 : List FactKey :=
    match f.checkKind with
    | .coreReceiptAndGuaranteeObligationsArt375_1_a_d =>
        missingIfNone (.inputFact "f_guarantee_posted_before_dispatch_art375_1_a" [])
          f.guaranteePostedBeforeDispatchArt375_1_a ++
        missingIfNone (.inputFact "f_received_goods_recorded_at_movement_end_art375_1_b" [])
          f.receivedGoodsRecordedAtMovementEndArt375_1_b ++
        missingIfNone (.inputFact "f_authority_receipt_control_accepted_art375_1_c" [])
          f.authorityReceiptControlAcceptedArt375_1_c ++
        missingIfNone (.inputFact "f_art372_conditions_maintained_continuously_art375_1_d" [])
          f.art372ConditionsMaintainedContinuouslyArt375_1_d
    | .monthlyAcquisitionReportArt375_1_e =>
        missingIfNone (.inputFact "f_reporting_year" []) f.reportingYear ++
        missingIfNone (.inputFact "f_reporting_month" []) f.reportingMonth ++
        missingIfNone (.inputFact "f_report_submitted_date" []) f.reportSubmittedDay
    | .identificationChangeNoticeHg44_7_b =>
        missingIfNone (.inputFact "f_trade_register_change_registered_date" []) f.tradeRegisterChangeRegisteredDay ++
        missingIfNone (.inputFact "f_change_notice_submitted_date" []) f.changeNoticeSubmittedDay ++
        missingIfNone (.inputFact "f_addendum_or_resolution_attached_hg44_7_b" [])
          f.addendumOrResolutionAttachedHg44_7_b ++
        missingIfNone (.inputFact "f_onrc_mentions_certificate_attached_hg44_7_b" [])
          f.onrcMentionsCertificateAttachedHg44_7_b ++
        missingIfNone (.inputFact "f_applicable_records_and_registration_attached_hg44_7_b" [])
          f.applicableRecordsAndRegistrationAttachedHg44_7_b
    | .newProductTypeAdvanceNoticeHg44_7_c =>
        missingIfNone (.inputFact "f_intended_new_product_receipt_date" []) f.intendedNewProductReceiptDay ++
        missingIfNone (.inputFact "f_change_notice_submitted_date" []) f.changeNoticeSubmittedDay ++
        missingIfNone (.inputFact "f_product_list_with_codes_and_annual_quantity_hg44_7_c" [])
          f.productListWithCodesAndAnnualQuantityHg44_7_c
    | .receiptAtNewLocationArt375_3 =>
        missingIfNone (.inputFact "f_new_location_previously_declared" []) f.newLocationPreviouslyDeclared
  let notice (deadline : Day) (attachments : Option Bool) : Art375CoreObligationResult :=
    let timely := f.changeNoticeSubmittedDay.map (fun d => decide (d ≤ deadline))
    let status := match optAnd timely attachments with
      | some true => Art375CoreStatus.compliant
      | some false => .nonCompliant
      | none => .needsEvidence
    ⟨status, .determined deadline, toBoolOut timely, .notApplicable, .no, if status == .needsEvidence then mf375 else []⟩
  match f.checkKind with
  | .coreReceiptAndGuaranteeObligationsArt375_1_a_d =>
      let allOk :=
        optAnd f.guaranteePostedBeforeDispatchArt375_1_a
          (optAnd f.receivedGoodsRecordedAtMovementEndArt375_1_b
            (optAnd f.authorityReceiptControlAcceptedArt375_1_c f.art372ConditionsMaintainedContinuouslyArt375_1_d))
      let st : Art375CoreStatus :=
        match allOk with
        | some true => .compliant
        | some false => .nonCompliant
        | none => .needsEvidence
      { status := st
        statutoryDeadline := .notApplicable
        submissionTimely := .notApplicable
        receiptPermittedAtLocationArt375_3 := .notApplicable
        breachExcludedFromArt377_1_aRevocation := .no
        missingFacts := if st == .needsEvidence then mf375 else [] }
  | .monthlyAcquisitionReportArt375_1_e =>
      match f.reportingYear, f.reportingMonth with
      | some yr, some mo =>
          if mo < 1 || mo > 12 ||
              precedes f.reportSubmittedDay (some (dayOfFollowingMonth yr mo 1)) then
            { status := .invalidInput
              statutoryDeadline := .notApplicable
              submissionTimely := .notApplicable
              receiptPermittedAtLocationArt375_3 := .notApplicable
              breachExcludedFromArt377_1_aRevocation := .yes
              missingFacts := [] }
          else
            let rawDue := dayOfFollowingMonth (yr : Int) mo 15
            match unwrapVerdictDay (evalNextWorkingDayVerdict rawDue) with
            | none =>
                { status := .outsideHolidayCalendar2025_2032
                  statutoryDeadline := .notApplicable
                  submissionTimely := .notApplicable
                  receiptPermittedAtLocationArt375_3 := .notApplicable
                  breachExcludedFromArt377_1_aRevocation := .yes
                  missingFacts := [] }
            | some due =>
                match f.reportSubmittedDay with
                | none =>
                    { status := .needsEvidence
                      statutoryDeadline := .determined due
                      submissionTimely := .pendingEvidence
                      receiptPermittedAtLocationArt375_3 := .notApplicable
                      breachExcludedFromArt377_1_aRevocation := .yes
                      missingFacts := mf375 }
                | some sub =>
                    let ok := decide (sub ≤ due)
                    { status := if ok then .compliant else .nonCompliant
                      statutoryDeadline := .determined due
                      submissionTimely := if ok then .yes else .no
                      receiptPermittedAtLocationArt375_3 := .notApplicable
                      breachExcludedFromArt377_1_aRevocation := .yes
                      missingFacts := [] }
      | _, _ =>
          { status := .needsEvidence
            statutoryDeadline := .pendingEvidence
            submissionTimely := .pendingEvidence
            receiptPermittedAtLocationArt375_3 := .notApplicable
            breachExcludedFromArt377_1_aRevocation := .yes
            missingFacts := mf375 }
  | .identificationChangeNoticeHg44_7_b =>
      match f.tradeRegisterChangeRegisteredDay with
      | none => ⟨.needsEvidence, .pendingEvidence, .pendingEvidence, .notApplicable, .no, mf375⟩
      | some regDay =>
        match freeDayDeadline regDay 30 with
        | none => ⟨.outsideHolidayCalendar2025_2032, .notApplicable, .notApplicable, .notApplicable, .no, []⟩
        | some due =>
          if precedes f.changeNoticeSubmittedDay (some regDay) then
            ⟨.invalidInput, .determined due, .notApplicable, .notApplicable, .no, []⟩
          else
            notice due (optAnd f.addendumOrResolutionAttachedHg44_7_b
              (optAnd f.onrcMentionsCertificateAttachedHg44_7_b f.applicableRecordsAndRegistrationAttachedHg44_7_b))
  | .newProductTypeAdvanceNoticeHg44_7_c =>
      match f.intendedNewProductReceiptDay with
      | none => ⟨.needsEvidence, .pendingEvidence, .pendingEvidence, .notApplicable, .no, mf375⟩
      | some receipt => notice (receipt - 60) f.productListWithCodesAndAnnualQuantityHg44_7_c
  | .receiptAtNewLocationArt375_3 =>
      match f.newLocationPreviouslyDeclared with
      | some true =>
          { status := .compliant
            statutoryDeadline := .notApplicable
            submissionTimely := .notApplicable
            receiptPermittedAtLocationArt375_3 := .yes
            breachExcludedFromArt377_1_aRevocation := .no
            missingFacts := [] }
      | some false =>
          { status := .prohibitedUndeclaredLocationArt375_3
            statutoryDeadline := .notApplicable
            submissionTimely := .notApplicable
            receiptPermittedAtLocationArt375_3 := .no
            breachExcludedFromArt377_1_aRevocation := .no
            missingFacts := [] }
      | none =>
          { status := .needsEvidence
            statutoryDeadline := .notApplicable
            submissionTimely := .notApplicable
            receiptPermittedAtLocationArt375_3 := .pendingEvidence
            breachExcludedFromArt377_1_aRevocation := .no
            missingFacts := mf375 }

/-!
## 7. High Fiscal Risk Registered Consignee Criteria, Notice & 36-Month Cessation (`Art. 375(1^1)-(1^5)`)
-/

inductive Art375HighRiskAuthority where
  | authorizationCommissionArt375_1_4
  | notApplicable
deriving DecidableEq, Repr

inductive Art375HighRiskStatus where
  | notHighFiscalRisk
  | highRiskActiveCompliant
  | highRiskActiveNonCompliant
  | highRiskCeasedAfter36Months
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art375HighRiskFacts where
  asOfDay : Day
  -- Art. 375(1^3) references all Art. 367(1^3) criteria
  newlyEstablishedOrShareTransferLast12M : Option Bool
  noEconomicActivityLast12M : Option Bool
  inactiveAndReactivatedLast12M : Option Bool
  fiscalDomicileAtLawFirm : Option Bool
  noExciseActivityLast36M : Option Bool
  anafArrearsGuaranteeExecutedLast5Y : Option Bool
  maxTaxReturnDelayDaysLast12M : Option Nat
  instalmentOrRestructuringDefaultLast5Y : Option Bool
  majorityOwnerOrAdminRevokedExciseCompanyLast10Y : Option Bool
  revokedCompanyHadArrearsOrInsolvencyArt367_1_3_7_d : Option Bool
  refundRequestedLei : Option Rat
  refundDisallowedByAuditLei : Option Rat
  availableFundsLei : Option Rat
  monthlyExciseAcquisitionsLei : Option Rat
  -- Art. 375(1^1), (1^2), (1^5) compliance & 36-month cessation
  swornQuantityDeclarationFiledArt375_1_1 : Option Bool
  art348GuaranteeConstitutedArt375_1_1 : Option Bool
  quantityExhaustionExpectedArt375_1_2 : Option Bool
  declaredQuantityExhaustionDay : Option Day
  exhaustionNoticeToAuthorityDay : Option Day
  firstSwornDeclarationDay : Option Day
  anafArrearsGuaranteeExecAndEnforcementDuring36M : Option Bool
deriving DecidableEq, Repr

structure Art375HighRiskResult where
  status : Art375HighRiskStatus
  anyArt367_1_3CriterionTriggered : Art370BoolStatus
  notifyingAuthorityArt375_1_4 : Art375HighRiskAuthority
  exhaustionNoticeLatestDayArt375_1_2 : Art370DateStatus
  exhaustionNoticeTimelyArt375_1_2 : Art370BoolStatus
  cessationEligibleFromDayArt375_1_5 : Art370DateStatus
  highRiskCeasedArt375_1_5 : Art370BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 375(1^1)-(1^5)` (high fiscal risk registered consignees):
    - Applies all 11 `Art. 367(1^3)` statutory risk criteria (`Art. 375(1^3)`).
    - Commission (`Art. 359(1)`) notifies the operator whenever at least one criterion is met (`Art. 375(1^4)`).
    - Requires sworn intended-quantity declaration + `Art. 348(1^1)` guarantee (`Art. 375(1^1)`) and
      authority notice at least 3 calendar days before exhausting declared quantity (`Art. 375(1^2)`).
    - Ceases high-risk status after 36 consecutive months from first sworn declaration without CPF Art. 157
      ANAF arrears triggering guarantee enforcement and compulsory execution (`Art. 375(1^5)`). -/
def evalArt375HighRiskConsigneeAndCessation (f : Art375HighRiskFacts) : Art375HighRiskResult :=
  let negOpt (o : Option Rat) : Bool := match o with | some v => decide (v < 0) | none => false
  let badRefund : Bool :=
    match f.refundRequestedLei, f.refundDisallowedByAuditLei with
    | some req, some dis => decide (dis > req)
    | _, _ => false
  if negOpt f.refundRequestedLei || negOpt f.refundDisallowedByAuditLei ||
     negOpt f.availableFundsLei || negOpt f.monthlyExciseAcquisitionsLei || badRefund ||
     precedes (some f.asOfDay) f.firstSwornDeclarationDay ||
     precedes f.declaredQuantityExhaustionDay f.firstSwornDeclarationDay ||
     precedes f.exhaustionNoticeToAuthorityDay f.firstSwornDeclarationDay ||
     (f.swornQuantityDeclarationFiledArt375_1_1 == some false && f.firstSwornDeclarationDay.isSome) ||
     (f.quantityExhaustionExpectedArt375_1_2 == some false &&
       (f.declaredQuantityExhaustionDay.isSome || f.exhaustionNoticeToAuthorityDay.isSome)) then
    { status := .invalidInput
      anyArt367_1_3CriterionTriggered := .notApplicable
      notifyingAuthorityArt375_1_4 := .notApplicable
      exhaustionNoticeLatestDayArt375_1_2 := .notApplicable
      exhaustionNoticeTimelyArt375_1_2 := .notApplicable
      cessationEligibleFromDayArt375_1_5 := .notApplicable
      highRiskCeasedArt375_1_5 := .notApplicable
      missingFacts := [] }
  else
    let delayTrig : Option Bool := f.maxTaxReturnDelayDaysLast12M.map (fun d => decide (d > 15))
    let refundTrig : Option Bool :=
      match f.refundRequestedLei with
      | some req =>
          if req == 0 then some false
          else f.refundDisallowedByAuditLei.map (fun dis => decide (dis * 4 ≥ req))
      | none => none
    let priorCompanyTrig := optAnd f.majorityOwnerOrAdminRevokedExciseCompanyLast10Y
      f.revokedCompanyHadArrearsOrInsolvencyArt367_1_3_7_d
    let fundsTrig : Option Bool :=
      match f.availableFundsLei, f.monthlyExciseAcquisitionsLei with
      | some avail, some acq => some (decide (avail < acq))
      | _, _ => none
    let anyTrig : Option Bool :=
      optOr f.newlyEstablishedOrShareTransferLast12M
        (optOr f.noEconomicActivityLast12M
          (optOr f.inactiveAndReactivatedLast12M
            (optOr f.fiscalDomicileAtLawFirm
              (optOr f.noExciseActivityLast36M
                (optOr f.anafArrearsGuaranteeExecutedLast5Y
                  (optOr delayTrig
                    (optOr f.instalmentOrRestructuringDefaultLast5Y
                      (optOr priorCompanyTrig
                        (optOr refundTrig fundsTrig)))))))))
    match anyTrig with
    | some false =>
        { status := .notHighFiscalRisk
          anyArt367_1_3CriterionTriggered := .no
          notifyingAuthorityArt375_1_4 := .notApplicable
          exhaustionNoticeLatestDayArt375_1_2 := .notApplicable
          exhaustionNoticeTimelyArt375_1_2 := .notApplicable
          cessationEligibleFromDayArt375_1_5 := .notApplicable
          highRiskCeasedArt375_1_5 := .notApplicable
          missingFacts := [] }
    | none =>
        { status := .needsEvidence
          anyArt367_1_3CriterionTriggered := .pendingEvidence
          notifyingAuthorityArt375_1_4 := .notApplicable
          exhaustionNoticeLatestDayArt375_1_2 := .notApplicable
          exhaustionNoticeTimelyArt375_1_2 := .notApplicable
          cessationEligibleFromDayArt375_1_5 := .notApplicable
          highRiskCeasedArt375_1_5 := .notApplicable
          missingFacts :=
            missingIfNone (.inputFact "f_newly_established_or_share_transfer_last12_m" [])
              f.newlyEstablishedOrShareTransferLast12M ++
            missingIfNone (.inputFact "f_no_economic_activity_last12_m" []) f.noEconomicActivityLast12M ++
            missingIfNone (.inputFact "f_inactive_and_reactivated_last12_m" []) f.inactiveAndReactivatedLast12M ++
            missingIfNone (.inputFact "f_fiscal_domicile_at_law_firm" []) f.fiscalDomicileAtLawFirm ++
            missingIfNone (.inputFact "f_no_excise_activity_last36_m" []) f.noExciseActivityLast36M ++
            missingIfNone (.inputFact "f_anaf_arrears_guarantee_executed_last5_y" [])
              f.anafArrearsGuaranteeExecutedLast5Y ++
            missingIfNone (.inputFact "f_max_tax_return_delay_days_last12_m" []) f.maxTaxReturnDelayDaysLast12M ++
            missingIfNone (.inputFact "f_instalment_or_restructuring_default_last5_y" [])
              f.instalmentOrRestructuringDefaultLast5Y ++
            missingIfNone (.inputFact "f_refund_requested_lei" []) f.refundRequestedLei ++
            missingIfNone (.inputFact "f_available_funds_lei" []) f.availableFundsLei ++
            missingIfNone (.inputFact "f_monthly_excise_acquisitions_lei" []) f.monthlyExciseAcquisitionsLei ++
            (if f.revokedCompanyHadArrearsOrInsolvencyArt367_1_3_7_d != some false then
              missingIfNone (.inputFact "f_majority_owner_or_admin_revoked_excise_company_last10_y" [])
                f.majorityOwnerOrAdminRevokedExciseCompanyLast10Y
            else []) ++
            (if f.majorityOwnerOrAdminRevokedExciseCompanyLast10Y == some true then
              missingIfNone (.inputFact "f_revoked_company_had_arrears_or_insolvency_art367_1_3_7_d" [])
                f.revokedCompanyHadArrearsOrInsolvencyArt367_1_3_7_d
            else []) ++
            (if f.refundRequestedLei.any (· > 0) then
              missingIfNone (.inputFact "f_refund_disallowed_by_audit_lei" []) f.refundDisallowedByAuditLei
            else []) }
    | some true =>
        let first := f.firstSwornDeclarationDay
        let filed := if first.isSome then some true else f.swornQuantityDeclarationFiledArt375_1_1
        let cessation := first.map (fun d => addMonths d 36)
        let cessationDate : Art370DateStatus :=
          match cessation with
          | some d => .determined d
          | none => if filed == some false then .notApplicable else .pendingEvidence
        let ceased : Option Bool :=
          match cessation with
          | none => if filed == some false then some false else none
          | some d =>
            if f.asOfDay < d then some false
            else f.anafArrearsGuaranteeExecAndEnforcementDuring36M.map (!·)
        match ceased with
        | some true =>
          ⟨.highRiskCeasedAfter36Months, .yes, .notApplicable, .notApplicable, .notApplicable, cessationDate, .yes, []⟩
        | none =>
          let ceasedMf : List FactKey :=
            if f.firstSwornDeclarationDay.isNone then
              missingIfNone (.inputFact "f_sworn_quantity_declaration_filed_art375_1_1" [])
                f.swornQuantityDeclarationFiledArt375_1_1 ++
              [.inputFact "f_first_sworn_declaration_date" []]
            else
              missingIfNone (.inputFact "f_anaf_arrears_guarantee_exec_and_enforcement_during36_m" [])
                f.anafArrearsGuaranteeExecAndEnforcementDuring36M
          ⟨.needsEvidence, .yes, .notApplicable, .pendingEvidence, .pendingEvidence, cessationDate, .pendingEvidence, ceasedMf⟩
        | some false =>
          let (latest, timely) : Art370DateStatus × Option Bool :=
            match f.declaredQuantityExhaustionDay with
            | none =>
              if f.quantityExhaustionExpectedArt375_1_2 == some false || filed == some false then
                (.notApplicable, some true)
              else (.pendingEvidence, none)
            | some exDay =>
              (.determined (exDay - 3), f.exhaustionNoticeToAuthorityDay.map (fun d => decide (d ≤ exDay - 3)))
          let activeComp := optAnd filed (optAnd f.art348GuaranteeConstitutedArt375_1_1 timely)
          let st : Art375HighRiskStatus :=
            match activeComp with
            | some true => .highRiskActiveCompliant
            | some false => .highRiskActiveNonCompliant
            | none => .needsEvidence
          let activeMf : List FactKey :=
            if st != .needsEvidence then []
            else
              missingIfNone (.inputFact "f_art348_guarantee_constituted_art375_1_1" [])
                f.art348GuaranteeConstitutedArt375_1_1 ++
              (if f.declaredQuantityExhaustionDay.isSome then
                missingIfNone (.inputFact "f_exhaustion_notice_to_authority_date" []) f.exhaustionNoticeToAuthorityDay
              else if f.quantityExhaustionExpectedArt375_1_2 == some true || f.exhaustionNoticeToAuthorityDay.isSome then
                missingIfNone (.inputFact "f_declared_quantity_exhaustion_date" []) f.declaredQuantityExhaustionDay
              else
                missingIfNone (.inputFact "f_quantity_exhaustion_expected_art375_1_2" [])
                  f.quantityExhaustionExpectedArt375_1_2)
          { status := st
            anyArt367_1_3CriterionTriggered := .yes
            notifyingAuthorityArt375_1_4 := .authorizationCommissionArt375_1_4
            exhaustionNoticeLatestDayArt375_1_2 := latest
            exhaustionNoticeTimelyArt375_1_2 := if latest == .notApplicable then .notApplicable else toBoolOut timely
            cessationEligibleFromDayArt375_1_5 := cessationDate
            highRiskCeasedArt375_1_5 := .no
            missingFacts := activeMf }

/-!
## 8. Non-Transferability of Registered Consignee Authorization (`Art. 376(1)-(2)`)
-/

inductive Art376TransferScenario where
  | attemptedTransferToAnotherPersonArt376_1
  | saleOfReceiptLocationToNewOwnerArt376_2
  | unchangedNamedConsigneeOperating
deriving DecidableEq, Repr

inductive Art376TransferStatus where
  | authorizationRemainsWithNamedHolder
  | transferProhibited
  | transferProhibitedNewAuthorizationRequired
  | needsEvidence
deriving DecidableEq, Repr

structure Art376TransferFacts where
  scenario : Art376TransferScenario
  newOwnerIntendsToReceiveSuspendedGoods : Option Bool
deriving DecidableEq, Repr

structure Art376TransferResult where
  status : Art376TransferStatus
  issuedExclusivelyToNamedConsigneeArt376_1 : Art370BoolStatus
  authorizationTransferableArt376_1 : Art370BoolStatus
  transfersToNewOwnerOnLocationSaleArt376_2 : Art370BoolStatus
  newOwnerMustObtainOwnAuthorizationArt376_2 : Art370BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 376(1)` and `Art. 376(2)`:
    - `(1)`: registered consignee authorizations are issued solely to the named consignee and are strictly
      non-transferable.
    - `(2)`: upon sale of the receipt location, the authorization NEVER transfers to the new owner. -/
def evalArt376ConsigneeNonTransferability (f : Art376TransferFacts) : Art376TransferResult :=
  match f.scenario with
  | .unchangedNamedConsigneeOperating =>
      ⟨.authorizationRemainsWithNamedHolder, .yes, .no, .no, .notApplicable, []⟩
  | .attemptedTransferToAnotherPersonArt376_1 =>
      ⟨.transferProhibited, .yes, .no, .no, .notApplicable, []⟩
  | .saleOfReceiptLocationToNewOwnerArt376_2 =>
      let status := match f.newOwnerIntendsToReceiveSuspendedGoods with
        | some true => Art376TransferStatus.transferProhibitedNewAuthorizationRequired
        | some false => .transferProhibited
        | none => .needsEvidence
      ⟨status, .yes, .no, .no, toBoolOut f.newOwnerIntendsToReceiveSuspendedGoods,
        if status == .needsEvidence then [.inputFact "f_new_owner_intends_to_receive_suspended_goods" []] else []⟩

/-!
## 9. Revocation, High-Risk 3-Day Revocation, Communication, Surrender & Appeals (`Art. 377(1), (1^1), (1^2), (2), (4), (5)`)
-/

inductive Art377CommunicationMethod where
  | fiscalDomicileDeliveryCpf47_8_10
  | fiscalDomicileDoorNoticePostingCpf47_9
  | generalCommunicationArt377_2
  | otherUnlistedMethod
deriving DecidableEq, Repr

inductive Art377RevocationMeasure where
  | noneEstablished
  | mandatoryHighRiskRevocation3DaysArt377_1_1
  | revocationArt377_1
  | voluntarySurrenderRevocationArt377_1_e_2
deriving DecidableEq, Repr

inductive Art377RevocationStatus where
  | revocationEstablished
  | surrenderNoticeNonCompliantArt377_2
  | noRevocationGround
  | invalidCommunication
  | outsideHolidayCalendar2025_2032
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art377RevocationFacts where
  -- Art. 377(1^1) mandatory high-risk revocation (max 3 calendar days from control proposal)
  isHighFiscalRiskConsignee : Bool
  controlBodyProposedHighRiskRevocation : Option Bool
  breachedArt348_1_1OrArt375_1_1_1_2 : Option Bool
  exceededDeclaredQuantityArt375_1_1 : Option Bool
  controlProposalReceivedDay : Option Day
  revocationDecisionIssuedDay : Option Day
  -- Art. 377(1)(a)-(e) standard revocation grounds
  art375BreachOtherThan1_eArt377_1_a : Option Bool
  anafArrearsOverdueDaysArt377_1_b : Option Nat
  naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt377_1_cd : Option Bool
  voluntarySurrenderRequestedArt377_1_e : Option Bool
  -- Art. 377(2) 60-day advance surrender notice
  surrenderNoticeSubmittedDay : Option Day
  intendedSurrenderEffectiveDay : Option Day
  -- Art. 377(1^2) & (2) communication & Art. 377(4)-(5) appeal
  communicationMethod : Option Art377CommunicationMethod
  recipientRefusedDeliveryCpf47_10 : Option Bool
  communicationOrDoorPostingDay : Option Day
  administrativeAppealFiled : Option Bool
deriving DecidableEq, Repr

structure Art377RevocationResult where
  status : Art377RevocationStatus
  applicableMeasure : Art377RevocationMeasure
  mandatory3DayDecisionDeadlineArt377_1_1 : Art370DateStatus
  decisionIssuedWithin3DaysArt377_1_1 : Art370BoolStatus
  surrenderNoticeLatestDayArt377_2 : Art370DateStatus
  communicationChannelValidArt377_1_2 : Art370BoolStatus
  effectiveFromDayArt377_1_2_2 : Art370DateStatus
  appealForumArt377_4 : Art374AppealForum
  appealSuspendsEffectsArt377_5 : Art370BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Art. 377(1^2) applies to the high-risk holder even on ordinary grounds.
    For other holders only refusal makes posting itself effective (CPF Art. 47(10)-(11)). -/
private def validService (f : Art377RevocationFacts) : Option Bool :=
  match f.communicationMethod with
  | none => none
  | some .fiscalDomicileDeliveryCpf47_8_10 => some true
  | some .fiscalDomicileDoorNoticePostingCpf47_9 =>
      if f.isHighFiscalRiskConsignee then some true else f.recipientRefusedDeliveryCpf47_10
  | some .generalCommunicationArt377_2 => some (!f.isHighFiscalRiskConsignee)
  | some .otherUnlistedMethod => some false

private def hasRevocationDecision (status : Art377RevocationStatus) (measure : Art377RevocationMeasure)
    (issued : Option Day) : Bool :=
  match status with
  | .revocationEstablished => true
  | .needsEvidence | .invalidCommunication | .surrenderNoticeNonCompliantArt377_2 =>
    measure != .noneEstablished && issued.isSome
  | _ => false

private def effectiveDate (status : Art377RevocationStatus) (valid : Art370BoolStatus)
    (served : Option Day) : Art370DateStatus :=
  match status, valid, served with
  | .revocationEstablished, .yes, some d => .determined d
  | .needsEvidence, .yes, _ | .needsEvidence, .pendingEvidence, _ => .pendingEvidence
  | _, _, _ => .notApplicable

private def appealSuspension (decisionExists : Bool) : Art370BoolStatus :=
  if decisionExists then .no else .notApplicable

/-- Evaluates `Art. 377(1), (1^1), (1^2), (2), (4), (5)`:
    - Precedence: `Art. 377(1^1)` mandatory 3-calendar-day high-fiscal-risk revocation (on control proposal
      for `Art. 348(1^1)`/`Art. 375(1^1)-(1^2)` breach OR exceeding declared quantity) dominates standard
      `Art. 377(1)(a)-(d)` grounds (where `(1)(a)` excludes `Art. 375(1)(e)` monthly reporting and `(1)(b)`
      triggers strictly at `anafArrearsOverdueDaysArt377_1_b > 30`), which in turn dominate `(1)(e)` voluntary
      surrender (requiring at least 60 calendar days' advance notice under `(2)`).
    - `Art. 377(1^2)`: high-risk revocation must be communicated by delivery at fiscal domicile (`CPF Art. 47(8)-(10)`)
      or door notice posting (`CPF Art. 47(9)`), deemed communicated on the posting date.
    - `Art. 377(2)`: revocation takes effect on the date of communication.
    - `Art. 377(4), (5)`: appealable to MF central appeals structure; administrative challenge NEVER suspends
      legal effects of an issued decision. -/
def evalArt377ConsigneeRevocationAndAppeals (f : Art377RevocationFacts) : Art377RevocationResult :=
  let hrGround : Option Bool :=
    if !f.isHighFiscalRiskConsignee then some false
    else
      let hrBreach := optOr f.breachedArt348_1_1OrArt375_1_1_1_2 f.exceededDeclaredQuantityArt375_1_1
      optAnd f.controlBodyProposedHighRiskRevocation hrBreach
  let arrears30Trig : Option Bool := f.anafArrearsOverdueDaysArt377_1_b.map (fun d => decide (d > 30))
  let stdGround : Option Bool :=
    optOr f.art375BreachOtherThan1_eArt377_1_a
      (optOr arrears30Trig f.naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt377_1_cd)
  -- A lower-priority ground cannot settle the measure while a higher one is unresolved.
  let measure : Art377RevocationMeasure :=
    match hrGround, stdGround, f.voluntarySurrenderRequestedArt377_1_e with
    | some true, _, _ => .mandatoryHighRiskRevocation3DaysArt377_1_1
    | some false, some true, _ => .revocationArt377_1
    | some false, some false, some true => .voluntarySurrenderRevocationArt377_1_e_2
    | _, _, _ => .noneEstablished
  let mandatory := measure == .mandatoryHighRiskRevocation3DaysArt377_1_1
  let surrender := measure == .voluntarySurrenderRevocationArt377_1_e_2
  let issued := f.revocationDecisionIssuedDay
  let served := f.communicationOrDoorPostingDay
  let proposal := f.controlProposalReceivedDay
  let channel := validService f
  -- The express maximum is three calendar days. Apply CPC Art. 181(2) to the last day.
  let deadline := proposal.bind (fun day => unwrapVerdictDay (evalNextWorkingDayVerdict (day + 3)))
  let outside := mandatory && proposal.isSome && deadline.isNone
  let invalid := precedes served issued ||
    (mandatory && (precedes issued proposal || precedes served proposal)) ||
    (surrender && (precedes issued f.surrenderNoticeSubmittedDay || precedes served f.surrenderNoticeSubmittedDay))
  let late := match f.surrenderNoticeSubmittedDay with
    | none => false
    | some notice =>
      precedes f.intendedSurrenderEffectiveDay (some (notice + 60)) ||
      (channel == some true && precedes served (some (notice + 60)))
  let status : Art377RevocationStatus :=
    if measure == .noneEstablished then
      if hrGround == some false && stdGround == some false && f.voluntarySurrenderRequestedArt377_1_e == some false
      then .noRevocationGround else .needsEvidence
    else if invalid then .invalidInput
    else if outside then .outsideHolidayCalendar2025_2032
    else if surrender && late then .surrenderNoticeNonCompliantArt377_2
    else if channel == some false then .invalidCommunication
    else if (mandatory && proposal.isNone) || issued.isNone || served.isNone || channel.isNone ||
            (surrender && (f.intendedSurrenderEffectiveDay.isNone || f.surrenderNoticeSubmittedDay.isNone)) then
      .needsEvidence
    else .revocationEstablished
  let operative := measure != .noneEstablished && status != .invalidInput && !outside
  let selectedDate (d : Option Day) : Art370DateStatus :=
    match d with | some day => .determined day | none => .pendingEvidence
  let timely := do
    let decision ← issued
    let due ← deadline
    return decide (decision ≤ due)
  let decisionExists := hasRevocationDecision status measure issued
  let channelOut := if operative then toBoolOut channel else .notApplicable
  let mf377 : List FactKey :=
    if status != .needsEvidence then []
    else if measure == .noneEstablished then
      let hasViolTrue := f.breachedArt348_1_1OrArt375_1_1_1_2 == some true ||
        f.exceededDeclaredQuantityArt375_1_1 == some true
      let bothViolFalse := f.breachedArt348_1_1OrArt375_1_1_1_2 == some false &&
        f.exceededDeclaredQuantityArt375_1_1 == some false
      if f.isHighFiscalRiskConsignee && f.controlBodyProposedHighRiskRevocation != some false && !bothViolFalse then
        missingIfNone (.inputFact "f_control_body_proposed_high_risk_revocation" [])
          f.controlBodyProposedHighRiskRevocation ++
        (if hasViolTrue then [] else
          missingIfNone (.inputFact "f_breached_art348_1_1_or_art375_1_1_1_2" [])
            f.breachedArt348_1_1OrArt375_1_1_1_2 ++
          missingIfNone (.inputFact "f_exceeded_declared_quantity_art375_1_1" [])
            f.exceededDeclaredQuantityArt375_1_1)
      else
        missingIfNone (.inputFact "f_art375_breach_other_than1_e_art377_1_a" []) f.art375BreachOtherThan1_eArt377_1_a ++
        missingIfNone (.inputFact "f_anaf_arrears_overdue_days_art377_1_b" []) f.anafArrearsOverdueDaysArt377_1_b ++
        missingIfNone (.inputFact "f_natural_or_legal_or_admin_art364_1_d_conviction_or_deferred_art377_1_cd" [])
          f.naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt377_1_cd ++
        missingIfNone (.inputFact "f_voluntary_surrender_requested_art377_1_e" []) f.voluntarySurrenderRequestedArt377_1_e
    else
      (if measure == .mandatoryHighRiskRevocation3DaysArt377_1_1 then
        missingIfNone (.inputFact "f_control_proposal_received_date" []) f.controlProposalReceivedDay
      else if measure == .voluntarySurrenderRevocationArt377_1_e_2 then
        missingIfNone (.inputFact "f_intended_surrender_effective_date" []) f.intendedSurrenderEffectiveDay ++
        missingIfNone (.inputFact "f_surrender_notice_submitted_date" []) f.surrenderNoticeSubmittedDay
      else []) ++
      missingIfNone (.inputFact "f_revocation_decision_issued_date" []) f.revocationDecisionIssuedDay ++
      missingIfNone (.inputFact "f_communication_method" []) f.communicationMethod ++
      missingIfNone (.inputFact "f_communication_or_door_posting_date" []) f.communicationOrDoorPostingDay ++
      (if !f.isHighFiscalRiskConsignee && f.communicationMethod == some .fiscalDomicileDoorNoticePostingCpf47_9 then
        missingIfNone (.inputFact "f_recipient_refused_delivery_cpf47_10" []) f.recipientRefusedDeliveryCpf47_10
      else [])
  { status := status
    applicableMeasure := measure
    mandatory3DayDecisionDeadlineArt377_1_1 :=
      if operative && mandatory then selectedDate deadline else .notApplicable
    decisionIssuedWithin3DaysArt377_1_1 :=
      if operative && mandatory then toBoolOut timely else .notApplicable
    surrenderNoticeLatestDayArt377_2 :=
      if operative && surrender then selectedDate (f.intendedSurrenderEffectiveDay.map (· - 60)) else .notApplicable
    communicationChannelValidArt377_1_2 := channelOut
    effectiveFromDayArt377_1_2_2 := effectiveDate status channelOut served
    appealForumArt377_4 :=
      if decisionExists && f.administrativeAppealFiled == some true then .mfCentralAppealsStructureArt374_2
      else .notApplicable
    appealSuspendsEffectsArt377_5 := appealSuspension decisionExists
    missingFacts := mf377 }

/-!
## 10. Universal Kernel-Checked Statutory Invariants & Boundary Proofs
-/

/-- **Universal Theorem (`Art. 370(2)`)**: A registered consignee is NEVER permitted to produce,
    transform, hold, store, or dispatch excisable goods under excise duty suspension. -/
theorem art370_2_never_produce_store_or_dispatch_under_suspension (f : Art370_371Facts) :
    (evalArt370And371ConsigneeScopeAndActivity f).suspendedProductionStorageOrDispatchPermittedArt370_2 = .no := by
  dsimp only [evalArt370And371ConsigneeScopeAndActivity]
  cases f.activityKind
  · cases f.consigneeMode <;> rfl
  · rfl
  · rfl
  · rfl
  · cases f.consigneeMode <;> rfl

/-- **Universal Theorem (`Art. 372(1),(3)`)**: Any non-negative-arrears application with zero declared
    receipt locations is ALWAYS rejected under `Art. 372(3)`. -/
theorem art372_3_zero_locations_always_rejected (f : Art372ConditionsFacts)
    (hZeroLoc : f.numberOfDeclaredReceiptLocations = 0)
    (hArrNonNeg : match f.anafTaxArrearsLeiArt372_4_d with | some a => ¬ (a < 0) | none => True) :
    (evalArt372ConsigneeAuthorizationConditions f).status = .rejectedMissingLocationOrRegistrationArt372_3 ∧
    (evalArt372ConsigneeAuthorizationConditions f).authorizationEligibleArt372 = .no := by
  unfold evalArt372ConsigneeAuthorizationConditions
  cases hA : f.anafTaxArrearsLeiArt372_4_d with
  | none =>
      simp [hZeroLoc]
  | some a =>
      rw [hA] at hArrNonNeg
      simp [hZeroLoc, hArrNonNeg]

/-- **Universal Theorem (`Art. 372(4)(d)`)**: Positive ANAF tax arrears ALWAYS disqualify registered
    consignee authorization whenever at least one location is declared (unless already rejected on locations). -/
theorem art372_4_d_positive_anaf_arrears_disqualifies (f : Art372ConditionsFacts) (a : Rat)
    (hArr : f.anafTaxArrearsLeiArt372_4_d = some a)
    (hNotNeg : ¬ (a < 0)) (hNeZero : a ≠ 0) :
    (evalArt372ConsigneeAuthorizationConditions f).authorizationEligibleArt372 = .no := by
  have hOptAndFalse : ∀ x : Option Bool, optAnd x (some false) = some false := by
    intro x
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  have hOptAndFalseL : ∀ x : Option Bool, optAnd (some false) x = some false := by
    intro x
    cases x <;> rfl
  unfold evalArt372ConsigneeAuthorizationConditions
  by_cases hLoc : f.numberOfDeclaredReceiptLocations == 0
  · simp [hArr, hNotNeg, hLoc]
  · simp only [hArr, hNotNeg, decide_false, Bool.false_eq_true, ↓reduceIte, hLoc,
      Option.map_some, beq_iff_eq, hNeZero, hOptAndFalseL, hOptAndFalse]
    cases optAnd (if f.numberOfDeclaredReceiptLocations > 1 then f.multiLocationDeclarationAttachedArt372_2 else some true)
        f.onrcRegistrationProofForAllLocationsArt372_1_2 with
    | none => rfl
    | some b => cases b <;> rfl

/-- **Universal Theorem (`Art. 373(2)`)**: Tacit approval NEVER applies to registered consignee authorization. -/
theorem art373_2_tacit_approval_never_applies (f : Art373_374LifecycleFacts) :
    (evalArt373And374IssuanceAmendmentAndRefusal f).tacitApprovalAppliesArt373_2 = .no := by
  unfold evalArt373And374IssuanceAmendmentAndRefusal
  dsimp only
  split <;> repeat (first | rfl | split)

/-- **Universal Theorem (`Art. 376(1)-(2)`)**: Registered consignee authorizations are NEVER transferable,
    and NEVER pass to a new owner upon sale of the receipt location. -/
theorem art376_authorization_never_transferable (f : Art376TransferFacts) :
    (evalArt376ConsigneeNonTransferability f).authorizationTransferableArt376_1 = .no ∧
    (evalArt376ConsigneeNonTransferability f).transfersToNewOwnerOnLocationSaleArt376_2 = .no := by
  cases f with
  | mk scen intend => cases scen <;> simp [evalArt376ConsigneeNonTransferability]

/-- **Universal Theorem (`Art. 377(5)`)**: Challenging a registered consignee revocation decision NEVER
    suspends its legal effects during administrative appeal resolution. -/
theorem art377_5_appeal_never_suspends_revocation (f : Art377RevocationFacts) :
    (evalArt377ConsigneeRevocationAndAppeals f).appealSuspendsEffectsArt377_5 = .no ∨
    (evalArt377ConsigneeRevocationAndAppeals f).appealSuspendsEffectsArt377_5 = .notApplicable := by
  have h (issued : Bool) : appealSuspension issued = .no ∨ appealSuspension issued = .notApplicable := by
    cases issued <;> decide
  unfold evalArt377ConsigneeRevocationAndAppeals
  apply h

/-- Every established decision has a non-suspensive appeal, even when no appeal was filed. -/
theorem art377_5_established_appeal_effect (f : Art377RevocationFacts)
    (h : (evalArt377ConsigneeRevocationAndAppeals f).status = .revocationEstablished) :
    (evalArt377ConsigneeRevocationAndAppeals f).appealSuspendsEffectsArt377_5 = .no := by
  let r := evalArt377ConsigneeRevocationAndAppeals f
  change appealSuspension (hasRevocationDecision r.status r.applicableMeasure f.revocationDecisionIssuedDay) = .no
  change r.status = _ at h
  rw [h]
  rfl

/-- Only valid service of an established decision can produce an effective date. -/
theorem art377_effect_requires_service (f : Art377RevocationFacts) (d : Day)
    (h : (evalArt377ConsigneeRevocationAndAppeals f).effectiveFromDayArt377_1_2_2 = .determined d) :
    (evalArt377ConsigneeRevocationAndAppeals f).communicationChannelValidArt377_1_2 = .yes ∧
    f.communicationOrDoorPostingDay = some d := by
  let r := evalArt377ConsigneeRevocationAndAppeals f
  change effectiveDate r.status r.communicationChannelValidArt377_1_2 f.communicationOrDoorPostingDay = _ at h
  change r.communicationChannelValidArt377_1_2 = _ ∧ _
  generalize r.status = st at h
  generalize r.communicationChannelValidArt377_1_2 = valid at h ⊢
  generalize f.communicationOrDoorPostingDay = day at h ⊢
  cases st <;> cases valid <;> cases day <;> simp [effectiveDate] at h ⊢ <;> assumption

/-- **Boundary Proofs (`Art. 371(2), 373(1),(4),(5), 375(1)(e), 377(1^1)`)**:
    - Occasional consignee direct delivery prohibited (`HG pct. 43(4)`).
    - Standard 60-day CPF Art. 75 issuance + 1st-of-next-month 36-month validity; occasional 12-month validity.
    - Feb 2026 monthly summary due 15 Mar (Sunday) rolls to Mon 16 Mar 2026 via CPF Art. 75.
    - `Art. 377(1^1)` overrides with 3-day mandatory revocation. -/
theorem art370_377_statutory_boundaries :
    let occDirect := evalArt370And371ConsigneeScopeAndActivity {
      consigneeMode := .occasionalRegisteredConsigneeArt371_2
      activityKind := .directDeliveryUnderSuspensionHg43_3_4
      holdsValidCommissionAuthorizationArt371_1 := some true
      applicationFiledInPrescribedFormArt371_3 := some true
      endUserAuthorizationValidHg42_3 := none
      withinEndUserTypesAndQuantitiesHg42_3 := none
      applicationAtCommissionSecretariatHg42_3 := none
      euWarehousekeeperContractsAndExciseCodesHg42_3 := none
      otherEndUserEnclosuresHg42_3 := none
      directDeliveryRequirementsMetHg124 := none
      singleConsignorOnlyArt371_2 := some true
      withinAuthorizedQuantityLimitArt371_2 := some true
      withinLimitedAuthorizedPeriodArt371_2 := some true
    }
    let stdIss := evalArt373And374IssuanceAmendmentAndRefusal {
      operationKind := .initialIssuanceStandardArt373_1_4
      completeDossierSubmittedDay := some (ymd 2026 5 1)
      authorizationIssuedDay := some (ymd 2026 6 18)
      allMandatoryArt373_3ElementsIncluded := some true
      guaranteeProofSubmittedDayArt373_4 := some (ymd 2026 6 20)
      guaranteeInApprovedAmountAndFormArt373_4 := some true
      endUserAuthorizationLastValidDayHg44_3 := none
      materialErrorAndOriginalStartPreservedHg44_6 := none
      priorNoticeAndReasonsGivenBeforeExOfficioAmendment := none
      amendmentRequestCompliantWithHg44_7 := none
      refusalCommunicatedInWritingWithReasons := none
    }
    let occIss := evalArt373And374IssuanceAmendmentAndRefusal {
      operationKind := .initialIssuanceOccasionalArt373_1_5
      completeDossierSubmittedDay := some (ymd 2026 5 1)
      authorizationIssuedDay := some (ymd 2026 5 20)
      allMandatoryArt373_3ElementsIncluded := some true
      guaranteeProofSubmittedDayArt373_4 := none
      guaranteeInApprovedAmountAndFormArt373_4 := none
      endUserAuthorizationLastValidDayHg44_3 := none
      materialErrorAndOriginalStartPreservedHg44_6 := none
      priorNoticeAndReasonsGivenBeforeExOfficioAmendment := none
      amendmentRequestCompliantWithHg44_7 := none
      refusalCommunicatedInWritingWithReasons := none
    }
    let febRep := evalArt375CoreObligationsAndLocations {
      checkKind := .monthlyAcquisitionReportArt375_1_e
      guaranteePostedBeforeDispatchArt375_1_a := none
      receivedGoodsRecordedAtMovementEndArt375_1_b := none
      authorityReceiptControlAcceptedArt375_1_c := none
      art372ConditionsMaintainedContinuouslyArt375_1_d := none
      reportingYear := some 2026
      reportingMonth := some 2
      reportSubmittedDay := some (ymd 2026 3 16)
      tradeRegisterChangeRegisteredDay := none
      intendedNewProductReceiptDay := none
      changeNoticeSubmittedDay := none
      addendumOrResolutionAttachedHg44_7_b := none
      onrcMentionsCertificateAttachedHg44_7_b := none
      applicableRecordsAndRegistrationAttachedHg44_7_b := none
      productListWithCodesAndAnnualQuantityHg44_7_c := none
      newLocationPreviouslyDeclared := none
    }
    let hrRev := evalArt377ConsigneeRevocationAndAppeals {
      isHighFiscalRiskConsignee := true
      controlBodyProposedHighRiskRevocation := some true
      breachedArt348_1_1OrArt375_1_1_1_2 := some false
      exceededDeclaredQuantityArt375_1_1 := some true
      controlProposalReceivedDay := some (ymd 2026 6 1)
      revocationDecisionIssuedDay := some (ymd 2026 6 4)
      art375BreachOtherThan1_eArt377_1_a := some false
      anafArrearsOverdueDaysArt377_1_b := some 30
      naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt377_1_cd := some false
      voluntarySurrenderRequestedArt377_1_e := some false
      surrenderNoticeSubmittedDay := none
      intendedSurrenderEffectiveDay := none
      communicationMethod := some .fiscalDomicileDoorNoticePostingCpf47_9
      recipientRefusedDeliveryCpf47_10 := none
      communicationOrDoorPostingDay := some (ymd 2026 6 5)
      administrativeAppealFiled := some true
    }
    occDirect.status = .directDeliveryProhibitedForOccasionalHg43_4 ∧
    stdIss.issuanceDeadline60DaysArt373_1 = .determined (ymd 2026 7 1) ∧
    stdIss.validityStartDayArt373_4_5 = .determined (ymd 2026 7 1) ∧
    stdIss.validityExpiryDayArt373_5OrHg44_2 = .determined (ymd 2029 6 30) ∧
    occIss.validityStartDayArt373_4_5 = .determined (ymd 2026 5 20) ∧
    occIss.validityExpiryDayArt373_5OrHg44_2 = .determined (ymd 2027 5 19) ∧
    febRep.status = .compliant ∧
    febRep.statutoryDeadline = .determined (ymd 2026 3 16) ∧
    febRep.breachExcludedFromArt377_1_aRevocation = .yes ∧
    hrRev.applicableMeasure = .mandatoryHighRiskRevocation3DaysArt377_1_1 ∧
    hrRev.mandatory3DayDecisionDeadlineArt377_1_1 = .determined (ymd 2026 6 4) ∧
    hrRev.decisionIssuedWithin3DaysArt377_1_1 = .yes ∧
    hrRev.communicationChannelValidArt377_1_2 = .yes ∧
    hrRev.effectiveFromDayArt377_1_2_2 = .determined (ymd 2026 6 5) ∧
    hrRev.appealSuspendsEffectsArt377_5 = .no := by
  decide +kernel

theorem art370_377_missing_facts_checks :
    let febMissing := evalArt375CoreObligationsAndLocations {
      checkKind := .monthlyAcquisitionReportArt375_1_e
      guaranteePostedBeforeDispatchArt375_1_a := none
      receivedGoodsRecordedAtMovementEndArt375_1_b := none
      authorityReceiptControlAcceptedArt375_1_c := none
      art372ConditionsMaintainedContinuouslyArt375_1_d := none
      reportingYear := some 2026
      reportingMonth := some 2
      reportSubmittedDay := none
      tradeRegisterChangeRegisteredDay := none
      intendedNewProductReceiptDay := none
      changeNoticeSubmittedDay := none
      addendumOrResolutionAttachedHg44_7_b := none
      onrcMentionsCertificateAttachedHg44_7_b := none
      applicableRecordsAndRegistrationAttachedHg44_7_b := none
      productListWithCodesAndAnnualQuantityHg44_7_c := none
      newLocationPreviouslyDeclared := none
    }
    let revMissing := evalArt377ConsigneeRevocationAndAppeals {
      isHighFiscalRiskConsignee := true
      controlBodyProposedHighRiskRevocation := none
      breachedArt348_1_1OrArt375_1_1_1_2 := some false
      exceededDeclaredQuantityArt375_1_1 := some true
      controlProposalReceivedDay := none
      revocationDecisionIssuedDay := none
      art375BreachOtherThan1_eArt377_1_a := none
      anafArrearsOverdueDaysArt377_1_b := none
      naturalOrLegalOrAdminArt364_1_dConvictionOrDeferredArt377_1_cd := none
      voluntarySurrenderRequestedArt377_1_e := none
      surrenderNoticeSubmittedDay := none
      intendedSurrenderEffectiveDay := none
      communicationMethod := none
      recipientRefusedDeliveryCpf47_10 := none
      communicationOrDoorPostingDay := none
      administrativeAppealFiled := none
    }
    febMissing.missingFacts = [.inputFact "f_report_submitted_date" []] ∧
    revMissing.missingFacts = [.inputFact "f_control_body_proposed_high_risk_revocation" []] := by
  decide +kernel

end RoFiscal.Articles.Art370_377
