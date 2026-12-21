-- ABOUTME: Implements Fiscal Code Arts. 401, 402, 415, and 417 (Title VIII excise movements, e-AD, duty-paid e-SAD/guarantees, and distance selling).
-- ABOUTME: Enforces cross-border Art. 336 pt. 8 / 401(2) routes, HG 1/2016 pct. 124/126/137/138/139 rules, CPF Art. 75 deadlines, and universal proofs.

import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art401_417

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-! ## Pinned statutory leaves (Legislative CI) -/

/-- The 34 provisions of Arts. 401, 402, 415 and 417 that this module implements. `Art. 417(5)` only enables
    external agreements and stays outside the calculation. -/
def art401_417_cites : List RoFiscal.Corpus.Cite := [
  { art := 40100, para := 100, textSha := 0xfe6286886ff5747bf1ac994041e61c465415058c467a66803888965ba7fa9ce6 },
  { art := 40100, para := 200, textSha := 0xebc26ffed3a4e8e912a1d278a4a1144f86a51cee2a58ae5bc187d94c93aa3fa8 },
  { art := 40100, para := 300, textSha := 0x371c5ba1d73380338736c879d5c76b275cd56969c9db69a4c9bec15b86cb5ff6 },
  { art := 40100, para := 400, textSha := 0xa145f19bf07ff3f0fb5d58f03f04cc5eec65c20489d1f39ca78671610bd96d98 },
  { art := 40100, para := 500, textSha := 0x44a99773ffd68577561203bca10fc2117180160aa4e608ed1feac4ccd1429709 },
  { art := 40100, para := 600, textSha := 0x24ce1363bb7395e73649bc884542f77299acdfb1815cdce77e08a7895a99765b },
  { art := 40100, para := 700, textSha := 0x2742f5c480877ad55e93086e8c21890cdba66dd54126a7b4b89c29f143dacede },
  { art := 40100, para := 800, textSha := 0x5677fe97424a853ed8c79cab32b920850cf92e282395db1421e5468c664bf964 },
  { art := 40200, para := 100, textSha := 0x92071f7d58d55c3c852420d8897d0ec74a74db27dc7611f9ab45f2ab83671dee },
  { art := 40200, para := 200, textSha := 0x8d7245507c5ce41a2d7178d0b06da49d7493ef9a3455b3f4bb717b25f4e4078f },
  { art := 40200, para := 300, textSha := 0x43a5dd4d260e58972b383865ab6052f82ede5fe9d8b74ecb58a21b4e703c6065 },
  { art := 40200, para := 400, textSha := 0xebb6ce8dbb05b386a767cb616d00e882b0d60fd8420890c53afadc0e7f14e938 },
  { art := 40200, para := 600, textSha := 0xfb5d01cc08a458189417dd96f27700d6c92688db4e62d1697fe52a9eb13035b3 },
  { art := 40200, para := 700, textSha := 0xd59df535b47f89af0da7a387e3753c4c7f67f84f5eca7be35e9a3aa9219135a0 },
  { art := 40200, para := 800, textSha := 0xbaaa99e3aa3fda7dc6fac75b08e8ead858efbe7f17f1d92f251893cf75a8b879 },
  { art := 40200, para := 900, textSha := 0x23ddd1cafcb1a9ad9a6c6c65e0c8435bca55b64e4fc141f79cd8b3e0eb86e557 },
  { art := 40200, para := 1000, textSha := 0x7efa04d5796876ebbbd09b454e34a981932ace6529fd6366f95a84e129098078 },
  { art := 40200, para := 1001, textSha := 0x180bc86098b887c22a5b06b9ba4e386acbb3a22a077f9057af1b2af4744b41d0 },
  { art := 40200, para := 1100, textSha := 0xb567cdb47fa898140dd7fa621d4a397f62dfb6d1145d32f4c789d09086656b26 },
  { art := 40200, para := 1201, textSha := 0x4d77c85c8f9a3ad7b95e710984c44ed957abdac3f2a24f21095b8d93055ece86 },
  { art := 40200, para := 1300, textSha := 0x56958e5fa00ed92277a303f0692e881e394623655f11afeb2499d76163982a26 },
  { art := 41500, para := 100, textSha := 0xf8b3b81b1f732bf763bee0472919909fe0005433d98f9b9c664cb901a420c918 },
  { art := 41500, para := 200, textSha := 0x2507ae0fd4cc421b1be11ee1b5e6f762b93dacc2f5e70de524c086f8d13692ec },
  { art := 41500, para := 300, textSha := 0xb03468f9a2ba3b0048cffffe71d45b27fa9326e256188945901ecd7eaf4248e2 },
  { art := 41500, para := 400, textSha := 0x36cc765b9952b83e3054c11512bce959298d938fd3a6f31a6f2da3468ddb8583 },
  { art := 41500, para := 500, textSha := 0xc973aee73a0cf79646ca262c5ba5a907c450fda57fa40239263fe5024f930955 },
  { art := 41500, para := 600, textSha := 0x25468bf4bd43753880b8e2e3123f0c26296411684d430cdbf858b6b33b19c5b4 },
  { art := 41500, para := 700, textSha := 0x582cb6c00b63ec9c29cf7fefaf2cb88aa9eea73dced423444043f9e3dbe4d8a1 },
  { art := 41700, para := 100, textSha := 0xb572366b0cc1167c808cbcbfefafa670a6e6fd6a4f8156d3c6be9ac9bd78c059 },
  { art := 41700, para := 200, textSha := 0x261296367a9802601235e208b7840da99c139c0328f671db7c737bd77c352b8a },
  { art := 41700, para := 300, textSha := 0x5338c5688fc9ee5487baf959c2a489ddf6dc11648850f3b0ea45e00025524ae5 },
  { art := 41700, para := 400, textSha := 0x82fbd34887c6207888d41282f01383a06739cbde03caa09b14fc9b3924deff0b },
  { art := 41700, para := 600, textSha := 0x32f027205cf4a8af640de021135da499ecbcbfc263ca3af916d0f9b2bd04b120 },
  { art := 41700, para := 700, textSha := 0x6a45adf691fc4242a0ec7a5433d55b4244128423d6741986f1bcd83942256a6e }
]

/-- Every pinned provision is in force and byte-identical to the consolidated Fiscal Code corpus. -/
theorem art401_417_cites_fresh :
    art401_417_cites.length = 34 ∧
    art401_417_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

/-!
## Local Calendar Helpers (CPF Art. 75 + 2025-2032 Holiday Guard)
-/

private def stepForwardWorkingDaysAux : Nat → Nat → Day → List Day → Verdict Day
  | 0, _, cur, _ => .value cur
  | _ + 1, 0, _, _ => .blocked (.conflict 40100 40100)
  | remaining + 1, fuel + 1, cur, holidays =>
      let nextDay : Day := cur + 1
      if nextDay > holidayTableMaxDay then .blocked (.missing [.historicalText 139 1])
      else if isNonWorkingDay nextDay holidays then
        stepForwardWorkingDaysAux (remaining + 1) fuel nextDay holidays
      else
        stepForwardWorkingDaysAux remaining fuel nextDay holidays

/-- Adds `n` Romanian working days after `startDay` strictly within `[holidayTableMinDay, holidayTableMaxDay]`. -/
def addWorkingDaysVerdict (startDay : Day) (n : Nat) : Verdict Day :=
  if startDay < holidayTableMinDay ∨ startDay > holidayTableMaxDay then
    .blocked (.missing [.historicalText 139 1])
  else
    stepForwardWorkingDaysAux n (n * 10 + 32) startDay roHolidaysFullSpan

private def stepBackwardWorkingDaysAux : Nat → Nat → Day → List Day → Verdict Day
  | 0, _, cur, _ => .value cur
  | _ + 1, 0, _, _ => .blocked (.conflict 40200 40200)
  | remaining + 1, fuel + 1, cur, holidays =>
      let prevDay : Day := cur - 1
      if prevDay < holidayTableMinDay then .blocked (.missing [.historicalText 139 1])
      else if isNonWorkingDay prevDay holidays then
        stepBackwardWorkingDaysAux (remaining + 1) fuel prevDay holidays
      else
        stepBackwardWorkingDaysAux remaining fuel prevDay holidays

/-- Subtracts `n` Romanian working days before `targetDay` strictly within `[holidayTableMinDay, holidayTableMaxDay]`. -/
def subtractWorkingDaysVerdict (targetDay : Day) (n : Nat) : Verdict Day :=
  if targetDay < holidayTableMinDay ∨ targetDay > holidayTableMaxDay then
    .blocked (.missing [.historicalText 139 1])
  else
    stepBackwardWorkingDaysAux n (n * 10 + 32) targetDay roHolidaysFullSpan

/-- `Art. 417(6)` & `HG 1/2016 pct. 139(16)`: 15th of the month following `refDay`, rolled via CPF Art. 75. -/
def following15WorkingDayVerdict (refDay : Day) : Verdict Day :=
  let (y, m, _) := civilFromDays refDay
  let nominal := if m == 12 then ymd (y + 1) 1 15 else ymd y (m + 1) 15
  evalNextWorkingDayVerdict nominal

/-- `HG 1/2016 pct. 139(21)`: 25th of the month following the quarter of `paymentDay`, before any CPF Art. 75 roll. -/
def quarterly25NominalDay (paymentDay : Day) : Day :=
  let (y, m, _) := civilFromDays paymentDay
  if m ≤ 3 then ymd y 4 25
  else if m ≤ 6 then ymd y 7 25
  else if m ≤ 9 then ymd y 10 25
  else ymd (y + 1) 1 25

/-- `HG 1/2016 pct. 139(21)`: quarterly claim deadline rolled via CPF Art. 75. -/
def quarterly25WorkingDayVerdict (paymentDay : Day) : Verdict Day :=
  evalNextWorkingDayVerdict (quarterly25NominalDay paymentDay)

/-- `CPF Art. 219(1)` + `HG 1/2016 pct. 139(21)-(22)`: the 5-year term starts on 1 January after the year in
    which the refund right arose and, under `CPC Art. 181(1) pct. 3`, is completed on the corresponding day
    of the last year (`1 Jan (Y + 6)`). The right stays open on that day, as in `ProcSanctions.evalPrescription`. -/
def art219PrescriptionAnniversaryDay (paymentDay : Day) : Day :=
  let (y, _, _) := civilFromDays paymentDay
  ymd (y + 6) 1 1

/-!
## 1. Article 401 — Duty-Suspension Dispatch/Destination Routes, Import Customs Data & Lifecycle
Covers `Art. 401(1), (2), (4), (6), (7), (8)` + `Art. 336 pt. 8-9` + `HG 1/2016 pct. 126(2)`.
-/

inductive Art401SuspensiveOrigin where
  | fiscalWarehouse
  | placeOfImport
  | importInsideFiscalWarehouse
  | otherUnauthorisedOrigin
  | unknown
  deriving Repr, DecidableEq

inductive Art401DispatcherRole where
  | authorizedWarehousekeeperInAnyMs
  | registeredConsignor
  | otherOperator
  | unknown
  deriving Repr, DecidableEq

inductive Art401SuspensiveDestination where
  | anotherFiscalWarehouseArt401_2_a_1
  | registeredConsigneeArt401_2_a_2
  | euExitPlaceArt401_2_a_3
  | art395ExemptRecipientArt401_2_a_4
  | exitOfficeExternalTransitArt401_2_a_5
  | unregisteredOrRetailDestination
  | unknown
  deriving Repr, DecidableEq

inductive Art401GoodsExciseStatus where
  | standardNotReleasedForConsumption
  | zeroRateNotReleasedForConsumption
  | alreadyReleasedForConsumption
  | unknown
  deriving Repr, DecidableEq

structure Art401SuspensiveRouteFacts where
  origin : Art401SuspensiveOrigin
  dispatcherRole : Art401DispatcherRole
  destination : Art401SuspensiveDestination
  goodsExciseStatus : Art401GoodsExciseStatus
  dispatchAndDestinationInDifferentMemberStates : Option Bool
  transitViaThirdCountryOrTerritory : Option Bool
  importConsignorExciseCodeSupplied : Option Bool
  importConsigneeExciseCodeSupplied : Option Bool
  importOnwardDispatchProofSupplied : Option Bool
  deriving Repr, DecidableEq

inductive Art401RouteStatus where
  | permittedArt401_2
  | permittedZeroRateArt401_6
  | rejectedAlreadyReleasedForConsumption
  | rejectedUnauthorisedOriginOrDispatcher
  | rejectedUnregisteredDestination
  | rejectedDomesticDispatchToRegisteredConsigneeArt336_8
  | rejectedDomesticDispatchToArt395Recipient
  | rejectedMissingImportCustomsDataArt401_4
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art401WarehousekeeperRecognitionStatus where
  | recognizedDomesticAndIntraEuArt401_1
  | registeredConsignorImportOnlyArt401_2_b
  | notRecognized
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art401ImportSubmissionStatus where
  | satisfiedArt401_4
  | exemptImportInsideFiscalWarehouseArt401_4
  | notApplicableWarehouseDispatch
  | missingConsignorCodeArt401_4_a
  | missingConsigneeCodeArt401_4_b
  | missingCrossBorderProofArt401_4_c
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art401CommencementTrigger where
  | uponLeavingDispatchFiscalWarehouseArt401_7
  | uponReleaseForFreeCirculationArt201UccArt401_7
  | notApplicableMovementNotPermitted
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art401CompletionTrigger where
  | uponConsigneeReceiptArt401_8_1
  | uponLeavingEuTerritoryArt401_8_2
  | uponPlacementUnderExternalTransitArt401_8_3
  | notApplicableMovementNotPermitted
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art401ThirdCountryTransitStatus where
  | permittedViaThirdCountryOrTerritory
  | directWithinEu
  | unspecifiedPermittedUnderArt401_2
  deriving Repr, DecidableEq

structure Art401SuspensiveRouteResult where
  routeStatus : Art401RouteStatus
  warehousekeeperRecognition : Art401WarehousekeeperRecognitionStatus
  importSubmissionStatus : Art401ImportSubmissionStatus
  commencementTrigger : Art401CommencementTrigger
  completionTrigger : Art401CompletionTrigger
  thirdCountryTransitStatus : Art401ThirdCountryTransitStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveThirdCountryTransit (opt : Option Bool) : Art401ThirdCountryTransitStatus :=
  match opt with
  | some true => .permittedViaThirdCountryOrTerritory
  | some false => .directWithinEu
  | none => .unspecifiedPermittedUnderArt401_2

private def resolveWarehousekeeperRecognition (r : Art401DispatcherRole) :
    Art401WarehousekeeperRecognitionStatus :=
  match r with
  | .authorizedWarehousekeeperInAnyMs => .recognizedDomesticAndIntraEuArt401_1
  | .registeredConsignor => .registeredConsignorImportOnlyArt401_2_b
  | .otherOperator => .notRecognized
  | .unknown => .undeterminedNeedsEvidence

private def isExportRouteDest (d : Art401SuspensiveDestination) : Bool :=
  d == .euExitPlaceArt401_2_a_3 || d == .exitOfficeExternalTransitArt401_2_a_5

/-- `Art. 401(4)`: the consignee excise code (b) has no addressee on export and external-transit routes, and the
    onward-dispatch proof (c) is due exactly when the goods leave the Member State of import for another one. -/
private def resolveImportSubmission (f : Art401SuspensiveRouteFacts) : Art401ImportSubmissionStatus :=
  match f.origin with
  | .fiscalWarehouse | .otherUnauthorisedOrigin => .notApplicableWarehouseDispatch
  | .importInsideFiscalWarehouse => .exemptImportInsideFiscalWarehouseArt401_4
  | .unknown => .undeterminedNeedsEvidence
  | .placeOfImport =>
      let exportRoute := isExportRouteDest f.destination
      let crossBorder := f.dispatchAndDestinationInDifferentMemberStates
      if f.importConsignorExciseCodeSupplied == some false then .missingConsignorCodeArt401_4_a
      else if f.destination == .unknown then .undeterminedNeedsEvidence
      else if !exportRoute && f.importConsigneeExciseCodeSupplied == some false then
        .missingConsigneeCodeArt401_4_b
      else if crossBorder == some true && f.importOnwardDispatchProofSupplied == some false then
        .missingCrossBorderProofArt401_4_c
      else if f.importConsignorExciseCodeSupplied == none ||
          (!exportRoute && f.importConsigneeExciseCodeSupplied == none) ||
          (crossBorder != some false && f.importOnwardDispatchProofSupplied != some true) then
        .undeterminedNeedsEvidence
      else .satisfiedArt401_4

/-- `Art. 401(7)`: movements under `Art. 401(2)(a)` start on leaving the warehouse. Those a registered consignor
    dispatches under `Art. 401(2)(b)` start on release for free circulation, also when the import takes place
    inside a fiscal warehouse. -/
private def resolveCommencement (origin : Art401SuspensiveOrigin) (dispatcher : Art401DispatcherRole) :
    Art401CommencementTrigger :=
  match origin, dispatcher with
  | .fiscalWarehouse, _ => .uponLeavingDispatchFiscalWarehouseArt401_7
  | .placeOfImport, _ | .importInsideFiscalWarehouse, .registeredConsignor =>
      .uponReleaseForFreeCirculationArt201UccArt401_7
  | .importInsideFiscalWarehouse, .authorizedWarehousekeeperInAnyMs =>
      .uponLeavingDispatchFiscalWarehouseArt401_7
  | .importInsideFiscalWarehouse, _ => .undeterminedNeedsEvidence
  | .otherUnauthorisedOrigin, _ => .notApplicableMovementNotPermitted
  | .unknown, _ => .undeterminedNeedsEvidence

private def resolveCompletion (dest : Art401SuspensiveDestination) : Art401CompletionTrigger :=
  match dest with
  | .anotherFiscalWarehouseArt401_2_a_1
  | .registeredConsigneeArt401_2_a_2
  | .art395ExemptRecipientArt401_2_a_4 => .uponConsigneeReceiptArt401_8_1
  | .euExitPlaceArt401_2_a_3 => .uponLeavingEuTerritoryArt401_8_2
  | .exitOfficeExternalTransitArt401_2_a_5 => .uponPlacementUnderExternalTransitArt401_8_3
  | .unregisteredOrRetailDestination => .notApplicableMovementNotPermitted
  | .unknown => .undeterminedNeedsEvidence

private def art401SuspensiveRouteMissingFacts (f : Art401SuspensiveRouteFacts)
    (status : Art401RouteStatus) : List FactKey :=
  if status != .needsEvidence then []
  else
    let imported := f.origin == .placeOfImport
    let needsOriginState :=
      f.destination == .registeredConsigneeArt401_2_a_2 ||
      f.destination == .art395ExemptRecipientArt401_2_a_4
    let proofSupplied := f.importOnwardDispatchProofSupplied == some true
    (if f.origin == .unknown then [.inputFact "f_origin" []] else []) ++
    (if f.dispatcherRole == .unknown then [.inputFact "f_dispatcher_role" []] else []) ++
    (if f.destination == .unknown then [.inputFact "f_destination" []] else []) ++
    (if f.goodsExciseStatus == .unknown then [.inputFact "f_goods_excise_status" []] else []) ++
    (if (needsOriginState || (imported && !proofSupplied)) &&
        f.dispatchAndDestinationInDifferentMemberStates.isNone then
      [.inputFact "f_dispatch_and_destination_in_different_member_states" []]
    else []) ++
    (if imported then
      (if f.importConsignorExciseCodeSupplied.isNone then
        [.inputFact "f_import_consignor_excise_code_supplied" []] else []) ++
      (if !isExportRouteDest f.destination && f.importConsigneeExciseCodeSupplied.isNone then
        [.inputFact "f_import_consignee_excise_code_supplied" []] else []) ++
      (if f.dispatchAndDestinationInDifferentMemberStates == some true &&
          f.importOnwardDispatchProofSupplied.isNone then
        [.inputFact "f_import_onward_dispatch_proof_supplied" []] else [])
    else [])

/-- `Art. 401(1), (2), (4), (6), (7), (8)`: Evaluates EU-wide warehousekeeper recognition,
    permitted duty-suspension dispatch/destination routes (including Art. 336 pt. 8 and
    Art. 401(2)(a)(4) cross-border dispatch requirements and third-country transit),
    zero-rate not-released-for-consumption coverage, place-of-import Art. 401(4) customs
    submissions, and Art. 401(7)-(8) commencement/completion legal triggers. -/
def evalArt401SuspensiveRouteAndLifecycle (f : Art401SuspensiveRouteFacts) :
    Verdict Art401SuspensiveRouteResult :=
  let wkRec := resolveWarehousekeeperRecognition f.dispatcherRole
  let transitSt := resolveThirdCountryTransit f.transitViaThirdCountryOrTerritory
  let impSt := resolveImportSubmission f
  let res : Art401SuspensiveRouteResult :=
    -- 1. Already released for consumption cannot move under Art. 401 duty suspension
    if f.goodsExciseStatus == .alreadyReleasedForConsumption then
      ⟨.rejectedAlreadyReleasedForConsumption, wkRec, impSt,
        .notApplicableMovementNotPermitted, .notApplicableMovementNotPermitted, transitSt, []⟩
    -- 2. Unauthorised origin or mismatched dispatcher role
    else if f.origin == .otherUnauthorisedOrigin || f.dispatcherRole == .otherOperator then
      ⟨.rejectedUnauthorisedOriginOrDispatcher, wkRec, impSt,
        .notApplicableMovementNotPermitted, .notApplicableMovementNotPermitted, transitSt, []⟩
    else if f.origin == .fiscalWarehouse && f.dispatcherRole == .registeredConsignor then
      ⟨.rejectedUnauthorisedOriginOrDispatcher, wkRec, impSt,
        .notApplicableMovementNotPermitted, .notApplicableMovementNotPermitted, transitSt, []⟩
    else if f.origin == .placeOfImport && f.dispatcherRole == .authorizedWarehousekeeperInAnyMs then
      ⟨.rejectedUnauthorisedOriginOrDispatcher, wkRec, impSt,
        .notApplicableMovementNotPermitted, .notApplicableMovementNotPermitted, transitSt, []⟩
    -- 3. Unregistered / retail destination
    else if f.destination == .unregisteredOrRetailDestination then
      ⟨.rejectedUnregisteredDestination, wkRec, impSt,
        .notApplicableMovementNotPermitted, .notApplicableMovementNotPermitted, transitSt, []⟩
    -- 4. Cross-border dispatch mandatory for registered consignee (Art. 336 pt. 8) & Art. 395(1) recipient
    else if f.destination == .registeredConsigneeArt401_2_a_2 &&
        f.dispatchAndDestinationInDifferentMemberStates == some false then
      ⟨.rejectedDomesticDispatchToRegisteredConsigneeArt336_8, wkRec, impSt,
        .notApplicableMovementNotPermitted, .notApplicableMovementNotPermitted, transitSt, []⟩
    else if f.destination == .art395ExemptRecipientArt401_2_a_4 &&
        f.dispatchAndDestinationInDifferentMemberStates == some false then
      ⟨.rejectedDomesticDispatchToArt395Recipient, wkRec, impSt,
        .notApplicableMovementNotPermitted, .notApplicableMovementNotPermitted, transitSt, []⟩
    -- 5. Place-of-import missing mandatory Art. 401(4) customs submissions
    else if impSt == .missingConsignorCodeArt401_4_a ||
        impSt == .missingConsigneeCodeArt401_4_b ||
        impSt == .missingCrossBorderProofArt401_4_c then
      ⟨.rejectedMissingImportCustomsDataArt401_4, wkRec, impSt,
        .notApplicableMovementNotPermitted, .notApplicableMovementNotPermitted, transitSt, []⟩
    -- 6. Missing essential evidence
    else if f.origin == .unknown || f.dispatcherRole == .unknown ||
        f.destination == .unknown || f.goodsExciseStatus == .unknown then
      ⟨.needsEvidence, wkRec, impSt,
        resolveCommencement f.origin f.dispatcherRole, resolveCompletion f.destination, transitSt, []⟩
    else if (f.destination == .registeredConsigneeArt401_2_a_2 ||
        f.destination == .art395ExemptRecipientArt401_2_a_4) &&
        f.dispatchAndDestinationInDifferentMemberStates == none then
      ⟨.needsEvidence, wkRec, impSt,
        resolveCommencement f.origin f.dispatcherRole, resolveCompletion f.destination, transitSt, []⟩
    else if f.origin == .placeOfImport && impSt == .undeterminedNeedsEvidence then
      ⟨.needsEvidence, wkRec, impSt,
        resolveCommencement f.origin f.dispatcherRole, resolveCompletion f.destination, transitSt, []⟩
    -- 7. Permitted duty-suspension movement (standard or Art. 401(6) zero-rate)
    else
      let status :=
        if f.goodsExciseStatus == .zeroRateNotReleasedForConsumption then .permittedZeroRateArt401_6
        else .permittedArt401_2
      ⟨status, wkRec, impSt, resolveCommencement f.origin f.dispatcherRole,
        resolveCompletion f.destination, transitSt, []⟩
  .value { res with missingFacts := art401SuspensiveRouteMissingFacts f res.routeStatus }

/-!
## 2. Article 401(3) & (5) — Direct Delivery Eligibility & Art. 404(1) Duties
Covers `Art. 401(3), (5)`, `Art. 371(2)`, `Art. 404(1)`, `HG 1/2016 pct. 43(2),(4)` and `pct. 124`.
-/

inductive Art401DirectDeliveryTerritory where
  | romaniaArt401_3
  | otherMemberStatePct124_4 (destinationMsPermitsDirectDelivery : Option Bool)
  | outsideEu
  | unknown
  deriving Repr, DecidableEq

inductive Art401DirectDeliveryOperator where
  | romanianAuthorizedWarehousekeeper
  | romanianRegisteredConsigneeRegular
  | romanianRegisteredConsigneeLimitedArt371_2
  | romanianRegisteredConsignorOutbound
  | otherUnauthorisedOperator
  | unknown
  deriving Repr, DecidableEq

structure Art401DirectDeliveryFacts where
  deliveryTerritory : Art401DirectDeliveryTerritory
  operatorRole : Art401DirectDeliveryOperator
  dispatchFromOtherMemberState : Option Bool
  isManufacturedTobaccoArt354 : Option Bool
  designatedBeforeFirstDispatch : Option Bool
  meetsPhysicalReceiptConditions : Option Bool
  movementEndDate : Option Day
  deriving Repr, DecidableEq

inductive Art401DirectDeliveryStatus where
  | permittedInRomaniaArt401_3
  | permittedOutboundToOtherMsPct124_4
  | rejectedLimitedAuthArt371_2
  | rejectedManufacturedTobaccoPct124_2
  | rejectedDomesticDispatchToRegisteredConsignee
  | rejectedOtherMsDoesNotPermitPct124_4
  | rejectedOutsideEu
  | rejectedUnauthorisedOperator
  | rejectedMissingPriorDesignationOrPhysicalConditions
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art401Art404ObligationsStatus where
  | mandatoryConfirmRetainAndReportArt401_5
  | governedByDestinationMsPct124_4
  | notApplicableRejected
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art401ReceiptReportDeadline where
  | dueByDay (day : Day)
  | withinFiveWorkingDaysOfCompletion
  | calendarOutOf2025_2032RangeNeedsVerification
  | notApplicable
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art401DirectDeliveryResult where
  directDeliveryStatus : Art401DirectDeliveryStatus
  art404ObligationsStatus : Art401Art404ObligationsStatus
  receiptReportDeadline : Art401ReceiptReportDeadline
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art401DirectDeliveryMissingFacts (f : Art401DirectDeliveryFacts)
    (status : Art401DirectDeliveryStatus) (deadline : Art401ReceiptReportDeadline) : List FactKey :=
  (if status == .needsEvidence then
    (if f.deliveryTerritory == .unknown then [.inputFact "f_delivery_territory" []] else []) ++
    (if f.operatorRole == .unknown then [.inputFact "f_operator_role" []] else []) ++
    (match f.deliveryTerritory with
    | .otherMemberStatePct124_4 none =>
        [.inputFact "f_delivery_territory_other_member_state_pct124_4_destination_ms_permits_direct_delivery" []]
    | .romaniaArt401_3 =>
        (if f.isManufacturedTobaccoArt354.isNone then [.inputFact "f_is_manufactured_tobacco_art354" []] else []) ++
        (if f.designatedBeforeFirstDispatch.isNone then [.inputFact "f_designated_before_first_dispatch" []] else []) ++
        (if f.meetsPhysicalReceiptConditions.isNone then [.inputFact "f_meets_physical_receipt_conditions" []] else []) ++
        (if f.operatorRole == .romanianRegisteredConsigneeRegular && f.dispatchFromOtherMemberState.isNone then
          [.inputFact "f_dispatch_from_other_member_state" []] else [])
    | _ => [])
  else []) ++
  (if deadline == .withinFiveWorkingDaysOfCompletion && f.movementEndDate.isNone then
    [.inputFact "f_movement_end_date" []]
  else [])

/-- `Art. 401(3), (5)` & `HG 1/2016 pct. 124`, `pct. 43(4)`: Evaluates direct-delivery eligibility
    in Romania (excluding Art. 371(2) limited-auth registered consignees, Art. 354 manufactured
    tobacco, and domestic dispatches to registered consignees) or outbound to another EU Member State
    under `pct. 124(4)`, plus the Art. 404(1)(c) 5-working-day receipt-report deadline. -/
def evalArt401DirectDeliveryEligibility (f : Art401DirectDeliveryFacts) :
    Verdict Art401DirectDeliveryResult :=
  let res : Art401DirectDeliveryResult :=
    match f.deliveryTerritory with
    | .outsideEu =>
        ⟨.rejectedOutsideEu, .notApplicableRejected, .notApplicable, []⟩
    | .unknown =>
        ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
    | .otherMemberStatePct124_4 destPermits =>
        if f.operatorRole == .otherUnauthorisedOperator ||
           f.operatorRole == .romanianRegisteredConsigneeRegular ||
           f.operatorRole == .romanianRegisteredConsigneeLimitedArt371_2 then
          ⟨.rejectedUnauthorisedOperator, .notApplicableRejected, .notApplicable, []⟩
        else if destPermits == some false then
          ⟨.rejectedOtherMsDoesNotPermitPct124_4, .notApplicableRejected, .notApplicable, []⟩
        else if f.operatorRole == .unknown || destPermits == none then
          ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
        else
          ⟨.permittedOutboundToOtherMsPct124_4, .governedByDestinationMsPct124_4, .notApplicable, []⟩
    | .romaniaArt401_3 =>
        if f.operatorRole == .romanianRegisteredConsigneeLimitedArt371_2 then
          ⟨.rejectedLimitedAuthArt371_2, .notApplicableRejected, .notApplicable, []⟩
        else if f.operatorRole == .otherUnauthorisedOperator ||
                f.operatorRole == .romanianRegisteredConsignorOutbound then
          ⟨.rejectedUnauthorisedOperator, .notApplicableRejected, .notApplicable, []⟩
        else if f.isManufacturedTobaccoArt354 == some true then
          ⟨.rejectedManufacturedTobaccoPct124_2, .notApplicableRejected, .notApplicable, []⟩
        else if f.operatorRole == .romanianRegisteredConsigneeRegular &&
                f.dispatchFromOtherMemberState == some false then
          ⟨.rejectedDomesticDispatchToRegisteredConsignee, .notApplicableRejected, .notApplicable, []⟩
        else if f.designatedBeforeFirstDispatch == some false ||
                f.meetsPhysicalReceiptConditions == some false then
          ⟨.rejectedMissingPriorDesignationOrPhysicalConditions, .notApplicableRejected, .notApplicable, []⟩
        else if f.operatorRole == .unknown || f.isManufacturedTobaccoArt354 == none ||
                f.designatedBeforeFirstDispatch == none || f.meetsPhysicalReceiptConditions == none ||
                (f.operatorRole == .romanianRegisteredConsigneeRegular && f.dispatchFromOtherMemberState == none) then
          ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
        else
          let deadline : Art401ReceiptReportDeadline :=
            match f.movementEndDate with
            | none => .withinFiveWorkingDaysOfCompletion
            | some endDay =>
                match addWorkingDaysVerdict endDay 5 with
                | .value dueDay => .dueByDay dueDay
                | _ => .calendarOutOf2025_2032RangeNeedsVerification
          ⟨.permittedInRomaniaArt401_3, .mandatoryConfirmRetainAndReportArt401_5, deadline, []⟩
  .value { res with missingFacts :=
    art401DirectDeliveryMissingFacts f res.directDeliveryStatus res.receiptReportDeadline }

/-!
## 3. Article 402(1)-(4), (6)-(8), (13) — e-AD Submission, 7-Working-Day Window, Forwarding & Transport
Covers `Art. 402(1)-(4), (6)-(8), (13)` + `HG 1/2016 pct. 126(1)-(4), (7)`.
-/

inductive Art402EmcsValidation where
  | validatedArcAssignedArt402_3_a
  | rejectedDataIncorrectArt402_3_b
  | notYetSubmitted
  | unknown
  deriving Repr, DecidableEq

inductive Art402ConsignorLocation where
  | romania
  | otherMemberStateToRomania
  | unknown
  deriving Repr, DecidableEq

inductive Art402DestinationRouting where
  | romanianAuthorizedWarehousekeeper
  | romanianRegisteredConsignee
  | otherEuConsigneeWarehouseOrRegistered
  | art395ExemptRecipient
  | exportOrExternalTransitArt402_1
  | unknown
  deriving Repr, DecidableEq

structure Art402EadFacts where
  isFixedPipelineEnergyWhollyInRomania : Option Bool
  declaredDispatchDate : Option Day
  draftSubmissionDate : Option Day
  emcsValidationOutcome : Art402EmcsValidation
  consignorLocation : Art402ConsignorLocation
  destinationRouting : Art402DestinationRouting
  personAccompanyingGoods : Option Bool
  deriving Repr, DecidableEq

inductive Art402SuspensionCoverageStatus where
  | coveredUnderDutySuspensionArcIssued
  | deferredFixedPipelineAfterMeterReadingArt402_13
  | notCoveredDraftRejectedArt402_3_b
  | notCoveredDraftWindowViolatedPct126_3
  | notCoveredDraftUploadedAfterDispatchDatePct126_3
  | notCoveredNoValidatedEadArt402_1
  | rejectedDomesticDispatchToRegisteredConsigneeArt336_8
  | rejectedConsignorAndDestinationRouteInconsistent
  | rejectedPipelineExceptionRouteNotWhollyInRomaniaArt402_13
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art402DraftWindowStatus where
  | earliestAllowedDay (day : Day)
  | notRequiredFixedPipelineAfterMeterArt402_13
  | undeterminedNeedsDispatchDate
  | undeterminedNeedsPipelineAndRouteFacts
  | calendarOutOf2025_2032RangeNeedsVerification
  deriving Repr, DecidableEq

inductive Art402ForwardingPath where
  | directToRomanianWarehousekeeperArt402_4
  | viaDispatchMsThenRomanianAuthorityArt402_4
  | viaDestinationMsAuthorityArt402_4
  | viaDestinationMsAuthorityExemptArt402_4
  | toExportMsAuthorityArt402_1
  | notForwardedDraftUnvalidated
  | notApplicableRouteRejected
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art402TransportDocumentDuty where
  | providePrintedEadToAccompanyingPersonArt402_6
  | provideArcToCarrierArt402_6
  | provideArcToAccompanyingPersonArt402_7
  | provideArcToCarrierInboundArt402_7
  | postMeterReadingPipelineArt402_13
  | notApplicableMovementNotInitiated
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art402InspectionDuty where
  | arcOnDemandPlusPrintedOrCommercialOnRequestArt402_8
  | postMeterPipelineControlArt402_13
  | notApplicableMovementNotInitiated
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art402EadResult where
  suspensionCoverageStatus : Art402SuspensionCoverageStatus
  earliestDraftSubmissionDate : Art402DraftWindowStatus
  authorityForwardingPath : Art402ForwardingPath
  transportDocumentDuty : Art402TransportDocumentDuty
  inTransitInspectionDuty : Art402InspectionDuty
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- `Art. 402(4)` and `Art. 402^1(1)`: the competent authority of the consignor sends the e-AD to the authority of
    the consignee, which relays it to a warehousekeeper or registered consignee. Romanian authorities forward
    directly only when they are also the authority of dispatch. -/
private def resolveArt402Forwarding (loc : Art402ConsignorLocation) (r : Art402DestinationRouting) :
    Art402ForwardingPath :=
  match loc, r with
  | .romania, .romanianAuthorizedWarehousekeeper => .directToRomanianWarehousekeeperArt402_4
  | .otherMemberStateToRomania, .romanianAuthorizedWarehousekeeper
  | .otherMemberStateToRomania, .romanianRegisteredConsignee => .viaDispatchMsThenRomanianAuthorityArt402_4
  | .romania, .otherEuConsigneeWarehouseOrRegistered => .viaDestinationMsAuthorityArt402_4
  | .romania, .art395ExemptRecipient
  | .otherMemberStateToRomania, .art395ExemptRecipient => .viaDestinationMsAuthorityExemptArt402_4
  | .romania, .exportOrExternalTransitArt402_1 => .toExportMsAuthorityArt402_1
  | _, _ => .undeterminedNeedsEvidence

/-- Consignor and destination pairs that no duty-suspension movement can have: a registered consignee receives only
    from another Member State (`Art. 336 pt. 8`), and a movement to a consignee in Romania (`Art. 402(7)`) cannot
    at the same time end in another Member State or leave the Union. -/
private def art402RouteRejection (loc : Art402ConsignorLocation) (r : Art402DestinationRouting) :
    Option Art402SuspensionCoverageStatus :=
  match loc, r with
  | .romania, .romanianRegisteredConsignee => some .rejectedDomesticDispatchToRegisteredConsigneeArt336_8
  | .otherMemberStateToRomania, .otherEuConsigneeWarehouseOrRegistered
  | .otherMemberStateToRomania, .exportOrExternalTransitArt402_1 =>
      some .rejectedConsignorAndDestinationRouteInconsistent
  | _, _ => none

/-- `Art. 402(13)`: only a movement that both starts and ends in Romania can take place entirely on its territory. -/
private def canBeWhollyInRomania (loc : Art402ConsignorLocation) (r : Art402DestinationRouting) : Bool :=
  loc != .otherMemberStateToRomania && r != .otherEuConsigneeWarehouseOrRegistered &&
    r != .exportOrExternalTransitArt402_1 && r != .romanianRegisteredConsignee

/-- `HG 1/2016 pct. 126(3)`: earliest permitted upload day, and whether the stated upload respects it. -/
private def art402DraftWindow (dispatchDay draftDay : Option Day) :
    Art402DraftWindowStatus × Option Bool :=
  match dispatchDay with
  | none => (.undeterminedNeedsDispatchDate, none)
  | some day =>
      match subtractWorkingDaysVerdict day 7 with
      | .value earliestDay => (.earliestAllowedDay earliestDay, draftDay.map fun d => decide (earliestDay ≤ d))
      | _ => (.calendarOutOf2025_2032RangeNeedsVerification, none)

private def resolveArt402TransportDuty (loc : Art402ConsignorLocation) (acc : Option Bool) :
    Art402TransportDocumentDuty :=
  match loc, acc with
  | .romania, some true => .providePrintedEadToAccompanyingPersonArt402_6
  | .romania, some false => .provideArcToCarrierArt402_6
  | .otherMemberStateToRomania, some true => .provideArcToAccompanyingPersonArt402_7
  | .otherMemberStateToRomania, some false => .provideArcToCarrierInboundArt402_7
  | _, _ => .undeterminedNeedsEvidence

private def art402EadMissingFacts (f : Art402EadFacts) (res : Art402EadResult) : List FactKey :=
  let status := res.suspensionCoverageStatus
  let window := res.earliestDraftSubmissionDate
  (if status == .needsEvidence then
    (if f.consignorLocation == .unknown then [.inputFact "f_consignor_location" []] else []) ++
    (if f.destinationRouting == .unknown then [.inputFact "f_destination_routing" []] else []) ++
    (if f.emcsValidationOutcome == .unknown then [.inputFact "f_emcs_validation_outcome" []] else []) ++
    (if window == .undeterminedNeedsPipelineAndRouteFacts &&
        f.isFixedPipelineEnergyWhollyInRomania.isNone then
      [.inputFact "f_is_fixed_pipeline_energy_wholly_in_romania" []]
    else [])
  else []) ++
  (if window == .undeterminedNeedsDispatchDate &&
      (status == .needsEvidence || status == .coveredUnderDutySuspensionArcIssued ||
        status == .notCoveredNoValidatedEadArt402_1) &&
      f.declaredDispatchDate.isNone then
    [.inputFact "f_declared_dispatch_date" []]
  else []) ++
  (if res.transportDocumentDuty == .undeterminedNeedsEvidence &&
      window != .undeterminedNeedsPipelineAndRouteFacts &&
      window != .notRequiredFixedPipelineAfterMeterArt402_13 &&
      f.personAccompanyingGoods.isNone then
    [.inputFact "f_person_accompanying_goods" []]
  else [])

/-- `Art. 402(1)-(4), (6)-(8), (13)` & `HG 1/2016 pct. 126(1)-(4), (7)`: Evaluates e-AD duty-suspension
    coverage, the HG `pct. 126(3)` 7-working-day pre-dispatch draft window (with CPF Art. 75 holiday
    guard), EMCS ARC validation, Art. 402(4) authority forwarding, Art. 402(6)-(8) transport document
    and inspection duties, and the Art. 402(13) wholly-domestic fixed-pipeline energy exception. -/
def evalArt402EadSubmissionAndTransport (f : Art402EadFacts) : Verdict Art402EadResult :=
  let loc := f.consignorLocation
  let dest := f.destinationRouting
  let (winSt, notTooEarly) := art402DraftWindow f.declaredDispatchDate f.draftSubmissionDate
  let uploadedAfterDispatch : Bool :=
    match f.declaredDispatchDate, f.draftSubmissionDate with
    | some dispatchDay, some draftDay => decide (dispatchDay < draftDay)
    | _, _ => false
  let rejected (status : Art402SuspensionCoverageStatus) : Art402EadResult :=
    ⟨status, winSt, .notApplicableRouteRejected,
      .notApplicableMovementNotInitiated, .notApplicableMovementNotInitiated, []⟩
  let notCovered (status : Art402SuspensionCoverageStatus) (window : Art402DraftWindowStatus) :
      Art402EadResult :=
    ⟨status, window, .notForwardedDraftUnvalidated,
      .notApplicableMovementNotInitiated, .notApplicableMovementNotInitiated, []⟩
  let open_ (window : Art402DraftWindowStatus) : Art402EadResult :=
    ⟨.needsEvidence, window, .undeterminedNeedsEvidence,
      .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
  let pipelinePossible := canBeWhollyInRomania loc dest
  let routeKnown := loc != .unknown && dest != .unknown
  let res : Art402EadResult :=
    match art402RouteRejection loc dest with
    | some status => rejected status
    | none =>
    if f.isFixedPipelineEnergyWhollyInRomania == some true && !pipelinePossible then
      rejected .rejectedPipelineExceptionRouteNotWhollyInRomaniaArt402_13
    else if f.emcsValidationOutcome == .rejectedDataIncorrectArt402_3_b then
      notCovered .notCoveredDraftRejectedArt402_3_b
        (if f.isFixedPipelineEnergyWhollyInRomania == some true then
          .notRequiredFixedPipelineAfterMeterArt402_13 else winSt)
    else if f.isFixedPipelineEnergyWhollyInRomania == some true then
      if !routeKnown then open_ .undeterminedNeedsPipelineAndRouteFacts
      else
        match f.emcsValidationOutcome with
        | .validatedArcAssignedArt402_3_a =>
            ⟨.coveredUnderDutySuspensionArcIssued, .notRequiredFixedPipelineAfterMeterArt402_13,
              resolveArt402Forwarding loc dest,
              .postMeterReadingPipelineArt402_13, .postMeterPipelineControlArt402_13, []⟩
        | .notYetSubmitted =>
            ⟨.deferredFixedPipelineAfterMeterReadingArt402_13,
              .notRequiredFixedPipelineAfterMeterArt402_13, .notForwardedDraftUnvalidated,
              .postMeterReadingPipelineArt402_13, .postMeterPipelineControlArt402_13, []⟩
        | _ => open_ .notRequiredFixedPipelineAfterMeterArt402_13
    else if f.isFixedPipelineEnergyWhollyInRomania == none && pipelinePossible then
      open_ .undeterminedNeedsPipelineAndRouteFacts
    else if uploadedAfterDispatch then notCovered .notCoveredDraftUploadedAfterDispatchDatePct126_3 winSt
    else if notTooEarly == some false then notCovered .notCoveredDraftWindowViolatedPct126_3 winSt
    else if f.emcsValidationOutcome == .notYetSubmitted then notCovered .notCoveredNoValidatedEadArt402_1 winSt
    else if f.emcsValidationOutcome == .unknown || !routeKnown then open_ winSt
    else
      let status : Art402SuspensionCoverageStatus :=
        if f.draftSubmissionDate != none && f.declaredDispatchDate == none then .needsEvidence
        else .coveredUnderDutySuspensionArcIssued
      ⟨status, winSt, resolveArt402Forwarding loc dest,
        resolveArt402TransportDuty loc f.personAccompanyingGoods,
        .arcOnDemandPlusPrintedOrCommercialOnRequestArt402_8, []⟩
  .value { res with missingFacts := art402EadMissingFacts f res }

/-!
## 4. Article 402(9), (10), (10^1) — e-AD Cancellation & Destination/Consignee Redirection
-/

inductive Art402MovementStage where
  | notYetBegunArt401_7
  | inProgress
  | completedArt401_8
  | unknown
  deriving Repr, DecidableEq

inductive Art402RedirectionDestination where
  | fiscalWarehouseArt401_2_a_1
  | registeredConsigneeArt401_2_a_2
  | euExitPlaceArt401_2_a_3
  | art395ExemptRecipientArt401_2_a_4
  | exitOfficeExternalTransitArt401_2_a_5
  | directDeliveryInRomaniaArt401_3
  | unregisteredDestination
  | unknown
  deriving Repr, DecidableEq

inductive Art402ModificationOperation where
  | cancelEadArt402_9
  | changeDestinationOrConsigneeArt402_10
      (newDestination : Art402RedirectionDestination)
      (dispatchAndDestinationInDifferentMemberStates : Option Bool)
      (directDeliveryEligible : Option Bool)
      (avrOrderConditionsMet : Option Bool)
  deriving Repr, DecidableEq

structure Art402ModificationFacts where
  requestedOperation : Art402ModificationOperation
  movementStage : Art402MovementStage
  submittedViaEmcs : Option Bool
  deriving Repr, DecidableEq

inductive Art402ModificationStatus where
  | cancellationPermittedArt402_9
  | cancellationForbiddenMovementAlreadyBegunArt402_9
  | redirectionPermittedArt402_10
  | redirectionUseCancellationBeforeStartArt402_9
  | redirectionForbiddenMovementCompleted
  | redirectionForbiddenArt395ExcludedFromArt402_10
  | redirectionForbiddenDomesticRegisteredConsigneeArt336_8
  | redirectionForbiddenDirectDeliveryIneligible
  | redirectionForbiddenUnpermittedDestination
  | rejectedMustSubmitViaEmcs
  | rejectedAvrOrderConditionsNotMet
  | needsEvidence
  deriving Repr, DecidableEq

structure Art402ModificationResult where
  modificationStatus : Art402ModificationStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art402ModificationMissingFacts (f : Art402ModificationFacts)
    (status : Art402ModificationStatus) : List FactKey :=
  if status != .needsEvidence then []
  else
    (if f.movementStage == .unknown then [.inputFact "f_movement_stage" []] else []) ++
    (if f.submittedViaEmcs.isNone then [.inputFact "f_submitted_via_emcs" []] else []) ++
    (match f.requestedOperation with
    | .cancelEadArt402_9 => []
    | .changeDestinationOrConsigneeArt402_10 newDest crossBorder directOk avrOk =>
        (if newDest == .unknown then
          [.inputFact "f_requested_operation_change_destination_or_consignee_art402_10_new_destination" []]
        else []) ++
        (if avrOk.isNone then
          [.inputFact "f_requested_operation_change_destination_or_consignee_art402_10_avr_order_conditions_met" []]
        else []) ++
        (if newDest == .registeredConsigneeArt401_2_a_2 && crossBorder.isNone then
          [.inputFact "f_requested_operation_change_destination_or_consignee_art402_10_dispatch_and_destination_in_different_member_states" []]
        else if newDest == .directDeliveryInRomaniaArt401_3 && directOk.isNone then
          [.inputFact "f_requested_operation_change_destination_or_consignee_art402_10_direct_delivery_eligible" []]
        else []))

/-- `Art. 402(9), (10), (10^1)`: Evaluates e-AD cancellation before movement commencement (`Art. 401(7)`)
    vs destination/consignee redirection during transit via EMCS draft document (`Art. 402(10^1)`),
    enforcing the statutory exclusion of `Art. 401(2)(a)(4)` exempt recipients from `Art. 402(10)` and
    the `Art. 336 pt. 8` cross-border requirement for registered consignees. -/
def evalArt402EadCancellationOrRedirection (f : Art402ModificationFacts) :
    Verdict Art402ModificationResult :=
  let status : Art402ModificationStatus :=
    match f.requestedOperation with
    | .cancelEadArt402_9 =>
        match f.movementStage with
        | .inProgress | .completedArt401_8 => .cancellationForbiddenMovementAlreadyBegunArt402_9
        | .unknown => .needsEvidence
        | .notYetBegunArt401_7 =>
            match f.submittedViaEmcs with
            | some true => .cancellationPermittedArt402_9
            | some false => .rejectedMustSubmitViaEmcs
            | none => .needsEvidence
    | .changeDestinationOrConsigneeArt402_10 newDest crossBorder directOk avrOk =>
        match f.movementStage with
        | .notYetBegunArt401_7 => .redirectionUseCancellationBeforeStartArt402_9
        | .completedArt401_8 => .redirectionForbiddenMovementCompleted
        | .unknown => .needsEvidence
        | .inProgress =>
            if newDest == .art395ExemptRecipientArt401_2_a_4 then
              .redirectionForbiddenArt395ExcludedFromArt402_10
            else if newDest == .unregisteredDestination then
              .redirectionForbiddenUnpermittedDestination
            else if newDest == .registeredConsigneeArt401_2_a_2 && crossBorder == some false then
              .redirectionForbiddenDomesticRegisteredConsigneeArt336_8
            else if newDest == .directDeliveryInRomaniaArt401_3 && directOk == some false then
              .redirectionForbiddenDirectDeliveryIneligible
            else if f.submittedViaEmcs == some false then
              .rejectedMustSubmitViaEmcs
            else if avrOk == some false then
              .rejectedAvrOrderConditionsNotMet
            else if newDest == .unknown || f.submittedViaEmcs == none || avrOk == none ||
                (newDest == .registeredConsigneeArt401_2_a_2 && crossBorder == none) ||
                (newDest == .directDeliveryInRomaniaArt401_3 && directOk == none) then
              .needsEvidence
            else
              .redirectionPermittedArt402_10
  .value ⟨status, art402ModificationMissingFacts f status⟩

/-!
## 5. Article 402(11) & (12^1) — Uncertain Consignee Omission for Waterway Energy Movements
Covers `Art. 402(11), (12^1)` + `HG 1/2016 pct. 126(5)-(6)`.
-/

structure Art402UncertainConsigneeFacts where
  isExportOrExternalTransitArt401_2_a_3_or_5 : Option Bool
  isIntraEuEnergyMovement : Option Bool
  bySeaOrInlandWaterways : Option Bool
  consigneeUncertainAtDraftSubmission : Option Bool
  notifiedAndAuthorizedByTerritorialCustoms : Option Bool
  deriving Repr, DecidableEq

inductive Art402UncertainConsigneeStatus where
  | authorizedToOmitConsigneeArt402_11
  | excludedExportOrExternalTransitArt402_12_1
  | ineligibleNotIntraEuEnergyWaterwayOrKnownConsignee
  | deniedMissingCustomsNoticeOrAuthorizationPct126_6
  | needsEvidence
  deriving Repr, DecidableEq

structure Art402UncertainConsigneeResult where
  omissionStatus : Art402UncertainConsigneeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art402UncertainConsigneeMissingFacts (f : Art402UncertainConsigneeFacts)
    (status : Art402UncertainConsigneeStatus) : List FactKey :=
  if status != .needsEvidence then []
  else
    (if f.isExportOrExternalTransitArt401_2_a_3_or_5.isNone then
      [.inputFact "f_is_export_or_external_transit_art401_2_a_3_or_5" []] else []) ++
    (if f.isIntraEuEnergyMovement.isNone then [.inputFact "f_is_intra_eu_energy_movement" []] else []) ++
    (if f.bySeaOrInlandWaterways.isNone then [.inputFact "f_by_sea_or_inland_waterways" []] else []) ++
    (if f.consigneeUncertainAtDraftSubmission.isNone then
      [.inputFact "f_consignee_uncertain_at_draft_submission" []] else []) ++
    (if f.notifiedAndAuthorizedByTerritorialCustoms.isNone then
      [.inputFact "f_notified_and_authorized_by_territorial_customs" []] else [])

/-- `Art. 402(11), (12^1)` & `HG 1/2016 pct. 126(5)-(6)`: Evaluates authorization to omit uncertain
    consignee data for intra-EU sea/inland-waterway energy movements, strictly enforcing the
    `Art. 402(12^1)` exclusion for export (`Art. 401(2)(a)(3)`) and external transit (`Art. 401(2)(a)(5)`). -/
def evalArt402UncertainConsigneeWaterway (f : Art402UncertainConsigneeFacts) :
    Verdict Art402UncertainConsigneeResult :=
  let status : Art402UncertainConsigneeStatus :=
    if f.isExportOrExternalTransitArt401_2_a_3_or_5 == some true then
      .excludedExportOrExternalTransitArt402_12_1
    else if f.isIntraEuEnergyMovement == some false ||
            f.bySeaOrInlandWaterways == some false ||
            f.consigneeUncertainAtDraftSubmission == some false then
      .ineligibleNotIntraEuEnergyWaterwayOrKnownConsignee
    else if f.notifiedAndAuthorizedByTerritorialCustoms == some false then
      .deniedMissingCustomsNoticeOrAuthorizationPct126_6
    else if f.isExportOrExternalTransitArt401_2_a_3_or_5 == none ||
            f.isIntraEuEnergyMovement == none ||
            f.bySeaOrInlandWaterways == none ||
            f.consigneeUncertainAtDraftSubmission == none ||
            f.notifiedAndAuthorizedByTerritorialCustoms == none then
      .needsEvidence
    else
      .authorizedToOmitConsigneeArt402_11
  .value ⟨status, art402UncertainConsigneeMissingFacts f status⟩

/-!
## 6. Article 415(1)-(5) — Duty-Paid Intra-EU Movement Conditions, Guarantee Providers & HG pct. 137 Floor
Covers `Art. 415(1)-(5)`, `Art. 414^8(1)(a),(c),(d)`, `HG 1/2016 pct. 137(1)-(3),(13),(16)` and `pct. 138(1),(3)-(4)`.
-/

inductive Art415GuaranteeProvider where
  | certifiedConsignee
  | carrier
  | ownerOfGoods
  | certifiedConsignor
  | jointCombinationPermittedParties
  | unrelatedThirdParty
  | noneProvided
  | unknown
  deriving Repr, DecidableEq

inductive Art415ConsigneeCategory where
  | regularCertifiedConsignee
  | occasionalCertifiedConsignee
  | unknown
  deriving Repr, DecidableEq

structure Art415DutyPaidMovementFacts where
  esadProcessedUnderArt416 : Option Bool
  guaranteeProvider : Art415GuaranteeProvider
  guaranteePostedBeforeDispatch : Option Bool
  guaranteeValidThroughoutEu : Option Bool
  consigneeCategory : Art415ConsigneeCategory
  referenceExciseBasisLei : Option Rat
  cleanConsecutiveMonths : Option Nat
  customsReductionApproved : Option Bool
  consigneeConsentsToChecksArt414_8_1_d : Option Bool
  excisePaymentCommitmentNextWorkingDayArt414_8_1_c : Option Bool
  movementEndDate : Option Day
  deriving Repr, DecidableEq

inductive Art415MovementComplianceStatus where
  | compliantArt415
  | nonCompliantMissingEsadArt415_1
  | nonCompliantInvalidGuaranteeProviderArt415_3
  | nonCompliantGuaranteeNotEuWideArt415_4
  | nonCompliantMissingPreDispatchGuaranteeOrObligationsArt415_2
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art415GuaranteeProviderStatus where
  | permittedConsigneeArt414_8_1_a
  | permittedAlternativeOrJointArt415_3
  | rejectedUnrelatedOrMissing
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art415EuValidityStatus where
  | validThroughoutEuArt415_4
  | invalidNotEuWideArt415_4
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art415GuaranteeCalculation where
  | fixedAmountLei (amountLei : Rat)
  | baseAmountPendingReductionApprovalLei (amountLei : Rat)
  | undeterminedNeedsBasisOrCategory
  deriving Repr, DecidableEq

inductive Art415ReductionTier where
  | noReduction
  | reduction50PctTwoCleanYearsPct137_13_a
  | reduction75PctThreeCleanYearsPct137_13_b
  | notApplicableOccasionalConsignee
  | eligiblePendingCustomsApproval
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art415PaymentDeadline where
  | dueOnDay (day : Day)
  | nextWorkingDayAfterReceiptArt414_8_1_c
  | calendarOutOf2025_2032RangeNeedsVerification
  deriving Repr, DecidableEq

structure Art415DutyPaidMovementResult where
  movementComplianceStatus : Art415MovementComplianceStatus
  guaranteeProviderStatus : Art415GuaranteeProviderStatus
  guaranteeEuValidityStatus : Art415EuValidityStatus
  requiredGuarantee : Art415GuaranteeCalculation
  appliedReductionTier : Art415ReductionTier
  excisePaymentDeadline : Art415PaymentDeadline
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveArt415Provider (p : Art415GuaranteeProvider) : Art415GuaranteeProviderStatus :=
  match p with
  | .certifiedConsignee => .permittedConsigneeArt414_8_1_a
  | .carrier | .ownerOfGoods | .certifiedConsignor | .jointCombinationPermittedParties =>
      .permittedAlternativeOrJointArt415_3
  | .unrelatedThirdParty | .noneProvided => .rejectedUnrelatedOrMissing
  | .unknown => .undeterminedNeedsEvidence

private def resolveArt415EuValidity (v : Option Bool) : Art415EuValidityStatus :=
  match v with
  | some true => .validThroughoutEuArt415_4
  | some false => .invalidNotEuWideArt415_4
  | none => .undeterminedNeedsEvidence

private def computeArt415GuaranteeAndTier (cat : Art415ConsigneeCategory)
    (basisOpt : Option Rat) (cleanMonthsOpt : Option Nat) (approvedOpt : Option Bool) :
    Art415GuaranteeCalculation × Art415ReductionTier :=
  match cat with
  | .unknown => (.undeterminedNeedsBasisOrCategory, .undeterminedNeedsEvidence)
  | .occasionalCertifiedConsignee =>
      match basisOpt with
      | some b => (.fixedAmountLei b, .notApplicableOccasionalConsignee)
      | none => (.undeterminedNeedsBasisOrCategory, .notApplicableOccasionalConsignee)
  | .regularCertifiedConsignee =>
      match cleanMonthsOpt, approvedOpt with
      | some m, some true =>
          if m ≥ 36 then
            let guar := match basisOpt with
              | some b => .fixedAmountLei (b * (3 : Rat) / 200)
              | none => .undeterminedNeedsBasisOrCategory
            (guar, .reduction75PctThreeCleanYearsPct137_13_b)
          else if m ≥ 24 then
            let guar := match basisOpt with
              | some b => .fixedAmountLei (b * (3 : Rat) / 100)
              | none => .undeterminedNeedsBasisOrCategory
            (guar, .reduction50PctTwoCleanYearsPct137_13_a)
          else
            let guar := match basisOpt with
              | some b => .fixedAmountLei (b * (6 : Rat) / 100)
              | none => .undeterminedNeedsBasisOrCategory
            (guar, .noReduction)
      | some _, some false =>
          let guar := match basisOpt with
            | some b => .fixedAmountLei (b * (6 : Rat) / 100)
            | none => .undeterminedNeedsBasisOrCategory
          (guar, .noReduction)
      | some m, none =>
          if m ≥ 24 then
            let guar := match basisOpt with
              | some b => .baseAmountPendingReductionApprovalLei (b * (6 : Rat) / 100)
              | none => .undeterminedNeedsBasisOrCategory
            (guar, .eligiblePendingCustomsApproval)
          else
            let guar := match basisOpt with
              | some b => .fixedAmountLei (b * (6 : Rat) / 100)
              | none => .undeterminedNeedsBasisOrCategory
            (guar, .noReduction)
      | none, some false =>
          let guar := match basisOpt with
            | some b => .fixedAmountLei (b * (6 : Rat) / 100)
            | none => .undeterminedNeedsBasisOrCategory
          (guar, .noReduction)
      | none, _ =>
          (.undeterminedNeedsBasisOrCategory, .undeterminedNeedsEvidence)

/-- `Art. 415(1)-(5)`, `Art. 414^8(1)(a),(c),(d)` & `HG 1/2016 pct. 137(1)-(3),(13),(16)`:
    Evaluates duty-paid intra-EU movement compliance (e-SAD under Art. 416, permitted guarantee
    providers under Art. 415(3), EU-wide guarantee validity under Art. 415(4), cumulative
    Art. 414^8(1)(a),(c),(d) obligations under Art. 415(2)), computes the HG `pct. 137` statutory
    guarantee floor (6% regular / 100% occasional, with 50% and 75% clean-history reductions),
    and calculates the next-working-day excise payment deadline. -/
def evalArt415DutyPaidMovementAndGuarantee (f : Art415DutyPaidMovementFacts) :
    Verdict Art415DutyPaidMovementResult :=
  let negBasis : Bool := match f.referenceExciseBasisLei with | some b => decide (b < 0) | none => false
  if negBasis then
    .blocked (.conflict 41500 41500)
  else
    let provSt := resolveArt415Provider f.guaranteeProvider
    let euSt := resolveArt415EuValidity f.guaranteeValidThroughoutEu
    let (guarCalc, redTier) :=
      computeArt415GuaranteeAndTier f.consigneeCategory f.referenceExciseBasisLei
        f.cleanConsecutiveMonths f.customsReductionApproved
    let compSt : Art415MovementComplianceStatus :=
      if f.esadProcessedUnderArt416 == some false then .nonCompliantMissingEsadArt415_1
      else if provSt == .rejectedUnrelatedOrMissing then .nonCompliantInvalidGuaranteeProviderArt415_3
      else if euSt == .invalidNotEuWideArt415_4 then .nonCompliantGuaranteeNotEuWideArt415_4
      else if f.guaranteePostedBeforeDispatch == some false ||
              f.consigneeConsentsToChecksArt414_8_1_d == some false ||
              f.excisePaymentCommitmentNextWorkingDayArt414_8_1_c == some false then
        .nonCompliantMissingPreDispatchGuaranteeOrObligationsArt415_2
      else if f.esadProcessedUnderArt416 == none || provSt == .undeterminedNeedsEvidence ||
              euSt == .undeterminedNeedsEvidence || f.guaranteePostedBeforeDispatch == none ||
              f.consigneeConsentsToChecksArt414_8_1_d == none ||
              f.excisePaymentCommitmentNextWorkingDayArt414_8_1_c == none ||
              guarCalc == .undeterminedNeedsBasisOrCategory || redTier == .undeterminedNeedsEvidence then
        .needsEvidence
      else
        .compliantArt415
    let deadline : Art415PaymentDeadline :=
      match f.movementEndDate with
      | none => .nextWorkingDayAfterReceiptArt414_8_1_c
      | some endDay =>
          match evalNextWorkingDayVerdict (endDay + 1) with
          | .value dueDay => .dueOnDay dueDay
          | _ => .calendarOutOf2025_2032RangeNeedsVerification
    let mf : List FactKey :=
      (if compSt == .needsEvidence then
        (if f.esadProcessedUnderArt416.isNone then [.inputFact "f_esad_processed_under_art416" []] else []) ++
        (if f.guaranteeProvider == .unknown then [.inputFact "f_guarantee_provider" []] else []) ++
        (if f.guaranteePostedBeforeDispatch.isNone then [.inputFact "f_guarantee_posted_before_dispatch" []] else []) ++
        (if f.guaranteeValidThroughoutEu.isNone then [.inputFact "f_guarantee_valid_throughout_eu" []] else []) ++
        (if f.consigneeConsentsToChecksArt414_8_1_d.isNone then
          [.inputFact "f_consignee_consents_to_checks_art414_8_1_d" []] else []) ++
        (if f.excisePaymentCommitmentNextWorkingDayArt414_8_1_c.isNone then
          [.inputFact "f_excise_payment_commitment_next_working_day_art414_8_1_c" []] else [])
      else []) ++
      (if guarCalc == .undeterminedNeedsBasisOrCategory then
        (if f.consigneeCategory == .unknown then [.inputFact "f_consignee_category" []] else []) ++
        (if f.referenceExciseBasisLei.isNone then [.inputFact "f_reference_excise_basis_lei" []] else [])
      else []) ++
      (if f.consigneeCategory == .regularCertifiedConsignee &&
          (redTier == .eligiblePendingCustomsApproval || redTier == .undeterminedNeedsEvidence) then
        (if f.cleanConsecutiveMonths.isNone then [.inputFact "f_clean_consecutive_months" []] else []) ++
        (if f.customsReductionApproved.isNone then [.inputFact "f_customs_reduction_approved" []] else [])
      else []) ++
      (if deadline == .nextWorkingDayAfterReceiptArt414_8_1_c && f.movementEndDate.isNone then
        [.inputFact "f_movement_end_date" []]
      else [])
    .value ⟨compSt, provSt, euSt, guarCalc, redTier, deadline, mf⟩

/-!
## 7. Article 415(6)-(7) — Existing Excise Operators Acting as Certified Consignor/Consignee by Notification
Covers `Art. 415(6)-(7)` + `HG 1/2016 pct. 137(17)-(23)`.
-/

inductive Art415ExistingOperatorRole where
  | authorizedWarehousekeeper
  | registeredConsignor
  | registeredConsignee
  | otherOperator
  | unknown
  deriving Repr, DecidableEq

inductive Art415RequestedCertifiedRole where
  | certifiedConsignorArt415_6
  | certifiedConsigneeArt415_7 (guaranteePosted : Option Bool)
  deriving Repr, DecidableEq

structure Art415CertifiedRoleFacts where
  currentAuthorization : Art415ExistingOperatorRole
  requestedCertifiedRole : Art415RequestedCertifiedRole
  notifiedTerritorialCustoms : Option Bool
  certifiedCodeAssigned : Option Bool
  usesSameLocationAsExistingAuth : Option Bool
  productsCoveredByExistingAuth : Option Bool
  deriving Repr, DecidableEq

inductive Art415CertifiedRoleStatus where
  | permittedAsCertifiedConsignorArt415_6
  | permittedAsCertifiedConsigneeArt415_7
  | ineligibleRoleMismatchArt415_6_or_7
  | blockedPriorNotificationOrCodeRequiredPct137_17_19
  | blockedProductsOutsideExistingAuthAtSameLocationPct137_21_22
  | blockedGuaranteeRequiredForCertifiedConsigneePct137_23
  | needsEvidence
  deriving Repr, DecidableEq

structure Art415CertifiedRoleResult where
  roleEligibilityStatus : Art415CertifiedRoleStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art415CertifiedRoleMissingFacts (f : Art415CertifiedRoleFacts)
    (status : Art415CertifiedRoleStatus) : List FactKey :=
  if status != .needsEvidence then []
  else
    let isConsignee :=
      match f.requestedCertifiedRole with
      | .certifiedConsigneeArt415_7 _ => true
      | .certifiedConsignorArt415_6 => false
    (if f.currentAuthorization == .unknown then [.inputFact "f_current_authorization" []] else []) ++
    (if f.notifiedTerritorialCustoms.isNone then [.inputFact "f_notified_territorial_customs" []] else []) ++
    (if f.certifiedCodeAssigned.isNone then [.inputFact "f_certified_code_assigned" []] else []) ++
    (if f.currentAuthorization == .authorizedWarehousekeeper ||
        (isConsignee && f.currentAuthorization == .registeredConsignee) then
      (if f.usesSameLocationAsExistingAuth.isNone then
        [.inputFact "f_uses_same_location_as_existing_auth" []] else []) ++
      (if f.usesSameLocationAsExistingAuth == some true && f.productsCoveredByExistingAuth.isNone then
        [.inputFact "f_products_covered_by_existing_auth" []] else [])
    else []) ++
    (match f.requestedCertifiedRole with
    | .certifiedConsigneeArt415_7 none =>
        [.inputFact "f_requested_certified_role_certified_consignee_art415_7_guarantee_posted" []]
    | _ => [])

/-- `Art. 415(6)-(7)` & `HG 1/2016 pct. 137(17)-(23)`: Evaluates whether an authorised warehousekeeper,
    registered consignor, or registered consignee may act as a certified consignor (`415(6)`) or
    certified consignee (`415(7)`) via prior territorial customs notification, enforcing the exact
    role matrix, certified excise code assignment, same-location authorised-product limit, and
    mandatory guarantee for certified consignees. -/
def evalArt415CertifiedRoleByNotification (f : Art415CertifiedRoleFacts) :
    Verdict Art415CertifiedRoleResult :=
  let status : Art415CertifiedRoleStatus :=
    match f.requestedCertifiedRole with
    | .certifiedConsignorArt415_6 =>
        match f.currentAuthorization with
        | .registeredConsignee | .otherOperator => .ineligibleRoleMismatchArt415_6_or_7
        | .unknown => .needsEvidence
        | .authorizedWarehousekeeper | .registeredConsignor =>
            -- `pct. 137(21)` limits products only at places entered in a fiscal-warehouse authorisation.
            let warehouseLimit := f.currentAuthorization == .authorizedWarehousekeeper
            if f.notifiedTerritorialCustoms == some false || f.certifiedCodeAssigned == some false then
              .blockedPriorNotificationOrCodeRequiredPct137_17_19
            else if warehouseLimit && f.usesSameLocationAsExistingAuth == some true &&
                    f.productsCoveredByExistingAuth == some false then
              .blockedProductsOutsideExistingAuthAtSameLocationPct137_21_22
            else if f.notifiedTerritorialCustoms == none || f.certifiedCodeAssigned == none ||
                    (warehouseLimit && (f.usesSameLocationAsExistingAuth == none ||
                      (f.usesSameLocationAsExistingAuth == some true &&
                        f.productsCoveredByExistingAuth == none))) then
              .needsEvidence
            else
              .permittedAsCertifiedConsignorArt415_6
    | .certifiedConsigneeArt415_7 guarPosted =>
        match f.currentAuthorization with
        | .registeredConsignor | .otherOperator => .ineligibleRoleMismatchArt415_6_or_7
        | .unknown => .needsEvidence
        | .authorizedWarehousekeeper | .registeredConsignee =>
            if f.notifiedTerritorialCustoms == some false || f.certifiedCodeAssigned == some false then
              .blockedPriorNotificationOrCodeRequiredPct137_17_19
            else if f.usesSameLocationAsExistingAuth == some true &&
                    f.productsCoveredByExistingAuth == some false then
              .blockedProductsOutsideExistingAuthAtSameLocationPct137_21_22
            else if guarPosted == some false then
              .blockedGuaranteeRequiredForCertifiedConsigneePct137_23
            else if f.notifiedTerritorialCustoms == none || f.certifiedCodeAssigned == none ||
                    f.usesSameLocationAsExistingAuth == none || guarPosted == none ||
                    (f.usesSameLocationAsExistingAuth == some true && f.productsCoveredByExistingAuth == none) then
              .needsEvidence
            else
              .permittedAsCertifiedConsigneeArt415_7
  .value ⟨status, art415CertifiedRoleMissingFacts f status⟩

/-!
## 8. Article 417(1)-(4), (6) (+ Art. 417(5) External Caveat) — Inbound Distance Selling to Romania
Covers `Art. 417(1)-(4), (6)` + `HG 1/2016 pct. 139(1)-(2), (6), (13)-(16)`.
-/

inductive Art417BuyerCategory where
  | nonIndependentNonAuthorizedInRo
  | authorizedWarehousekeeperOrRegisteredOrCertified
  | independentEconomicActivity
  | notEstablishedInRomania
  | unknown
  deriving Repr, DecidableEq

inductive Art417TransportArrangement where
  | byOrOnBehalfOfIndependentConsignor
  | byPrivateBuyerForOwnUseArt413
  | unknown
  deriving Repr, DecidableEq

inductive Art417LiableChannel where
  | nonResidentConsignorDirectly
  | authorizedRoFiscalRepresentative (cleanCustomsTaxRecord : Option Bool)
  | unauthorisedOrForeignRepresentative
  | unknown
  deriving Repr, DecidableEq

structure Art417InboundDistanceSaleFacts where
  releasedForConsumptionInOtherMs : Option Bool
  buyerStatusInRomania : Art417BuyerCategory
  transportArrangement : Art417TransportArrangement
  taxpayerChannel : Art417LiableChannel
  preDispatchRegistrationAndGuaranteeMet : Option Bool
  postDeliveryPaymentAndRecordsMet : Option Bool
  bilateralSimplificationClaimedArt417_5 : Option Bool
  deliveryDate : Option Day
  deriving Repr, DecidableEq

inductive Art417InboundClassificationStatus where
  | subjectToExciseInRomaniaArt417_1
  | outsideArt417PrivateIndividualTransportArt413
  | outsideArt417CommercialOrAuthorizedBuyerArt414
  | outsideArt417NotReleasedInOtherMs
  | outsideArt417BuyerNotEstablishedInRo
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art417LiablePartyStatus where
  | consignorAtCentralCustomsArt417_3
  | fiscalRepAtTerritorialCustomsArt417_3
  | invalidRepresentativeNotEstablishedOrAuthorized
  | barredFiscalRepOffensePct139_6
  | notApplicableOutsideArt417
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art417ComplianceStatus where
  | compliantArt417_4
  | conditionalExternalBilateralAgreementArt417_5
  | nonCompliantInvalidOrBarredRepresentativeArt417_3
  | nonCompliantMissingPreDispatchRegistrationOrGuarantee
  | nonCompliantMissingPaymentOrAccountingRecords
  | notApplicableOutsideArt417
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art417DeadlineStatus where
  | dueOnDay (day : Day)
  | nextWorkingDayAfterDeliveryPct139_14
  | calendarOutOf2025_2032RangeNeedsVerification
  | notApplicable
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art417StatementDeadlineStatus where
  | dueOnDay (day : Day)
  | fifteenthOfFollowingMonthArt417_6
  | calendarOutOf2025_2032RangeNeedsVerification
  | notApplicable
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art417InboundDistanceSaleResult where
  classificationStatus : Art417InboundClassificationStatus
  liablePartyAndAuthority : Art417LiablePartyStatus
  complianceStatus : Art417ComplianceStatus
  excisePaymentDeadline : Art417DeadlineStatus
  monthlyStatementDeadline : Art417StatementDeadlineStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveArt417LiableParty (ch : Art417LiableChannel) : Art417LiablePartyStatus :=
  match ch with
  | .nonResidentConsignorDirectly => .consignorAtCentralCustomsArt417_3
  | .authorizedRoFiscalRepresentative (some true) => .fiscalRepAtTerritorialCustomsArt417_3
  | .authorizedRoFiscalRepresentative (some false) => .barredFiscalRepOffensePct139_6
  | .authorizedRoFiscalRepresentative none => .undeterminedNeedsEvidence
  | .unauthorisedOrForeignRepresentative => .invalidRepresentativeNotEstablishedOrAuthorized
  | .unknown => .undeterminedNeedsEvidence

private def art417InboundMissingFacts (f : Art417InboundDistanceSaleFacts)
    (res : Art417InboundDistanceSaleResult) : List FactKey :=
  if res.classificationStatus == .needsEvidence then
    (if f.releasedForConsumptionInOtherMs.isNone then
      [.inputFact "f_released_for_consumption_in_other_ms" []] else []) ++
    (if f.buyerStatusInRomania == .unknown then [.inputFact "f_buyer_status_in_romania" []] else []) ++
    (if f.transportArrangement == .unknown then [.inputFact "f_transport_arrangement" []] else [])
  else
    (if res.liablePartyAndAuthority == .undeterminedNeedsEvidence then
      match f.taxpayerChannel with
      | .unknown => [.inputFact "f_taxpayer_channel" []]
      | .authorizedRoFiscalRepresentative none =>
          [.inputFact "f_taxpayer_channel_authorized_ro_fiscal_representative_clean_customs_tax_record" []]
      | _ => []
    else []) ++
    (if res.complianceStatus == .undeterminedNeedsEvidence then
      (if f.preDispatchRegistrationAndGuaranteeMet.isNone then
        [.inputFact "f_pre_dispatch_registration_and_guarantee_met" []] else []) ++
      (if f.postDeliveryPaymentAndRecordsMet.isNone then
        [.inputFact "f_post_delivery_payment_and_records_met" []] else [])
    else []) ++
    (if res.excisePaymentDeadline == .nextWorkingDayAfterDeliveryPct139_14 && f.deliveryDate.isNone then
      [.inputFact "f_delivery_date" []]
    else [])

/-- `Art. 417(1)-(4), (6)` & `HG 1/2016 pct. 139(1)-(2), (6), (13)-(16)`: Classifies inbound EU-to-RO
    excise distance sales, determines Romanian chargeability at delivery and next-working-day payment
    deadline, identifies the liable party (consignor at central customs vs authorised RO fiscal
    representative at territorial customs), checks Art. 417(4) compliance without silently overriding
    unverified Art. 417(5) bilateral agreements, and computes the Art. 417(6) 15th-of-following-month
    monthly statement deadline. -/
def evalArt417InboundDistanceSale (f : Art417InboundDistanceSaleFacts) :
    Verdict Art417InboundDistanceSaleResult :=
  let res : Art417InboundDistanceSaleResult :=
    -- 1. Exclusion checks under Art. 417(1)
    if f.releasedForConsumptionInOtherMs == some false then
      ⟨.outsideArt417NotReleasedInOtherMs, .notApplicableOutsideArt417,
        .notApplicableOutsideArt417, .notApplicable, .notApplicable, []⟩
    else if f.buyerStatusInRomania == .notEstablishedInRomania then
      ⟨.outsideArt417BuyerNotEstablishedInRo, .notApplicableOutsideArt417,
        .notApplicableOutsideArt417, .notApplicable, .notApplicable, []⟩
    else if f.buyerStatusInRomania == .authorizedWarehousekeeperOrRegisteredOrCertified ||
            f.buyerStatusInRomania == .independentEconomicActivity then
      ⟨.outsideArt417CommercialOrAuthorizedBuyerArt414, .notApplicableOutsideArt417,
        .notApplicableOutsideArt417, .notApplicable, .notApplicable, []⟩
    else if f.transportArrangement == .byPrivateBuyerForOwnUseArt413 then
      ⟨.outsideArt417PrivateIndividualTransportArt413, .notApplicableOutsideArt417,
        .notApplicableOutsideArt417, .notApplicable, .notApplicable, []⟩
    else
      let classified := f.releasedForConsumptionInOtherMs == some true &&
        f.buyerStatusInRomania == .nonIndependentNonAuthorizedInRo &&
        f.transportArrangement == .byOrOnBehalfOfIndependentConsignor
      if !classified then
        ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence,
          .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
      else
        let liableSt := resolveArt417LiableParty f.taxpayerChannel
        let compSt : Art417ComplianceStatus :=
          if f.bilateralSimplificationClaimedArt417_5 == some true then
            .conditionalExternalBilateralAgreementArt417_5
          else if liableSt == .invalidRepresentativeNotEstablishedOrAuthorized ||
                  liableSt == .barredFiscalRepOffensePct139_6 then
            .nonCompliantInvalidOrBarredRepresentativeArt417_3
          else if f.preDispatchRegistrationAndGuaranteeMet == some false then
            .nonCompliantMissingPreDispatchRegistrationOrGuarantee
          else if f.postDeliveryPaymentAndRecordsMet == some false then
            .nonCompliantMissingPaymentOrAccountingRecords
          else if liableSt == .undeterminedNeedsEvidence ||
                  f.preDispatchRegistrationAndGuaranteeMet == none ||
                  f.postDeliveryPaymentAndRecordsMet == none then
            .undeterminedNeedsEvidence
          else
            .compliantArt417_4
        let payment : Art417DeadlineStatus :=
          match f.deliveryDate with
          | none => .nextWorkingDayAfterDeliveryPct139_14
          | some delDay =>
              match evalNextWorkingDayVerdict (delDay + 1) with
              | .value day => .dueOnDay day
              | _ => .calendarOutOf2025_2032RangeNeedsVerification
        let statement : Art417StatementDeadlineStatus :=
          match f.deliveryDate with
          | none => .fifteenthOfFollowingMonthArt417_6
          | some delDay =>
              match following15WorkingDayVerdict delDay with
              | .value day => .dueOnDay day
              | _ => .calendarOutOf2025_2032RangeNeedsVerification
        ⟨.subjectToExciseInRomaniaArt417_1, liableSt, compSt, payment, statement, []⟩
  .value { res with missingFacts := art417InboundMissingFacts f res }

/-!
## 9. Article 417(7) — Outbound Distance Selling from Romania & Romanian Excise Refund
Covers `Art. 417(7)` + `HG 1/2016 pct. 139(18)-(26)` + `CPF Art. 219`.
-/

structure Art417OutboundDistanceSaleFacts where
  releasedForConsumptionInRomania : Option Bool
  buyerInOtherMsNonAuthorizedNonIndependent : Option Bool
  transportByOrOnBehalfOfRoConsignor : Option Bool
  art417_4ProcedureFollowedInDestMs : Option Bool
  strictDeliveryRecordsKeptPct139_19 : Option Bool
  destinationMsExcisePaymentDate : Option Day
  refundClaimDate : Option Day
  roExcisePaidLei : Option Rat
  claimedRefundLei : Option Rat
  deriving Repr, DecidableEq

inductive Art417OutboundTaxationStatus where
  | taxableInDestinationMsArt417_7
  | outsideArt417_7NotOutboundDistanceSale
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art417RefundEligibilityStatus where
  | eligibleWithinQuarterlyDeadlinePct139_21
  | eligibleLateWithinFiveYearPrescriptionPct139_21
  | eligibleQuarterlyTimelinessNeedsCalendarPct139_21
  | eligiblePendingClaimDatePct139_21
  | deniedMissingArt417_4OrRecords
  | deniedNoRomanianExcisePaidArt417_7
  | deniedClaimBeforeDestinationPaymentPct139_22
  | deniedPrescribedCpfArt219
  | prescriptionEndNeedsHolidayCalendarCpfArt219
  | notApplicableOutsideArt417_7
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art417RefundCap where
  | fullClaimedAmountLei (amountLei : Rat)
  | cappedAtRoExcisePaidLei (amountLei : Rat)
  | notApplicable
  | undeterminedNeedsAmounts
  deriving Repr, DecidableEq

inductive Art417QuarterlyDeadline where
  | dueOnDay (day : Day)
  | twentyFifthAfterPaymentQuarterPct139_21
  | calendarOutOf2025_2032RangeNeedsVerification
  | notApplicable
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art417OutboundDistanceSaleResult where
  outboundTaxationStatus : Art417OutboundTaxationStatus
  refundEligibilityStatus : Art417RefundEligibilityStatus
  maximumRefundableLei : Art417RefundCap
  quarterlyClaimDeadline : Art417QuarterlyDeadline
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def computeArt417RefundCap (roPaidOpt claimedOpt : Option Rat) : Art417RefundCap :=
  match roPaidOpt, claimedOpt with
  | some roPaid, some claimed =>
      if claimed ≤ roPaid then .fullClaimedAmountLei claimed
      else .cappedAtRoExcisePaidLei roPaid
  | _, _ => .undeterminedNeedsAmounts

/-- `HG 1/2016 pct. 139(21)-(22)` + `CPF Arts. 75, 219(1)`: a claim filed after the quarterly 25th keeps the
    refund right until the prescription anniversary, extended to the next working day. Outside the verified
    holiday table only the part that depends on the extension stays open. -/
private def classifyArt417Claim (payDay claimDay : Day) : Art417RefundEligibilityStatus :=
  let quarterlyDue : Option Day :=
    match quarterly25WorkingDayVerdict payDay with
    | .value due => some due
    | _ => none
  let anniversary := art219PrescriptionAnniversaryDay payDay
  let afterQuarter : Art417RefundEligibilityStatus :=
    if quarterlyDue.isSome then .eligibleLateWithinFiveYearPrescriptionPct139_21
    else .eligibleQuarterlyTimelinessNeedsCalendarPct139_21
  if claimDay < payDay then .deniedClaimBeforeDestinationPaymentPct139_22
  else if claimDay ≤ quarterlyDue.getD (quarterly25NominalDay payDay) then
    .eligibleWithinQuarterlyDeadlinePct139_21
  else if claimDay ≤ anniversary then afterQuarter
  else
    match evalNextWorkingDayVerdict anniversary with
    | .value lastDay => if claimDay ≤ lastDay then afterQuarter else .deniedPrescribedCpfArt219
    | _ => .prescriptionEndNeedsHolidayCalendarCpfArt219

private def art417OutboundMissingFacts (f : Art417OutboundDistanceSaleFacts)
    (res : Art417OutboundDistanceSaleResult) : List FactKey :=
  if res.outboundTaxationStatus == .needsEvidence then
    (if f.releasedForConsumptionInRomania.isNone then
      [.inputFact "f_released_for_consumption_in_romania" []] else []) ++
    (if f.buyerInOtherMsNonAuthorizedNonIndependent.isNone then
      [.inputFact "f_buyer_in_other_ms_non_authorized_non_independent" []] else []) ++
    (if f.transportByOrOnBehalfOfRoConsignor.isNone then
      [.inputFact "f_transport_by_or_on_behalf_of_ro_consignor" []] else [])
  else
    (if res.refundEligibilityStatus == .undeterminedNeedsEvidence then
      (if f.art417_4ProcedureFollowedInDestMs.isNone then
        [.inputFact "f_art417_4_procedure_followed_in_dest_ms" []] else []) ++
      (if f.strictDeliveryRecordsKeptPct139_19.isNone then
        [.inputFact "f_strict_delivery_records_kept_pct139_19" []] else []) ++
      (if f.destinationMsExcisePaymentDate.isNone then
        [.inputFact "f_destination_ms_excise_payment_date" []] else [])
    else if res.refundEligibilityStatus == .eligiblePendingClaimDatePct139_21 && f.refundClaimDate.isNone then
      [.inputFact "f_refund_claim_date" []]
    else []) ++
    (if res.maximumRefundableLei == .undeterminedNeedsAmounts then
      (if f.roExcisePaidLei.isNone then [.inputFact "f_ro_excise_paid_lei" []] else []) ++
      (if f.claimedRefundLei.isNone then [.inputFact "f_claimed_refund_lei" []] else [])
    else [])

/-- `Art. 417(7)` & `HG 1/2016 pct. 139(18)-(26)`: Classifies outbound RO-to-other-EU-MS distance
    sales, assigns destination-MS taxation, evaluates Romanian excise refund eligibility (requiring
    Art. 417(4) destination procedures, `pct. 139(19)` records, and destination-MS excise payment),
    computes the quarterly 25th claim deadline with non-forfeiture within CPF Art. 219's 5-year
    prescription period, and caps the refund at Romanian excise paid (`pct. 139(26)`). -/
def evalArt417OutboundDistanceSaleRefund (f : Art417OutboundDistanceSaleFacts) :
    Verdict Art417OutboundDistanceSaleResult :=
  let negRo := match f.roExcisePaidLei with | some x => x < 0 | none => false
  let negCl := match f.claimedRefundLei with | some x => x < 0 | none => false
  if negRo || negCl then
    .blocked (.conflict 41700 41700)
  else
    let res : Art417OutboundDistanceSaleResult :=
      if f.releasedForConsumptionInRomania == some false ||
         f.buyerInOtherMsNonAuthorizedNonIndependent == some false ||
         f.transportByOrOnBehalfOfRoConsignor == some false then
        ⟨.outsideArt417_7NotOutboundDistanceSale, .notApplicableOutsideArt417_7,
          .notApplicable, .notApplicable, []⟩
      else if f.releasedForConsumptionInRomania == none ||
              f.buyerInOtherMsNonAuthorizedNonIndependent == none ||
              f.transportByOrOnBehalfOfRoConsignor == none then
        ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsAmounts,
          .undeterminedNeedsEvidence, []⟩
      else
        let deadline : Art417QuarterlyDeadline :=
          match f.destinationMsExcisePaymentDate with
          | none => .twentyFifthAfterPaymentQuarterPct139_21
          | some payDay =>
              match quarterly25WorkingDayVerdict payDay with
              | .value day => .dueOnDay day
              | _ => .calendarOutOf2025_2032RangeNeedsVerification
        let eligibility : Art417RefundEligibilityStatus :=
          if f.art417_4ProcedureFollowedInDestMs == some false ||
             f.strictDeliveryRecordsKeptPct139_19 == some false then .deniedMissingArt417_4OrRecords
          else if f.roExcisePaidLei == some 0 then .deniedNoRomanianExcisePaidArt417_7
          else if f.art417_4ProcedureFollowedInDestMs == none ||
                  f.strictDeliveryRecordsKeptPct139_19 == none then .undeterminedNeedsEvidence
          else
            match f.destinationMsExcisePaymentDate, f.refundClaimDate with
            | none, _ => .undeterminedNeedsEvidence
            | some _, none => .eligiblePendingClaimDatePct139_21
            | some payDay, some claimDay => classifyArt417Claim payDay claimDay
        let cap : Art417RefundCap :=
          match eligibility with
          | .deniedMissingArt417_4OrRecords | .deniedNoRomanianExcisePaidArt417_7
          | .deniedClaimBeforeDestinationPaymentPct139_22 | .deniedPrescribedCpfArt219 => .notApplicable
          | _ => computeArt417RefundCap f.roExcisePaidLei f.claimedRefundLei
        ⟨.taxableInDestinationMsArt417_7, eligibility, cap, deadline, []⟩
    .value { res with missingFacts := art417OutboundMissingFacts f res }

/-!
## 10. Universal Lean Kernel Proofs (`∀`) & Regression Checks
-/

/-- **U1 (`Art. 401(2)(a)(2)` + `Art. 336 pt. 8`)**: Domestic dispatch to a registered consignee
    is universally rejected for any non-released goods and third-country transit setting. -/
theorem art401_domestic_dispatch_to_registered_consignee_rejected
    (transit consignorCode consigneeCode onwardProof : Option Bool) :
    (evalArt401SuspensiveRouteAndLifecycle
      ⟨.fiscalWarehouse, .authorizedWarehousekeeperInAnyMs, .registeredConsigneeArt401_2_a_2,
       .standardNotReleasedForConsumption, some false, transit, consignorCode, consigneeCode, onwardProof⟩) =
      .value ⟨.rejectedDomesticDispatchToRegisteredConsigneeArt336_8,
              .recognizedDomesticAndIntraEuArt401_1,
              .notApplicableWarehouseDispatch,
              .notApplicableMovementNotPermitted,
              .notApplicableMovementNotPermitted,
              resolveThirdCountryTransit transit, []⟩ := by
  cases transit <;> rfl

/-- **U2 (`Art. 401(2)(a)(4)`)**: Domestic dispatch to an Art. 395(1) exempt recipient is
    universally rejected regardless of transit or import-evidence fields. -/
theorem art401_domestic_dispatch_to_art395_recipient_rejected
    (transit consignorCode consigneeCode onwardProof : Option Bool) :
    (evalArt401SuspensiveRouteAndLifecycle
      ⟨.fiscalWarehouse, .authorizedWarehousekeeperInAnyMs, .art395ExemptRecipientArt401_2_a_4,
       .standardNotReleasedForConsumption, some false, transit, consignorCode, consigneeCode, onwardProof⟩) =
      .value ⟨.rejectedDomesticDispatchToArt395Recipient,
              .recognizedDomesticAndIntraEuArt401_1,
              .notApplicableWarehouseDispatch,
              .notApplicableMovementNotPermitted,
              .notApplicableMovementNotPermitted,
              resolveThirdCountryTransit transit, []⟩ := by
  cases transit <;> rfl

/-- **U3 (`Art. 401(6)`)**: Zero-rate goods not released for consumption are permitted on a valid
    warehouse-to-warehouse route, while goods already released for consumption are universally rejected. -/
theorem art401_zero_rate_and_already_released_boundary
    (crossBorder transit consignorCode consigneeCode onwardProof : Option Bool) :
    (evalArt401SuspensiveRouteAndLifecycle
      ⟨.fiscalWarehouse, .authorizedWarehousekeeperInAnyMs, .anotherFiscalWarehouseArt401_2_a_1,
       .zeroRateNotReleasedForConsumption, crossBorder, transit, consignorCode, consigneeCode, onwardProof⟩) =
      .value ⟨.permittedZeroRateArt401_6, .recognizedDomesticAndIntraEuArt401_1,
              .notApplicableWarehouseDispatch,
              .uponLeavingDispatchFiscalWarehouseArt401_7,
              .uponConsigneeReceiptArt401_8_1,
              resolveThirdCountryTransit transit, []⟩ ∧
    (evalArt401SuspensiveRouteAndLifecycle
      ⟨.fiscalWarehouse, .authorizedWarehousekeeperInAnyMs, .anotherFiscalWarehouseArt401_2_a_1,
       .alreadyReleasedForConsumption, crossBorder, transit, consignorCode, consigneeCode, onwardProof⟩) =
      .value ⟨.rejectedAlreadyReleasedForConsumption, .recognizedDomesticAndIntraEuArt401_1,
              .notApplicableWarehouseDispatch,
              .notApplicableMovementNotPermitted,
              .notApplicableMovementNotPermitted,
              resolveThirdCountryTransit transit, []⟩ := by
  constructor <;> (cases transit <;> rfl)

/-- **U4 (`Art. 401(3)` + `Art. 371(2)` + `HG 1/2016 pct. 124(2)`)**: Romanian direct delivery
    universally rejects limited-authorisation registered consignees and manufactured tobacco. -/
theorem art401_direct_delivery_excludes_limited_auth_and_tobacco
    (cb tob desig phys : Option Bool) (endDate : Option Day) :
    evalArt401DirectDeliveryEligibility
      ⟨.romaniaArt401_3, .romanianRegisteredConsigneeLimitedArt371_2, cb, tob, desig, phys, endDate⟩ =
      .value ⟨.rejectedLimitedAuthArt371_2, .notApplicableRejected, .notApplicable, []⟩ ∧
    evalArt401DirectDeliveryEligibility
      ⟨.romaniaArt401_3, .romanianAuthorizedWarehousekeeper, cb, some true, desig, phys, endDate⟩ =
      .value ⟨.rejectedManufacturedTobaccoPct124_2, .notApplicableRejected, .notApplicable, []⟩ := by
  exact ⟨rfl, rfl⟩

/-- **U5 (`Art. 402(9)`)**: Once movement has begun or completed, e-AD cancellation is universally
    forbidden regardless of EMCS submission. -/
theorem art402_cancellation_forbidden_once_movement_begun (viaEmcs : Option Bool) :
    evalArt402EadCancellationOrRedirection ⟨.cancelEadArt402_9, .inProgress, viaEmcs⟩ =
      .value ⟨.cancellationForbiddenMovementAlreadyBegunArt402_9, []⟩ ∧
    evalArt402EadCancellationOrRedirection ⟨.cancelEadArt402_9, .completedArt401_8, viaEmcs⟩ =
      .value ⟨.cancellationForbiddenMovementAlreadyBegunArt402_9, []⟩ := by
  exact ⟨rfl, rfl⟩

/-- **U6 (`Art. 402(10)`)**: In-progress destination change universally forbids redirecting to an
    `Art. 401(2)(a)(4)` exempt recipient (omitted from Art. 402(10)'s permitted destination list). -/
theorem art402_redirection_excludes_art395_exempt_recipient
    (cb directOk avrOk viaEmcs : Option Bool) :
    evalArt402EadCancellationOrRedirection
      ⟨.changeDestinationOrConsigneeArt402_10 .art395ExemptRecipientArt401_2_a_4 cb directOk avrOk,
       .inProgress, viaEmcs⟩ =
      .value ⟨.redirectionForbiddenArt395ExcludedFromArt402_10, []⟩ := by
  rfl

/-- **U7 (`Art. 402(12^1)`)**: Export (`Art. 401(2)(a)(3)`) and external transit (`Art. 401(2)(a)(5)`)
    movements are universally excluded from Art. 402(11) uncertain-consignee omission. -/
theorem art402_uncertain_consignee_excluded_for_export_and_external_transit
    (energy water unc auth : Option Bool) :
    evalArt402UncertainConsigneeWaterway ⟨some true, energy, water, unc, auth⟩ =
      .value ⟨.excludedExportOrExternalTransitArt402_12_1, []⟩ := by
  rfl

/-- **U8 (`Art. 415(3)-(4)` & `HG pct. 137(2),(13)`)**: Unrelated third-party guarantee provider is
    universally rejected, non-EU-wide guarantee is universally non-compliant, and regular 6%/3%/1.5%
    guarantee rates hold universally for all non-negative excise bases. -/
theorem art415_provider_eu_validity_and_guarantee_formulas
    (b : Rat) (hb : ¬ (b < 0)) :
    computeArt415GuaranteeAndTier .regularCertifiedConsignee (some b) (some 12) (some false) =
      (.fixedAmountLei (b * (6 : Rat) / 100), .noReduction) ∧
    computeArt415GuaranteeAndTier .regularCertifiedConsignee (some b) (some 24) (some true) =
      (.fixedAmountLei (b * (3 : Rat) / 100), .reduction50PctTwoCleanYearsPct137_13_a) ∧
    computeArt415GuaranteeAndTier .regularCertifiedConsignee (some b) (some 36) (some true) =
      (.fixedAmountLei (b * (3 : Rat) / 200), .reduction75PctThreeCleanYearsPct137_13_b) ∧
    resolveArt415Provider .unrelatedThirdParty = .rejectedUnrelatedOrMissing ∧
    resolveArt415EuValidity (some false) = .invalidNotEuWideArt415_4 := by
  have _ := hb
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **U9 (`Art. 415(6)-(7)`)**: Role-matrix exclusivity — a registered consignee cannot act as
    certified consignor via Art. 415(6), and a registered consignor cannot act as certified
    consignee via Art. 415(7). -/
theorem art415_certified_role_matrix_exclusivity
    (notif code sameLoc prodCov guar : Option Bool) :
    evalArt415CertifiedRoleByNotification
      ⟨.registeredConsignee, .certifiedConsignorArt415_6, notif, code, sameLoc, prodCov⟩ =
      .value ⟨.ineligibleRoleMismatchArt415_6_or_7, []⟩ ∧
    evalArt415CertifiedRoleByNotification
      ⟨.registeredConsignor, .certifiedConsigneeArt415_7 guar, notif, code, sameLoc, prodCov⟩ =
      .value ⟨.ineligibleRoleMismatchArt415_6_or_7, []⟩ := by
  exact ⟨rfl, rfl⟩

/-- **U10 (`Art. 417(1),(5)`)**: Private buyer transporting for own use is universally outside Art. 417
    (routed to Art. 413), and claiming an external Art. 417(5) bilateral simplification on an inbound
    distance sale never silently marks compliance unconditional. -/
theorem art417_inbound_private_buyer_and_bilateral_caveat
    (ch : Art417LiableChannel) (pre post : Option Bool) :
    evalArt417InboundDistanceSale
      ⟨some true, .nonIndependentNonAuthorizedInRo, .byPrivateBuyerForOwnUseArt413,
       ch, pre, post, some false, none⟩ =
      .value ⟨.outsideArt417PrivateIndividualTransportArt413, .notApplicableOutsideArt417,
              .notApplicableOutsideArt417, .notApplicable, .notApplicable, []⟩ ∧
    ∃ mf, (evalArt417InboundDistanceSale
      ⟨some true, .nonIndependentNonAuthorizedInRo, .byOrOnBehalfOfIndependentConsignor,
       ch, pre, post, some true, none⟩) =
      .value ⟨.subjectToExciseInRomaniaArt417_1, resolveArt417LiableParty ch,
              .conditionalExternalBilateralAgreementArt417_5,
              .nextWorkingDayAfterDeliveryPct139_14,
              .fifteenthOfFollowingMonthArt417_6, mf⟩ := by
  exact ⟨rfl, _, rfl⟩

/-- **U11 (`HG 1/2016 pct. 139(26)`)**: Outbound distance-sale refund cap never exceeds either
    Romanian excise paid or the claimed refund amount. -/
theorem art417_outbound_refund_cap_bound (roPaid claimed : Rat) :
    match computeArt417RefundCap (some roPaid) (some claimed) with
    | .fullClaimedAmountLei x => x = claimed ∧ x ≤ roPaid
    | .cappedAtRoExcisePaidLei x => x = roPaid ∧ ¬ (claimed ≤ roPaid)
    | _ => False := by
  unfold computeArt417RefundCap
  by_cases h : claimed ≤ roPaid
  · simp [h]
  · simp [h]

/-- **U12 (`Art. 401(4)(c)`)**: goods a registered consignor sends from the place of import to another Member
    State never satisfy `Art. 401(4)` without the onward-dispatch proof, on any permitted destination. -/
theorem art401_import_onward_dispatch_requires_proof
    (dest : Art401SuspensiveDestination) (goods : Art401GoodsExciseStatus)
    (transit consignorCode consigneeCode : Option Bool) :
    match evalArt401SuspensiveRouteAndLifecycle
      ⟨.placeOfImport, .registeredConsignor, dest, goods, some true, transit,
       consignorCode, consigneeCode, some false⟩ with
    | .value r => r.importSubmissionStatus ≠ .satisfiedArt401_4 ∧
        r.routeStatus ≠ .permittedArt401_2 ∧ r.routeStatus ≠ .permittedZeroRateArt401_6
    | _ => False := by
  cases dest <;> cases goods <;> rcases transit with _ | _ | _ <;>
    rcases consignorCode with _ | _ | _ <;> rcases consigneeCode with _ | _ | _ <;>
    exact ⟨by decide, by decide, by decide⟩

/-- **U13 (`Art. 402(13)`)**: the fixed-pipeline exception is never granted to a movement that starts in another
    Member State, whatever its destination, EMCS outcome or dates. -/
theorem art402_pipeline_exception_never_cross_border
    (dispatchDay draftDay : Option Day) (emcs : Art402EmcsValidation)
    (dest : Art402DestinationRouting) (acc : Option Bool) :
    match evalArt402EadSubmissionAndTransport
      ⟨some true, dispatchDay, draftDay, emcs, .otherMemberStateToRomania, dest, acc⟩ with
    | .value r => r.suspensionCoverageStatus = .rejectedPipelineExceptionRouteNotWhollyInRomaniaArt402_13 ∨
        r.suspensionCoverageStatus = .rejectedConsignorAndDestinationRouteInconsistent
    | _ => False := by
  cases dest <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **U14 (`Art. 415(5)`)**: no movement is certified compliant while its statutory guarantee is undetermined. -/
theorem art415_compliant_requires_determined_guarantee (f : Art415DutyPaidMovementFacts)
    (r : Art415DutyPaidMovementResult) (h : evalArt415DutyPaidMovementAndGuarantee f = .value r)
    (hc : r.movementComplianceStatus = .compliantArt415) :
    r.requiredGuarantee ≠ .undeterminedNeedsBasisOrCategory := by
  intro hg
  unfold evalArt415DutyPaidMovementAndGuarantee at h
  simp only at h
  by_cases hneg : (match f.referenceExciseBasisLei with | some b => decide (b < 0) | none => false) = true
  · rw [ite_eq_left hneg] at h
    cases h
  · rw [ite_eq_right hneg] at h
    injection h with h
    subst h
    simp only at hc hg
    simp [hg] at hc
    repeat' split at hc
    all_goals cases hc

/-- **U15 (`Art. 417(3)`, `HG 1/2016 pct. 139(6)`)**: an invalid or barred fiscal representative is never compliant. -/
theorem art417_invalid_representative_never_compliant
    (pre post : Option Bool) (bilateral : Option Bool) (delivery : Option Day) (ch : Art417LiableChannel)
    (hch : ch = .unauthorisedOrForeignRepresentative ∨ ch = .authorizedRoFiscalRepresentative (some false)) :
    match evalArt417InboundDistanceSale
      ⟨some true, .nonIndependentNonAuthorizedInRo, .byOrOnBehalfOfIndependentConsignor,
       ch, pre, post, bilateral, delivery⟩ with
    | .value r => r.complianceStatus ≠ .compliantArt417_4
    | _ => False := by
  rcases hch with rfl | rfl <;> rcases bilateral with _ | _ | _ <;>
    simp [evalArt417InboundDistanceSale, resolveArt417LiableParty]

/-- **U16 (`Art. 417(7)`)**: a refund denied for missing destination procedures stays denied for every payment
    and claim date, including dates outside the verified holiday table. -/
theorem art417_outbound_denial_independent_of_dates
    (records : Option Bool) (payDay claimDay : Option Day) (claimed : Option Rat)
    (hcl : (match claimed with | some x => decide (x < 0) | none => false) = false) :
    match evalArt417OutboundDistanceSaleRefund
      ⟨some true, some true, some true, some false, records, payDay, claimDay, none, claimed⟩ with
    | .value r => r.refundEligibilityStatus = .deniedMissingArt417_4OrRecords
    | _ => False := by
  unfold evalArt417OutboundDistanceSaleRefund
  simp only [hcl]
  rfl

/-- Kernel-checked concrete regressions across calendar deadlines and statutory branches. -/
theorem art401_417_checks :
    -- 1. Art. 401(3)/(5): 5 working days after 2026-06-05 (Friday) -> 2026-06-12 (Friday)
    (addWorkingDaysVerdict (ymd 2026 6 5) 5 = .value (ymd 2026 6 12)) ∧
    -- 2. Art. 402(2) / HG pct. 126(3): 7 working days before 2026-06-15 (Mon) -> 2026-06-04 (Thu)
    --    (skipping the weekends of 6-7 and 13-14 June)
    (subtractWorkingDaysVerdict (ymd 2026 6 15) 7 = .value (ymd 2026 6 4)) ∧
    -- 3. Art. 417(6): monthly statement for July 2026 -> 15 Aug 2026 (Saturday + Dormition) -> 17 Aug 2026 (Mon)
    (following15WorkingDayVerdict (ymd 2026 7 20) = .value (ymd 2026 8 17)) ∧
    -- 4. HG pct. 139(21): Q1 2026 destination payment on 2026-03-10 -> 25 Apr 2026 (Saturday) -> 27 Apr 2026 (Mon)
    (quarterly25WorkingDayVerdict (ymd 2026 3 10) = .value (ymd 2026 4 27)) ∧
    -- 5. Art. 417(2) / HG pct. 139(14): delivery on 2026-06-12 (Fri) -> next working day 2026-06-15 (Mon)
    (evalNextWorkingDayVerdict (ymd 2026 6 12 + 1) = .value (ymd 2026 6 15)) ∧
    -- 6. CPF Art. 219(1) + CPC Art. 181(1) pct. 3, (2): payment in 2026 -> anniversary 1 Jan 2032 (holiday) -> 5 Jan 2032 (Mon)
    (evalNextWorkingDayVerdict (art219PrescriptionAnniversaryDay (ymd 2026 3 10)) = .value (ymd 2032 1 5)) ∧
    (classifyArt417Claim (ymd 2026 3 10) (ymd 2032 1 5) = .eligibleLateWithinFiveYearPrescriptionPct139_21) ∧
    (classifyArt417Claim (ymd 2026 3 10) (ymd 2032 1 6) = .deniedPrescribedCpfArt219) ∧
    -- 7. Payment in 2028: the anniversary 1 Jan 2034 needs the holiday table after 2032, so no denial is certified
    (classifyArt417Claim (ymd 2028 3 10) (ymd 2033 12 31) = .eligibleLateWithinFiveYearPrescriptionPct139_21) ∧
    (classifyArt417Claim (ymd 2028 3 10) (ymd 2034 1 3) = .prescriptionEndNeedsHolidayCalendarCpfArt219) := by
  decide +kernel

theorem art401_417_missing_facts_checks :
    (match evalArt401SuspensiveRouteAndLifecycle
      ⟨.placeOfImport, .registeredConsignor, .anotherFiscalWarehouseArt401_2_a_1,
       .standardNotReleasedForConsumption, some true, none, some true, none, none⟩ with
    | .value r => r.missingFacts ==
        [.inputFact "f_import_consignee_excise_code_supplied" [],
         .inputFact "f_import_onward_dispatch_proof_supplied" []]
    | _ => false) = true ∧
    (match evalArt401DirectDeliveryEligibility
      ⟨.romaniaArt401_3, .romanianAuthorizedWarehousekeeper, none, some false, some true, some true, none⟩ with
    | .value r => r.directDeliveryStatus == .permittedInRomaniaArt401_3 &&
        r.missingFacts == [.inputFact "f_movement_end_date" []]
    | _ => false) = true ∧
    (match evalArt402EadSubmissionAndTransport
      ⟨some false, none, none, .validatedArcAssignedArt402_3_a, .romania,
       .romanianAuthorizedWarehousekeeper, none⟩ with
    | .value r => r.suspensionCoverageStatus == .coveredUnderDutySuspensionArcIssued &&
        r.missingFacts == [.inputFact "f_declared_dispatch_date" [], .inputFact "f_person_accompanying_goods" []]
    | _ => false) = true ∧
    (match evalArt415DutyPaidMovementAndGuarantee
      ⟨some true, .certifiedConsignee, some true, some true, .regularCertifiedConsignee,
       some 10000, some 24, none, some true, some true, none⟩ with
    | .value r => r.movementComplianceStatus == .compliantArt415 &&
        r.missingFacts == [.inputFact "f_customs_reduction_approved" [], .inputFact "f_movement_end_date" []]
    | _ => false) = true ∧
    (match evalArt417OutboundDistanceSaleRefund
      ⟨some true, some true, some true, some true, some true, some (ymd 2026 3 10), none, some 500, none⟩ with
    | .value r => r.refundEligibilityStatus == .eligiblePendingClaimDatePct139_21 &&
        r.missingFacts == [.inputFact "f_refund_claim_date" [], .inputFact "f_claimed_refund_lei" []]
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art401_417
