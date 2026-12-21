-- ABOUTME: Implements Fiscal Code Arts. 402^1, 403, 404, 405, 406, 408, 410, and 411 completing Title VIII Section 16 suspensive excise movements.
-- ABOUTME: Enforces export e-AD checks, energy movement splitting, receipt/export reports, EMCS outage fallback, alternative closure proofs, Art. 410 scope, and Art. 411 simplified customs imports.

import RoFiscal.Articles.Art401_417

namespace RoFiscal.Articles.Art402s1_411

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge
open RoFiscal.Articles.Art401_417

/-!
## 0. Pinned Statutory Leaves
The 36 active paragraphs of Arts. 402^1-406, 408-411 and the 7 paragraphs of Arts. 402 and 407 they rely on.
(Arts. 336, 395 and 401 are pinned in `titleVIII_cites`.)
-/

def art402s1_411_cites : List Cite := [
  { art := 40200, para :=  100, textSha := 0x92071f7d58d55c3c852420d8897d0ec74a74db27dc7611f9ab45f2ab83671dee } /- Art. 402(1) -/,
  { art := 40200, para :=  200, textSha := 0x8d7245507c5ce41a2d7178d0b06da49d7493ef9a3455b3f4bb717b25f4e4078f } /- Art. 402(2) -/,
  { art := 40200, para :=  300, textSha := 0x43a5dd4d260e58972b383865ab6052f82ede5fe9d8b74ecb58a21b4e703c6065 } /- Art. 402(3) -/,
  { art := 40200, para :=  900, textSha := 0x23ddd1cafcb1a9ad9a6c6c65e0c8435bca55b64e4fc141f79cd8b3e0eb86e557 } /- Art. 402(9) -/,
  { art := 40200, para := 1000, textSha := 0x7efa04d5796876ebbbd09b454e34a981932ace6529fd6366f95a84e129098078 } /- Art. 402(10) -/,
  { art := 40201, para :=  100, textSha := 0xfe35dba00cff1ed2b5067dfb867195d0894138c02ced5ba49dbc1a86b6abefc3 } /- Art. 402^1(1) -/,
  { art := 40201, para :=  200, textSha := 0x6b51c782c130332e9b5bfac03aad843941dfbd609e6fa4c7df38037950bb6cdd } /- Art. 402^1(2) -/,
  { art := 40201, para :=  300, textSha := 0x227ade5b179c36698113b00f603281d70582d6a50bee26829c2169e092e63835 } /- Art. 402^1(3) -/,
  { art := 40201, para :=  400, textSha := 0xf3c9618c8fde0937d3c7273b340fe166723c224ce248d41e22760e2a3959e79a } /- Art. 402^1(4) -/,
  { art := 40201, para :=  500, textSha := 0xf6734d15c6c77a33186a646b342ee24517e345ba8dbf34a9670569775d5c0145 } /- Art. 402^1(5) -/,
  { art := 40300, para :=  100, textSha := 0xe4537424e2214c47d2c77a26be3d6c92baa951af672bd4a283bd27b7c9c1d82f } /- Art. 403(1) -/,
  { art := 40300, para :=  200, textSha := 0x2768c22a1f6e2aa106429a0816d274615800719feff6b469af96b34faed74cbc } /- Art. 403(2) -/,
  { art := 40300, para :=  300, textSha := 0xcd590d9430c09af4303c3439d73175302644b1999f61c47410baf0347ca1370b } /- Art. 403(3) -/,
  { art := 40400, para :=  100, textSha := 0x80662b87f4c940f987c35b848363cf1d1c290dfffd57ccc2c31ee831da7b2a85 } /- Art. 404(1) -/,
  { art := 40400, para :=  200, textSha := 0xadec969a7fdd1a92cf9d0835f351d343a39130f34d1d0ede4f0589a3b1ab2cf0 } /- Art. 404(2) -/,
  { art := 40400, para :=  300, textSha := 0x54e996f83a8f8993e9b68179904bcc0ddbaf79db12a7a2c39b32aca3e73a0699 } /- Art. 404(3) -/,
  { art := 40400, para :=  400, textSha := 0xc2d232975d788b52c886b409a45f59332867ae0c931862e44d0c77b758d6e94b } /- Art. 404(4) -/,
  { art := 40400, para :=  500, textSha := 0x6a2ab2181958114020956b7889150cc9832930df79cfd575c15578bfafdbf721 } /- Art. 404(5) -/,
  { art := 40500, para :=  100, textSha := 0xd63d668683eaa8881fed843bb75e69b13c1c05f09760422e90128b889d769baf } /- Art. 405(1) -/,
  { art := 40500, para :=  200, textSha := 0x3a463d772ffed6945aa45f62f79d3db50d8d701d6f6b6d1662f98da95ebf30b9 } /- Art. 405(2) -/,
  { art := 40500, para :=  300, textSha := 0x4d8db7d3c6d06e41a3500bca478fbab7802bb80eed0bc9e9b17e0d19a2f27d70 } /- Art. 405(3) -/,
  { art := 40600, para :=  100, textSha := 0x48bd0fadef7183c9f8522fb49c5f3142870ddc05357ceb847ffb0000011e2e45 } /- Art. 406(1) -/,
  { art := 40600, para :=  200, textSha := 0x5b6736fe7aecc0ec3a704abc03f9a8ab043595792a2ebb4ab1e8787f7ab35360 } /- Art. 406(2) -/,
  { art := 40600, para :=  300, textSha := 0x2f21a4eee89d79c0515293935e3e695a4d2f2ad4da8d9737e1150e0aeba817cb } /- Art. 406(3) -/,
  { art := 40600, para :=  500, textSha := 0x4656f6aa4ece088d78a658ca388422a0f86bba9ba91c4f2e73856b149c49ef7d } /- Art. 406(5) -/,
  { art := 40600, para :=  600, textSha := 0x7c74c139189990e1912712a51cb26e97ee4fa90f97429b19139313580499534b } /- Art. 406(6) -/,
  { art := 40600, para :=  700, textSha := 0xb9473293c29ffc5656cab6bbb8105c3df0e497dfd6ae4ae83bcdf20594213eb5 } /- Art. 406(7) -/,
  { art := 40600, para :=  800, textSha := 0x9b0a5dd16dd11676815dbea33b486064d2db5fec9bdc1b6872cc7de76eb39dd5 } /- Art. 406(8) -/,
  { art := 40700, para :=  100, textSha := 0x358fe2df7831cd908b2c4ad28d9fc4a08dc873b3c0f77669f4e30296a5bdcb0f } /- Art. 407(1) -/,
  { art := 40700, para :=  400, textSha := 0xbb1bcb67167383bce62d486e3c79165d12895df27f9c336384cbf8cedeb80533 } /- Art. 407(4) -/,
  { art := 40800, para :=  100, textSha := 0xfdac024e7c232a7968120d0472c93175b45d7a171399372179c17c0cda00e340 } /- Art. 408(1) -/,
  { art := 40800, para :=  200, textSha := 0x7c90bf4801edbd9f78efdd1cad45a7d38eb45ddb45f882604859eddb26dca5e6 } /- Art. 408(2) -/,
  { art := 40800, para :=  300, textSha := 0x525149c5c551fba10754f4692905e88df86e78c82ab61731b7ffb6167b15c374 } /- Art. 408(3) -/,
  { art := 40800, para :=  400, textSha := 0x975ec53e27f0c811826299fdace9249552cb74b76cfefbb8e0c311af5d8855ec } /- Art. 408(4) -/,
  { art := 40800, para :=  500, textSha := 0xdf29e4409b59f8bdf152683ef42c54cc6748181e0bec349d899ef43b76f0b1ad } /- Art. 408(5) -/,
  { art := 40800, para :=  600, textSha := 0x0d05e933e6cde1f47571146f8b4cf6da200f8f45efa6de7d747ab933be5e28f1 } /- Art. 408(6) -/,
  { art := 40900, para :=  100, textSha := 0x3dceafb30619b59c7475efdc9f6e6101610198c80225f77e57646cea9a1ea7c8 } /- Art. 409(1) -/,
  { art := 40900, para :=  200, textSha := 0x83fdc7d1bd4d57e1426637d00b6e93470a2011dfde397603a408ad68635ffaaf } /- Art. 409(2) -/,
  { art := 41000, para :=  100, textSha := 0x70e2e2684e5ee83e724518e79a709e1f17a37b5ccbcb43879c22768854e545ae } /- Art. 410(1) -/,
  { art := 41000, para :=  200, textSha := 0x0c9b2fb6e7e9d4c3c3d9823a9db47af0deb0b181eb8d6e177d7c24cde0c9bdfa } /- Art. 410(2) -/,
  { art := 41000, para :=  300, textSha := 0x5ecb6e6076937db3a70341571183092ec783cb667101e7f9253dd2b1d5b206ab } /- Art. 410(3) -/,
  { art := 41100, para :=  100, textSha := 0xb83127079493b3a513ee35cdc3c5dfbb8fa91c7617fc4e75c5392d298d710681 } /- Art. 411(1) -/,
  { art := 41100, para :=  200, textSha := 0x3dd8b9c5f39df0ca1b15b3deaa877e27a34f2472f47fa9097a8822eb84f8dad1 } /- Art. 411(2) -/
]

private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- Every pinned paragraph is in force and matches the 2026-12-10 corpus digest, with no repeated key. -/
theorem art402s1_411_cites_fresh :
    art402s1_411_cites.length = 43 ∧
    art402s1_411_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true ∧
    uniqueCiteKeys (art402s1_411_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- A changed digest fails the freshness check. -/
theorem art402s1_411_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 40400, para := 100, textSha := 99999 } = false := by
  decide +kernel

/-!
## 1. Article 402^1 — Processing the e-AD for Exported Excisable Goods
Covers `Art. 402^1(1)-(5)` + `HG 1/2016 pct. 126^1`.
-/

inductive Art402_1ExportRoute where
  | euExitArt401_2_a_3
  | exitOfficeExternalTransitArt401_2_a_5
  | nonExportRoute
  | unknown
  deriving Repr, DecidableEq

inductive Art402_1DataMatchStatus where
  | matchesExportDeclarationPreRelease
  | discrepancyDetected
  | notYetVerified
  | unknown
  deriving Repr, DecidableEq

inductive Art402_1AbandonmentStatus where
  | goodsStillLeavingEu
  | goodsNoLongerLeavingEu (movementStage : Art402MovementStage)
  | unknown
  deriving Repr, DecidableEq

structure Art402_1ExportEadFacts where
  exportRoute : Art402_1ExportRoute
  exportMsOtherThanRomania : Option Bool
  declarantProvidedArc : Option Bool
  dataVerificationOutcome : Art402_1DataMatchStatus
  abandonmentState : Art402_1AbandonmentStatus
  deriving Repr, DecidableEq

inductive Art402_1ExportProcessingStatus where
  | clearedForCustomsExportReleaseArt402_1_3
  | blockedMissingDeclarantArcArt402_1_2
  | blockedDiscrepancyNotifyDispatchMsArt402_1_4
  | pendingPreReleaseVerificationArt402_1_3
  | abandonedExportMustCancelEadArt402_9
  | abandonedExportMustRedirectArt402_10
  | abandonedExportAfterMovementCompletedArt401_8
  | notApplicableNonExportRoute
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art402_1ForwardingStatus where
  | forwardEadToOtherExportMsArt402_1_1
  | domesticExportInRomaniaNoCrossBorderRelay
  | notApplicableNonExportRoute
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art402_1AbandonmentNoticeDuty where
  | immediateEmcsNoticeExportMsToDispatchMsToConsignorArt402_1_5
  | notTriggered
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art402_1ExportEadResult where
  exportProcessingStatus : Art402_1ExportProcessingStatus
  authorityForwardingStatus : Art402_1ForwardingStatus
  abandonmentNotificationDuty : Art402_1AbandonmentNoticeDuty
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveArt402_1Forwarding (otherMs : Option Bool) : Art402_1ForwardingStatus :=
  match otherMs with
  | some true => .forwardEadToOtherExportMsArt402_1_1
  | some false => .domesticExportInRomaniaNoCrossBorderRelay
  | none => .undeterminedNeedsEvidence

private def art402_1MissingFacts (f : Art402_1ExportEadFacts) (res : Art402_1ExportEadResult) :
    List FactKey :=
  if f.exportRoute == .unknown then
    [.inputFact "f_export_route" []]
  else
    (if res.abandonmentNotificationDuty == .undeterminedNeedsEvidence &&
        f.abandonmentState == .unknown then
      [.inputFact "f_abandonment_state" []]
    else []) ++
    (if res.exportProcessingStatus == .needsEvidence then
      match f.abandonmentState with
      | .goodsNoLongerLeavingEu .unknown =>
          [.inputFact "f_abandonment_state_goods_no_longer_leaving_eu_movement_stage" []]
      | .goodsNoLongerLeavingEu _ => []
      | _ =>
          (if f.declarantProvidedArc.isNone then [.inputFact "f_declarant_provided_arc" []] else []) ++
          (if f.dataVerificationOutcome == .unknown then
            [.inputFact "f_data_verification_outcome" []] else [])
    else []) ++
    (if res.authorityForwardingStatus == .undeterminedNeedsEvidence &&
        f.exportMsOtherThanRomania.isNone then
      [.inputFact "f_export_ms_other_than_romania" []]
    else [])

/-- `Art. 402^1(1)-(5)` & `HG 1/2016 pct. 126^1`: Evaluates export e-AD forwarding to another
    export Member State, declarant ARC submission, pre-release data consistency checking and
    discrepancy notification, and abandoned-export non-exit notifications triggering Art. 402(9)
    cancellation or Art. 402(10) destination change. A movement under `Art. 401(2)(a)(3)` completes only
    when the goods leave the EU (`Art. 401(8)(2)`), so "completed" contradicts "no longer leaving". -/
def evalArt402s1ExportEadProcessing (f : Art402_1ExportEadFacts) : Verdict Art402_1ExportEadResult :=
  let vRes : Verdict Art402_1ExportEadResult :=
    match f.exportRoute with
    | .nonExportRoute =>
        .value ⟨.notApplicableNonExportRoute, .notApplicableNonExportRoute, .notTriggered, []⟩
    | .unknown =>
        .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
    | .euExitArt401_2_a_3 | .exitOfficeExternalTransitArt401_2_a_5 =>
        let fwd := resolveArt402_1Forwarding f.exportMsOtherThanRomania
        match f.abandonmentState with
        | .goodsNoLongerLeavingEu stage =>
            if f.exportRoute == .euExitArt401_2_a_3 && stage == .completedArt401_8 then
              .blocked (.conflict 402105 402105)
            else
              let proc := match stage with
                | .notYetBegunArt401_7 => .abandonedExportMustCancelEadArt402_9
                | .inProgress => .abandonedExportMustRedirectArt402_10
                | .completedArt401_8 => .abandonedExportAfterMovementCompletedArt401_8
                | .unknown => .needsEvidence
              .value ⟨proc, fwd, .immediateEmcsNoticeExportMsToDispatchMsToConsignorArt402_1_5, []⟩
        | .unknown =>
            if f.declarantProvidedArc == some false then
              .value ⟨.blockedMissingDeclarantArcArt402_1_2, fwd, .undeterminedNeedsEvidence, []⟩
            else if f.dataVerificationOutcome == .discrepancyDetected then
              .value ⟨.blockedDiscrepancyNotifyDispatchMsArt402_1_4, fwd, .undeterminedNeedsEvidence, []⟩
            else
              .value ⟨.needsEvidence, fwd, .undeterminedNeedsEvidence, []⟩
        | .goodsStillLeavingEu =>
            if f.declarantProvidedArc == some false then
              .value ⟨.blockedMissingDeclarantArcArt402_1_2, fwd, .notTriggered, []⟩
            else if f.dataVerificationOutcome == .discrepancyDetected then
              .value ⟨.blockedDiscrepancyNotifyDispatchMsArt402_1_4, fwd, .notTriggered, []⟩
            else if f.dataVerificationOutcome == .notYetVerified then
              .value ⟨.pendingPreReleaseVerificationArt402_1_3, fwd, .notTriggered, []⟩
            else if f.declarantProvidedArc == none || f.dataVerificationOutcome == .unknown ||
                    f.exportMsOtherThanRomania == none then
              .value ⟨.needsEvidence, fwd, .notTriggered, []⟩
            else
              .value ⟨.clearedForCustomsExportReleaseArt402_1_3, fwd, .notTriggered, []⟩
  Core.Verdict.bind vRes fun res => .value { res with missingFacts := art402_1MissingFacts f res }

/-!
## 2. Article 403 — Splitting an Energy-Product Duty-Suspension Movement
Covers `Art. 403(1)-(3)` + `HG 1/2016 pct. 127(1)-(2)`.
-/

inductive Art403SplittingTerritory where
  | romaniaDomesticDispatch (customsPermissionAndAvrOrderMet : Option Bool)
  | romaniaInboundFromOtherMsPct127_2
      (dispatchMsPermitsSplitting : Option Bool)
      (roConsigneesMeetAvrOrder : Option Bool)
  | otherMemberStateArt403_3
      (hostMsPermitsSplitting : Option Bool)
      (hostMsAuthorityNotifiedOfLocation : Option Bool)
  | outsideEu
  | unknown
  deriving Repr, DecidableEq

structure Art403SplittingFacts where
  isEnergyProduct : Option Bool
  splittingTerritory : Art403SplittingTerritory
  splitMovementCount : Option Nat
  originalTotalQuantity : Option Rat
  resultingSplitTotalQuantity : Option Rat
  deriving Repr, DecidableEq

inductive Art403SplittingStatus where
  | permittedInRomaniaArt403_1_2
  | permittedInboundInRomaniaPct127_2
  | permittedInOtherMsArt403_3
  | rejectedNotEnergyProduct
  | rejectedFewerThanTwoMovements
  | rejectedTotalQuantityChangedArt403_2_3
  | rejectedOutsideEu
  | rejectedDispatchOrHostMsForbidsSplitting
  | rejectedHostAuthorityNotNotifiedArt403_3_3
  | rejectedMissingCustomsPermissionOrAvrOrder
  | needsEvidence
  deriving Repr, DecidableEq

structure Art403SplittingResult where
  splittingStatus : Art403SplittingStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art403SplittingMissingFacts (f : Art403SplittingFacts) (status : Art403SplittingStatus) :
    List FactKey :=
  if status != .needsEvidence then []
  else
    (if f.isEnergyProduct.isNone then [.inputFact "f_is_energy_product" []] else []) ++
    (if f.splitMovementCount.isNone then [.inputFact "f_split_movement_count" []] else []) ++
    (if f.originalTotalQuantity.isNone then [.inputFact "f_original_total_quantity" []] else []) ++
    (if f.resultingSplitTotalQuantity.isNone then [.inputFact "f_resulting_split_total_quantity" []] else []) ++
    (match f.splittingTerritory with
    | .unknown => [.inputFact "f_splitting_territory" []]
    | .romaniaDomesticDispatch none =>
        [.inputFact "f_splitting_territory_romania_domestic_dispatch_customs_permission_and_avr_order_met" []]
    | .romaniaInboundFromOtherMsPct127_2 dispPerm avrOk =>
        (if dispPerm.isNone then
          [.inputFact "f_splitting_territory_romania_inbound_from_other_ms_pct127_2_dispatch_ms_permits_splitting" []]
        else []) ++
        (if avrOk.isNone then
          [.inputFact "f_splitting_territory_romania_inbound_from_other_ms_pct127_2_ro_consignees_meet_avr_order" []]
        else [])
    | .otherMemberStateArt403_3 hostPerm hostNotif =>
        (if hostPerm.isNone then
          [.inputFact "f_splitting_territory_other_member_state_art403_3_host_ms_permits_splitting" []]
        else []) ++
        (if hostNotif.isNone then
          [.inputFact "f_splitting_territory_other_member_state_art403_3_host_ms_authority_notified_of_location" []]
        else [])
    | _ => [])

/-- `Art. 403(1)-(3)` & `HG 1/2016 pct. 127(1)-(2)`: Evaluates splitting of a duty-suspension
    energy-product movement into two or more movements in Romania (domestic or inbound from another
    Member State) or in another EU Member State, enforcing exact total-quantity preservation.
    A movement carries a strictly positive quantity, so zero and negative totals are contradictory. -/
def evalArt403EnergyMovementSplitting (f : Art403SplittingFacts) : Verdict Art403SplittingResult :=
  let emptyOrig : Bool := match f.originalTotalQuantity with | some x => decide (x ≤ 0) | none => false
  let emptyRes : Bool := match f.resultingSplitTotalQuantity with | some x => decide (x ≤ 0) | none => false
  if emptyOrig || emptyRes then
    .blocked (.conflict 40300 40300)
  else
    let status : Art403SplittingStatus :=
      if f.isEnergyProduct == some false then
        .rejectedNotEnergyProduct
      else if (match f.splitMovementCount with | some c => decide (c < 2) | none => false) then
        .rejectedFewerThanTwoMovements
      else if (match f.originalTotalQuantity, f.resultingSplitTotalQuantity with
               | some o, some r => decide (o ≠ r)
               | _, _ => false) then
        .rejectedTotalQuantityChangedArt403_2_3
      else
        let qtyAndBasicsReady : Bool :=
          f.isEnergyProduct == some true &&
          f.splitMovementCount != none &&
          f.originalTotalQuantity != none &&
          f.resultingSplitTotalQuantity != none
        match f.splittingTerritory with
        | .outsideEu => .rejectedOutsideEu
        | .unknown => .needsEvidence
        | .romaniaDomesticDispatch permOk =>
            if permOk == some false then .rejectedMissingCustomsPermissionOrAvrOrder
            else if permOk == none || !qtyAndBasicsReady then .needsEvidence
            else .permittedInRomaniaArt403_1_2
        | .romaniaInboundFromOtherMsPct127_2 dispPerm avrOk =>
            if dispPerm == some false then .rejectedDispatchOrHostMsForbidsSplitting
            else if avrOk == some false then .rejectedMissingCustomsPermissionOrAvrOrder
            else if dispPerm == none || avrOk == none || !qtyAndBasicsReady then .needsEvidence
            else .permittedInboundInRomaniaPct127_2
        | .otherMemberStateArt403_3 hostPerm hostNotif =>
            if hostPerm == some false then .rejectedDispatchOrHostMsForbidsSplitting
            else if hostNotif == some false then .rejectedHostAuthorityNotNotifiedArt403_3_3
            else if hostPerm == none || hostNotif == none || !qtyAndBasicsReady then .needsEvidence
            else .permittedInOtherMsArt403_3
    .value ⟨status, art403SplittingMissingFacts f status⟩

/-!
## 3. Article 404(1), (3), (4), (5) — Receipt Report & Confirmation
Covers `Art. 404(1), (3)-(5)` + `HG 1/2016 pct. 128(2)-(3)` + `CPF Art. 75`.
(`Art. 404(2)` delegates how Art. 395(1) recipients confirm arrival and report to an AVR presidential order.)
-/

inductive Art404DestinationKind where
  | fiscalWarehouseArt401_2_a_1
  | registeredConsigneeArt401_2_a_2
  | art395ExemptRecipientArt401_2_a_4
  | directDeliveryInRomaniaArt401_3
  | exportOrExternalTransitRoute
  | unknown
  deriving Repr, DecidableEq

inductive Art404ConsignorLocation where
  | romania
  | otherMemberState
  | unknown
  deriving Repr, DecidableEq

inductive Art404EmcsValidation where
  | dataCorrectRegisteredArt404_3_1
  | dataIncorrectNotifyConsigneeArt404_3_2
  | notYetSubmitted
  | unknown
  deriving Repr, DecidableEq

structure Art404ReceiptFacts where
  destinationKind : Art404DestinationKind
  consignorLocation : Art404ConsignorLocation
  arrivalConfirmedArt404_1_a : Option Bool
  goodsRetainedForCheckArt404_1_b : Option Bool
  movementEndDate : Option Day
  receiptReportSubmissionDate : Option Day
  lateSubmissionJustifiedToAuthority : Option Bool
  emcsValidationOutcome : Art404EmcsValidation
  evaluationDate : Option Day
  deriving Repr, DecidableEq

inductive Art404ReceiptComplianceStatus where
  | compliantTimelyArt404_1
  | compliantLateDulyJustifiedArt404_1_c
  | nonCompliantMissingArrivalOrRetentionArt404_1_a_b
  | nonCompliantLateWithoutJustificationArt404_1_c
  | nonCompliantReportRejectedDataIncorrectArt404_3_2
  | nonCompliantReportNotSubmittedArt404_1_c
  | pendingReportWithinDeadlineArt404_1_c
  | pendingLateReportDulyJustifiedArt404_1_c
  | nonCompliantSubmissionBeforeMovementEnd
  | inconsistentDomesticDispatchArt336_8_or_401_2_a_4
  | recipientModalitiesPerAvrOrderArt404_2
  | notApplicableExportUseArt405
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art404ConfirmationForwardingPath where
  | forwardedViaOtherMsFiscalAuthorityArt404_4
  | confirmedDomesticallyPerAvrOrderArt404_5
  | art395RecipientProcedurePerAvrOrderArt404_2
  | notForwardedUnregisteredOrInapplicable
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art404ReceiptResult where
  receiptComplianceStatus : Art404ReceiptComplianceStatus
  confirmationForwardingPath : Art404ConfirmationForwardingPath
  receiptReportDeadline : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveArt404Forwarding (loc : Art404ConsignorLocation) : Art404ConfirmationForwardingPath :=
  match loc with
  | .otherMemberState => .forwardedViaOtherMsFiscalAuthorityArt404_4
  | .romania => .confirmedDomesticallyPerAvrOrderArt404_5
  | .unknown => .undeterminedNeedsEvidence

private def precedes (a b : Option Day) : Bool :=
  match a, b with
  | some x, some y => decide (x < y)
  | _, _ => false

/-- Dates and report status that cannot hold together: an evaluation before the movement ended or before the
    report it describes was filed, or a filing date for a report that has not been submitted. -/
private def art404FactsContradict (f : Art404ReceiptFacts) : Bool :=
  precedes f.evaluationDate f.movementEndDate ||
  precedes f.evaluationDate f.receiptReportSubmissionDate ||
  (f.emcsValidationOutcome == .notYetSubmitted && f.receiptReportSubmissionDate != none)

private def art404ReceiptMissingFacts (f : Art404ReceiptFacts)
    (status : Art404ReceiptComplianceStatus) (due : Option Day) : List FactKey :=
  if status != .needsEvidence then []
  else if f.destinationKind == .unknown then [.inputFact "f_destination_kind" []]
  else if f.consignorLocation == .unknown &&
      (f.destinationKind == .registeredConsigneeArt401_2_a_2 ||
       f.destinationKind == .art395ExemptRecipientArt401_2_a_4) then
    [.inputFact "f_consignor_location" []]
  else
    let reference :=
      if f.emcsValidationOutcome == .notYetSubmitted then f.evaluationDate
      else f.receiptReportSubmissionDate
    (if f.consignorLocation == .unknown then [.inputFact "f_consignor_location" []] else []) ++
    (if f.movementEndDate.isNone then [.inputFact "f_movement_end_date" []] else []) ++
    (if f.emcsValidationOutcome == .unknown then [.inputFact "f_emcs_validation_outcome" []] else []) ++
    (if f.emcsValidationOutcome == .notYetSubmitted then
      if f.evaluationDate.isNone then [.inputFact "f_evaluation_date" []] else []
    else
      (if f.arrivalConfirmedArt404_1_a.isNone then [.inputFact "f_arrival_confirmed_art404_1_a" []] else []) ++
      (if f.goodsRetainedForCheckArt404_1_b.isNone then
        [.inputFact "f_goods_retained_for_check_art404_1_b" []] else []) ++
      (if f.emcsValidationOutcome != .unknown && f.receiptReportSubmissionDate.isNone then
        [.inputFact "f_receipt_report_submission_date" []] else [])) ++
    (if f.movementEndDate.isSome && precedes due reference &&
        f.lateSubmissionJustifiedToAuthority.isNone then
      [.inputFact "f_late_submission_justified_to_authority" []]
    else [])

/-- Status once the route is settled; `due` is the fifth working day after the movement ended. -/
private def resolveArt404Receipt (f : Art404ReceiptFacts) (due : Option Day) : Art404ReceiptResult :=
  let notForwarded (st : Art404ReceiptComplianceStatus) : Art404ReceiptResult :=
    ⟨st, .notForwardedUnregisteredOrInapplicable, due, []⟩
  let needsEvidence : Art404ReceiptResult :=
    ⟨.needsEvidence, .undeterminedNeedsEvidence, due, art404ReceiptMissingFacts f .needsEvidence due⟩
  if precedes f.receiptReportSubmissionDate f.movementEndDate then
    notForwarded .nonCompliantSubmissionBeforeMovementEnd
  else if f.destinationKind == .art395ExemptRecipientArt401_2_a_4 then
    ⟨.recipientModalitiesPerAvrOrderArt404_2, .art395RecipientProcedurePerAvrOrderArt404_2, due, []⟩
  else if f.arrivalConfirmedArt404_1_a == some false || f.goodsRetainedForCheckArt404_1_b == some false then
    notForwarded .nonCompliantMissingArrivalOrRetentionArt404_1_a_b
  else
    match f.emcsValidationOutcome with
    | .dataIncorrectNotifyConsigneeArt404_3_2 =>
        notForwarded .nonCompliantReportRejectedDataIncorrectArt404_3_2
    | .notYetSubmitted =>
        if due == none || f.evaluationDate == none then needsEvidence
        else if !precedes due f.evaluationDate then notForwarded .pendingReportWithinDeadlineArt404_1_c
        else match f.lateSubmissionJustifiedToAuthority with
          | some true => notForwarded .pendingLateReportDulyJustifiedArt404_1_c
          | some false => notForwarded .nonCompliantReportNotSubmittedArt404_1_c
          | none => needsEvidence
    | .dataCorrectRegisteredArt404_3_1 | .unknown =>
        let late := precedes due f.receiptReportSubmissionDate
        if late && f.lateSubmissionJustifiedToAuthority == some false then
          notForwarded .nonCompliantLateWithoutJustificationArt404_1_c
        else if f.emcsValidationOutcome == .unknown || due == none || f.receiptReportSubmissionDate == none ||
                f.arrivalConfirmedArt404_1_a == none || f.goodsRetainedForCheckArt404_1_b == none ||
                f.consignorLocation == .unknown ||
                (late && f.lateSubmissionJustifiedToAuthority == none) then
          needsEvidence
        else
          ⟨if late then .compliantLateDulyJustifiedArt404_1_c else .compliantTimelyArt404_1,
            resolveArt404Forwarding f.consignorLocation, due, []⟩

/-- `Art. 404(1), (3), (4), (5)` & `HG 1/2016 pct. 128(2)-(3)`: Evaluates consignee arrival
    confirmation, retention for verification, the 5-working-day EMCS receipt-report deadline and
    duly-justified late exception, Art. 404(3) electronic registration/rejection, and Art. 404(4)-(5)
    confirmation forwarding paths. A report still outstanding is non-compliant only when `evaluationDate`
    falls after the deadline. `Art. 395(1)` recipients follow the order named in `Art. 404(2)`. -/
def evalArt404ReceiptReportAndConfirmation (f : Art404ReceiptFacts) : Verdict Art404ReceiptResult :=
  match f.destinationKind with
  | .exportOrExternalTransitRoute =>
      .value ⟨.notApplicableExportUseArt405, .notForwardedUnregisteredOrInapplicable, none, []⟩
  | .unknown =>
      .value ⟨.needsEvidence, .undeterminedNeedsEvidence, none,
        art404ReceiptMissingFacts f .needsEvidence none⟩
  | .fiscalWarehouseArt401_2_a_1 | .registeredConsigneeArt401_2_a_2
  | .art395ExemptRecipientArt401_2_a_4 | .directDeliveryInRomaniaArt401_3 =>
      let requiresOtherMsDispatch :=
        f.destinationKind == .registeredConsigneeArt401_2_a_2 ||
        f.destinationKind == .art395ExemptRecipientArt401_2_a_4
      if requiresOtherMsDispatch && f.consignorLocation == .romania then
        .value ⟨.inconsistentDomesticDispatchArt336_8_or_401_2_a_4,
          .notForwardedUnregisteredOrInapplicable, none, []⟩
      else if requiresOtherMsDispatch && f.consignorLocation == .unknown then
        .value ⟨.needsEvidence, .undeterminedNeedsEvidence, none,
          art404ReceiptMissingFacts f .needsEvidence none⟩
      else if art404FactsContradict f then
        .blocked (.conflict 40401 40401)
      else
        match f.movementEndDate with
        | none => .value (resolveArt404Receipt f none)
        | some endDay =>
            Core.Verdict.bind (addWorkingDaysVerdict endDay 5) fun due => .value (resolveArt404Receipt f (some due))

/-!
## 4. Article 405 — Formalities at Completion of Movement of Exported Goods
Covers `Art. 405(1)-(3)` + `HG 1/2016 pct. 129`.
-/

inductive Art405ExportRoute where
  | euExitArt401_2_a_3_or_2_b
  | exitOfficeExternalTransitArt401_2_a_5
  | nonExportRoute
  | unknown
  deriving Repr, DecidableEq

inductive Art405ExitInfoSource where
  | exitCustomsOfficeArt329Reg2015_2447
  | exitFormalitiesOfficeArt335_1_2
  | exitCustomsOfficeExternalTransitArt329_5
  | noneReceived
  | unknown
  deriving Repr, DecidableEq

structure Art405ExportReportFacts where
  exportRoute : Art405ExportRoute
  coveredByEadWithArcPct129_2 : Option Bool
  exitInfoSource : Art405ExitInfoSource
  electronicDataCompletenessVerifiedArt405_3 : Option Bool
  dispatchMsDiffersFromExportMs : Option Bool
  deriving Repr, DecidableEq

inductive Art405ExportReportStatus where
  | exportReportIssuedProofOfClosureArt405_1
  | exportReportIssuedExternalTransitArt405_2
  | blockedMissingEadOrArcPct129_2
  | blockedNoExitCustomsInfoReceived
  | blockedExitInfoSourceMismatchedForRoute
  | blockedDataCompletenessFailedArt405_3
  | notApplicableNonExportRoute
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art405TransmissionPath where
  | exportMsToDispatchMsToConsignorArt405_3
  | sameMsAuthorityDirectlyToConsignorArt405_3
  | notTransmittedReportNotIssued
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art405ExportReportResult where
  exportReportStatus : Art405ExportReportStatus
  transmissionPath : Art405TransmissionPath
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def resolveArt405Transmission (diffMs : Option Bool) : Art405TransmissionPath :=
  match diffMs with
  | some true => .exportMsToDispatchMsToConsignorArt405_3
  | some false => .sameMsAuthorityDirectlyToConsignorArt405_3
  | none => .undeterminedNeedsEvidence

private def art405ExportReportMissingFacts (f : Art405ExportReportFacts)
    (status : Art405ExportReportStatus) : List FactKey :=
  if f.exportRoute == .unknown then [.inputFact "f_export_route" []]
  else if status == .needsEvidence then
    (if f.coveredByEadWithArcPct129_2.isNone then [.inputFact "f_covered_by_ead_with_arc_pct129_2" []] else []) ++
    (if f.exitInfoSource == .unknown then [.inputFact "f_exit_info_source" []] else []) ++
    (if f.electronicDataCompletenessVerifiedArt405_3.isNone then
      [.inputFact "f_electronic_data_completeness_verified_art405_3" []] else []) ++
    (if f.dispatchMsDiffersFromExportMs.isNone then
      [.inputFact "f_dispatch_ms_differs_from_export_ms" []] else [])
  else []

/-- `Art. 405(1)-(3)` & `HG 1/2016 pct. 129`: Evaluates computerized export-report issuance for
    EU exit (`405(1)`) vs exit-office external transit (`405(2)`), enforces route-to-exit-source
    matching and Art. 405(3) electronic data-completeness verification, and determines report
    transmission between export/dispatch Member State authorities and the consignor. -/
def evalArt405ExportReportFormalities (f : Art405ExportReportFacts) : Verdict Art405ExportReportResult :=
  let res : Art405ExportReportResult :=
    match f.exportRoute with
    | .nonExportRoute =>
        ⟨.notApplicableNonExportRoute, .notTransmittedReportNotIssued, []⟩
    | .unknown =>
        ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
    | .euExitArt401_2_a_3_or_2_b =>
        if f.coveredByEadWithArcPct129_2 == some false then
          ⟨.blockedMissingEadOrArcPct129_2, .notTransmittedReportNotIssued, []⟩
        else if f.exitInfoSource == .noneReceived then
          ⟨.blockedNoExitCustomsInfoReceived, .notTransmittedReportNotIssued, []⟩
        else if f.exitInfoSource == .exitCustomsOfficeExternalTransitArt329_5 then
          ⟨.blockedExitInfoSourceMismatchedForRoute, .notTransmittedReportNotIssued, []⟩
        else if f.electronicDataCompletenessVerifiedArt405_3 == some false then
          ⟨.blockedDataCompletenessFailedArt405_3, .notTransmittedReportNotIssued, []⟩
        else if f.coveredByEadWithArcPct129_2 == none || f.exitInfoSource == .unknown ||
                f.electronicDataCompletenessVerifiedArt405_3 == none || f.dispatchMsDiffersFromExportMs == none then
          ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
        else
          ⟨.exportReportIssuedProofOfClosureArt405_1,
            resolveArt405Transmission f.dispatchMsDiffersFromExportMs, []⟩
    | .exitOfficeExternalTransitArt401_2_a_5 =>
        if f.coveredByEadWithArcPct129_2 == some false then
          ⟨.blockedMissingEadOrArcPct129_2, .notTransmittedReportNotIssued, []⟩
        else if f.exitInfoSource == .noneReceived then
          ⟨.blockedNoExitCustomsInfoReceived, .notTransmittedReportNotIssued, []⟩
        else if f.exitInfoSource == .exitCustomsOfficeArt329Reg2015_2447 ||
                f.exitInfoSource == .exitFormalitiesOfficeArt335_1_2 then
          ⟨.blockedExitInfoSourceMismatchedForRoute, .notTransmittedReportNotIssued, []⟩
        else if f.electronicDataCompletenessVerifiedArt405_3 == some false then
          ⟨.blockedDataCompletenessFailedArt405_3, .notTransmittedReportNotIssued, []⟩
        else if f.coveredByEadWithArcPct129_2 == none || f.exitInfoSource == .unknown ||
                f.electronicDataCompletenessVerifiedArt405_3 == none || f.dispatchMsDiffersFromExportMs == none then
          ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
        else
          ⟨.exportReportIssuedExternalTransitArt405_2,
            resolveArt405Transmission f.dispatchMsDiffersFromExportMs, []⟩
  .value { res with missingFacts := art405ExportReportMissingFacts f res.exportReportStatus }

/-!
## 5. Article 406(1)-(3), (5)-(8) — EMCS Unavailability at Dispatch Fallback Procedures
Covers `Art. 406(1)-(3), (5)-(8)` + `HG 1/2016 pct. 130(1)-(2)`. (`Art. 406(4)` repealed.)
-/

inductive Art406OutageScenario where
  | initialDispatchNonExportArt406_1
      (fallbackAnnex34SameData : Option Bool)
      (priorNoticeCentralCustomsWithTerritorialRefPct130 : Option Bool)
  | initialDispatchExportArt406_7_8
      (fallbackAnnex34SameData : Option Bool)
      (priorNoticeCentralCustomsWithTerritorialRefPct130 : Option Bool)
      (fallbackCopyGivenToDeclarantArt406_7 : Option Bool)
      (declarantSubmittedMatchingFallbackOrIdArt406_8 : Option Bool)
  | changeDestinationOrSplitDuringOutageArt406_6
      (alternativeMeansUsed : Option Bool)
      (priorNoticeToDispatchAuthority : Option Bool)
  deriving Repr, DecidableEq

structure Art406DispatchOutageFacts where
  emcsUnavailableAtDispatch : Option Bool
  scenario : Art406OutageScenario
  emcsRestored : Option Bool
  postRecoveryDraftSubmittedArt406_2 : Option Bool
  postRecoveryEadValidatedArt406_3 : Option Bool
  fallbackCopyKeptInRecordsArt406_5 : Option Bool
  deriving Repr, DecidableEq

inductive Art406DispatchAuthorizationStatus where
  | fallbackDispatchPermittedAnnex34Art406_1
  | fallbackExportDispatchPermittedArt406_1_7_8
  | fallbackChangeOrSplitPermittedArt406_6
  | notApplicableEmcsAvailableUseArt402
  | blockedMissingFallbackAnnex34OrPriorNoticeArt406_1
  | fallbackDispatchMayStartExportDeclarantDutiesUnmetArt406_7_8
  | blockedMissingAlternativeMeansOrPriorNoticeArt406_6
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art406RecoveryAndReplacementStatus where
  | eadReplacedFallbackActiveUnderArts402To405Art406_3
  | mustSubmitDraftImmediatelyUponRecoveryArt406_2
  | draftSubmittedAwaitingArt402_3Validation
  | outageOngoingFallbackRemainsActive
  | notApplicable
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

inductive Art406RecordKeepingStatus where
  | compliantCopyKeptInRecordsArt406_5
  | nonCompliantMustKeepFallbackCopyArt406_5
  | notApplicable
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art406DispatchOutageResult where
  dispatchAuthorizationStatus : Art406DispatchAuthorizationStatus
  recoveryAndReplacementStatus : Art406RecoveryAndReplacementStatus
  recordKeepingStatus : Art406RecordKeepingStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- Recovery facts that cannot hold together: a validated e-AD that was never submitted, or a post-recovery
    submission or validation while EMCS is still down. -/
private def art406RecoveryContradicts (restored draftSub eadVal : Option Bool) : Bool :=
  (draftSub == some false && eadVal == some true) ||
  (restored == some false && (draftSub == some true || eadVal == some true))

private def resolveArt406Recovery (restored draftSub eadVal : Option Bool) :
    Art406RecoveryAndReplacementStatus :=
  match restored with
  | some false => .outageOngoingFallbackRemainsActive
  | none => .undeterminedNeedsEvidence
  | some true =>
      match draftSub, eadVal with
      | some false, _ => .mustSubmitDraftImmediatelyUponRecoveryArt406_2
      | some true, some true => .eadReplacedFallbackActiveUnderArts402To405Art406_3
      | some true, some false => .draftSubmittedAwaitingArt402_3Validation
      | some true, none => .undeterminedNeedsEvidence
      | none, _ => .undeterminedNeedsEvidence

private def resolveArt406RecordKeeping (kept : Option Bool) : Art406RecordKeepingStatus :=
  match kept with
  | some true => .compliantCopyKeptInRecordsArt406_5
  | some false => .nonCompliantMustKeepFallbackCopyArt406_5
  | none => .undeterminedNeedsEvidence

private def art406DispatchMissingFacts (f : Art406DispatchOutageFacts)
    (res : Art406DispatchOutageResult) : List FactKey :=
  let coreReady : Bool :=
    f.emcsUnavailableAtDispatch == some true &&
    match f.scenario with
    | .initialDispatchNonExportArt406_1 sameData priorNot =>
        sameData == some true && priorNot == some true
    | .initialDispatchExportArt406_7_8 sameData priorNot _ _ =>
        sameData == some true && priorNot == some true
    | .changeDestinationOrSplitDuringOutageArt406_6 altMeans priorNot =>
        altMeans == some true && priorNot == some true
  let dispatchMissing : List FactKey :=
    if res.dispatchAuthorizationStatus == .needsEvidence then
      (if f.emcsUnavailableAtDispatch.isNone then [.inputFact "f_emcs_unavailable_at_dispatch" []] else []) ++
      (match f.scenario with
      | .initialDispatchNonExportArt406_1 sameData priorNot =>
          (if sameData.isNone then
            [.inputFact "f_scenario_initial_dispatch_non_export_art406_1_fallback_annex34_same_data" []] else []) ++
          (if priorNot.isNone then
            [.inputFact "f_scenario_initial_dispatch_non_export_art406_1_prior_notice_central_customs_with_territorial_ref_pct130" []] else [])
      | .initialDispatchExportArt406_7_8 sameData priorNot givenDecl subDecl =>
          (if sameData.isNone then
            [.inputFact "f_scenario_initial_dispatch_export_art406_7_8_fallback_annex34_same_data" []] else []) ++
          (if priorNot.isNone then
            [.inputFact "f_scenario_initial_dispatch_export_art406_7_8_prior_notice_central_customs_with_territorial_ref_pct130" []] else []) ++
          (if givenDecl.isNone then
            [.inputFact "f_scenario_initial_dispatch_export_art406_7_8_fallback_copy_given_to_declarant_art406_7" []] else []) ++
          (if subDecl.isNone then
            [.inputFact "f_scenario_initial_dispatch_export_art406_7_8_declarant_submitted_matching_fallback_or_id_art406_8" []] else [])
      | .changeDestinationOrSplitDuringOutageArt406_6 altMeans priorNot =>
          (if altMeans.isNone then
            [.inputFact "f_scenario_change_destination_or_split_during_outage_art406_6_alternative_means_used" []] else []) ++
          (if priorNot.isNone then
            [.inputFact "f_scenario_change_destination_or_split_during_outage_art406_6_prior_notice_to_dispatch_authority" []] else []))
    else []
  if res.dispatchAuthorizationStatus == .needsEvidence && !coreReady then
    dispatchMissing
  else
    dispatchMissing ++
    (if res.recoveryAndReplacementStatus == .undeterminedNeedsEvidence then
      (if f.emcsRestored.isNone then [.inputFact "f_emcs_restored" []] else []) ++
      (if f.emcsRestored == some true then
        (if f.postRecoveryDraftSubmittedArt406_2.isNone then
          [.inputFact "f_post_recovery_draft_submitted_art406_2" []] else []) ++
        (if f.postRecoveryDraftSubmittedArt406_2 == some true && f.postRecoveryEadValidatedArt406_3.isNone then
          [.inputFact "f_post_recovery_ead_validated_art406_3" []] else [])
      else [])
    else []) ++
    (if res.recordKeepingStatus == .undeterminedNeedsEvidence && f.fallbackCopyKeptInRecordsArt406_5.isNone then
      [.inputFact "f_fallback_copy_kept_in_records_art406_5" []]
    else [])

/-- `Art. 406(1)-(3), (5)-(8)` & `HG 1/2016 pct. 130(1)-(2)`: Evaluates fallback dispatch under
    Annex 34 when EMCS is unavailable at dispatch, alternative-means destination change/splitting under
    Art. 406(6), post-recovery draft e-AD submission and replacement upon validation, and Art. 406(5)
    record-keeping. Only `Art. 406(1)(a)-(b)` conditions the start of the movement: the export handover and
    submission duties of `Art. 406(7)-(8)` are reported without withdrawing the permission to start.
    Follow-up duties exist only for a dispatch, change or split that could proceed. -/
def evalArt406DispatchOutageFallback (f : Art406DispatchOutageFacts) : Verdict Art406DispatchOutageResult :=
  let vRes : Verdict Art406DispatchOutageResult :=
    if f.emcsUnavailableAtDispatch == some false then
      .value ⟨.notApplicableEmcsAvailableUseArt402, .notApplicable, .notApplicable, []⟩
    else if f.emcsUnavailableAtDispatch == none then
      .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
    else if art406RecoveryContradicts f.emcsRestored f.postRecoveryDraftSubmittedArt406_2
              f.postRecoveryEadValidatedArt406_3 then
      .blocked (.conflict 40602 40602)
    else
      let blocked (st : Art406DispatchAuthorizationStatus) : Verdict Art406DispatchOutageResult :=
        .value ⟨st, .notApplicable, .notApplicable, []⟩
      let needsEvidence : Verdict Art406DispatchOutageResult :=
        .value ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
      let proceeds (st : Art406DispatchAuthorizationStatus) : Verdict Art406DispatchOutageResult :=
        .value ⟨st,
          resolveArt406Recovery f.emcsRestored f.postRecoveryDraftSubmittedArt406_2 f.postRecoveryEadValidatedArt406_3,
          resolveArt406RecordKeeping f.fallbackCopyKeptInRecordsArt406_5, []⟩
      match f.scenario with
      | .initialDispatchNonExportArt406_1 sameData priorNot =>
          if sameData == some false || priorNot == some false then
            blocked .blockedMissingFallbackAnnex34OrPriorNoticeArt406_1
          else if sameData == none || priorNot == none then needsEvidence
          else proceeds .fallbackDispatchPermittedAnnex34Art406_1
      | .initialDispatchExportArt406_7_8 sameData priorNot givenDecl subDecl =>
          if sameData == some false || priorNot == some false then
            blocked .blockedMissingFallbackAnnex34OrPriorNoticeArt406_1
          else if sameData == none || priorNot == none then needsEvidence
          else if givenDecl == some false || subDecl == some false then
            proceeds .fallbackDispatchMayStartExportDeclarantDutiesUnmetArt406_7_8
          else if givenDecl == none || subDecl == none then proceeds .needsEvidence
          else proceeds .fallbackExportDispatchPermittedArt406_1_7_8
      | .changeDestinationOrSplitDuringOutageArt406_6 altMeans priorNot =>
          if altMeans == some false || priorNot == some false then
            blocked .blockedMissingAlternativeMeansOrPriorNoticeArt406_6
          else if altMeans == none || priorNot == none then needsEvidence
          else proceeds .fallbackChangeOrSplitPermittedArt406_6
  Core.Verdict.bind vRes fun res => .value { res with missingFacts := art406DispatchMissingFacts f res }

/-!
## 6. Article 408 — Alternative Proofs of Receipt and Exit
Covers `Art. 408(1)-(6)` + `HG 1/2016 pct. 132(1), (5)`.
-/

inductive Art408AbsenceReason where
  | standardReportPresentArt408_1
  | missingDueToArt407OutageOrUnreplacedFallback
  | missingForOtherReasonOutsideArt407
  | unknown
  deriving Repr, DecidableEq

inductive Art408RouteEvidence where
  | consigneeRouteArt408_3
      (destMsAuthorityEndorsement : Option Bool)
      (art406FallbackDocumentPresentedArt408_4 : Option Bool)
      (otherAppropriateArrivalEvidence : Option Bool)
  | exportOrExternalTransitRouteArt408_5
      (exitOfficeMsAuthorityEndorsementArt408_5_a : Option Bool)
      (art408_5_bSecondaryEvidenceComboPresented : Option Bool)
  deriving Repr, DecidableEq

structure Art408AlternativeProofFacts where
  absenceReason : Art408AbsenceReason
  routeEvidence : Art408RouteEvidence
  dispatchMsAcceptedEvidenceArt408_6 : Option Bool
  deriving Repr, DecidableEq

inductive Art408ProofStatus where
  | closedByStandardReceiptOrExportReportArt408_1
  | routeToArt407FallbackNotArt408
  | alternativeProofAcceptedCloseInEmcsArt408_6
  | exitAuthorityEndorsementMandatoryAcceptanceArt408_5_a
  | exitAuthorityEndorsementRefusedDespiteArt408_5_a
  | art406FallbackDocumentRecognizedNeedsDestEndorsementArt408_3_4
  | secondaryEvidencePendingDispatchMsDiscretionArt408_5_b
  | insufficientNoEndorsementOrAcceptedProof
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art408EmcsClosureAction where
  | movementClosedStandardReportArt408_1
  | dispatchMsMustCloseMovementInEmcsArt408_6
  | dispatchMsMustAcceptEndorsementThenCloseArt408_5_a_6
  | pendingAuthorityAcceptanceNoEmcsClosureYet
  | useArt407FallbackProcedure
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art408AlternativeProofResult where
  proofStatus : Art408ProofStatus
  emcsClosureAction : Art408EmcsClosureAction
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art408AlternativeProofMissingFacts (f : Art408AlternativeProofFacts)
    (status : Art408ProofStatus) : List FactKey :=
  if status != .needsEvidence then []
  else if f.absenceReason == .unknown then [.inputFact "f_absence_reason" []]
  else
    match f.routeEvidence with
    | .consigneeRouteArt408_3 destEndorse doc406 otherEv =>
        (if destEndorse.isNone then
          [.inputFact "f_route_evidence_consignee_route_art408_3_dest_ms_authority_endorsement" []]
        else []) ++
        (if destEndorse == some true then
          (if !(doc406 == some true || otherEv == some true) then
            (if doc406.isNone then
              [.inputFact "f_route_evidence_consignee_route_art408_3_art406_fallback_document_presented_art408_4" []]
            else []) ++
            (if otherEv.isNone then
              [.inputFact "f_route_evidence_consignee_route_art408_3_other_appropriate_arrival_evidence" []]
            else [])
          else []) ++
          (if f.dispatchMsAcceptedEvidenceArt408_6.isNone then
            [.inputFact "f_dispatch_ms_accepted_evidence_art408_6" []]
          else [])
        else [])
    | .exportOrExternalTransitRouteArt408_5 exitEndorse secCombo =>
        (if exitEndorse.isNone then
          [.inputFact "f_route_evidence_export_or_external_transit_route_art408_5_exit_office_ms_authority_endorsement_art408_5_a" []]
        else []) ++
        (if exitEndorse == some false then
          (if secCombo.isNone then
            [.inputFact "f_route_evidence_export_or_external_transit_route_art408_5_art408_5_b_secondary_evidence_combo_presented" []]
          else []) ++
          (if f.dispatchMsAcceptedEvidenceArt408_6.isNone then
            [.inputFact "f_dispatch_ms_accepted_evidence_art408_6" []]
          else [])
        else [])

/-- `Art. 408(1)-(6)` & `HG 1/2016 pct. 132(1), (5)`: Recognizes standard Art. 404/405 closure
    proof (`408(1)`), separates Art. 407 outage causes from Art. 408 alternative proof (`408(2)`),
    models destination-MS endorsement (`408(3)`) and Art. 406(1)(a) fallback document recognition
    (`408(4)`), enforces mandatory acceptance of exit-office MS endorsement (`408(5)(a)`) vs
    discretionary secondary evidence appraisal (`408(5)(b)`), and triggers EMCS closure (`408(6)`) only
    once the dispatch Member State authorities have admitted the evidence. -/
def evalArt408AlternativeClosureProof (f : Art408AlternativeProofFacts) :
    Verdict Art408AlternativeProofResult :=
  let res : Art408AlternativeProofResult :=
    match f.absenceReason with
    | .standardReportPresentArt408_1 =>
        ⟨.closedByStandardReceiptOrExportReportArt408_1, .movementClosedStandardReportArt408_1, []⟩
    | .missingDueToArt407OutageOrUnreplacedFallback =>
        ⟨.routeToArt407FallbackNotArt408, .useArt407FallbackProcedure, []⟩
    | .unknown =>
        ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
    | .missingForOtherReasonOutsideArt407 =>
        match f.routeEvidence with
        | .consigneeRouteArt408_3 destEndorse doc406 otherEv =>
            if destEndorse == some true then
              if doc406 == some true || otherEv == some true then
                match f.dispatchMsAcceptedEvidenceArt408_6 with
                | some true =>
                    ⟨.alternativeProofAcceptedCloseInEmcsArt408_6,
                      .dispatchMsMustCloseMovementInEmcsArt408_6, []⟩
                | some false =>
                    ⟨.insufficientNoEndorsementOrAcceptedProof,
                      .pendingAuthorityAcceptanceNoEmcsClosureYet, []⟩
                | none =>
                    ⟨.needsEvidence, .pendingAuthorityAcceptanceNoEmcsClosureYet, []⟩
              else if doc406 == some false && otherEv == some false then
                ⟨.insufficientNoEndorsementOrAcceptedProof,
                  .pendingAuthorityAcceptanceNoEmcsClosureYet, []⟩
              else
                ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
            else if destEndorse == some false then
              if doc406 == some true then
                ⟨.art406FallbackDocumentRecognizedNeedsDestEndorsementArt408_3_4,
                  .pendingAuthorityAcceptanceNoEmcsClosureYet, []⟩
              else
                ⟨.insufficientNoEndorsementOrAcceptedProof,
                  .pendingAuthorityAcceptanceNoEmcsClosureYet, []⟩
            else
              ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
        | .exportOrExternalTransitRouteArt408_5 exitEndorse secCombo =>
            if f.dispatchMsAcceptedEvidenceArt408_6 == some true &&
               (exitEndorse == some true || secCombo == some true) then
              ⟨.alternativeProofAcceptedCloseInEmcsArt408_6, .dispatchMsMustCloseMovementInEmcsArt408_6, []⟩
            else
              match exitEndorse with
              | some true =>
                  if f.dispatchMsAcceptedEvidenceArt408_6 == some false then
                    ⟨.exitAuthorityEndorsementRefusedDespiteArt408_5_a,
                      .pendingAuthorityAcceptanceNoEmcsClosureYet, []⟩
                  else
                    ⟨.exitAuthorityEndorsementMandatoryAcceptanceArt408_5_a,
                      .dispatchMsMustAcceptEndorsementThenCloseArt408_5_a_6, []⟩
              | none => ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
              | some false =>
                  match secCombo with
                  | none => ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
                  | some false =>
                      ⟨.insufficientNoEndorsementOrAcceptedProof,
                        .pendingAuthorityAcceptanceNoEmcsClosureYet, []⟩
                  | some true =>
                      if f.dispatchMsAcceptedEvidenceArt408_6 == some false then
                        ⟨.insufficientNoEndorsementOrAcceptedProof,
                          .pendingAuthorityAcceptanceNoEmcsClosureYet, []⟩
                      else
                        ⟨.secondaryEvidencePendingDispatchMsDiscretionArt408_5_b,
                          .pendingAuthorityAcceptanceNoEmcsClosureYet, []⟩
  .value { res with missingFacts := art408AlternativeProofMissingFacts f res.proofStatus }

/-!
## 7. Article 410 — Simplified Procedures Scope (Domestic AVR Order vs Cross-Border Agreements)
Covers `Art. 410(1)-(3)`.
(`Art. 409(1)-(2)` are pure external delegations to European Commission acts and AVR orders.)
-/

inductive Art410MovementScope where
  | whollyWithinRomaniaArt410_1
  | crossBorderIntraEuFrequentAndRegular (viaFixedPipeline : Option Bool) (bilateralAgreementInForce : Option Bool)
  | crossBorderIntraEuOccasional
  | thirdCountryMovement
  | unknown
  deriving Repr, DecidableEq

structure Art410SimplifiedFacts where
  movementScope : Art410MovementScope
  deriving Repr, DecidableEq

inductive Art410SimplifiedStatus where
  | domesticMonitoringPerAvrOrderBasedOnArts402To408Art410_1
  | conditionalVerifyExternalBilateralAgreementArt410_2
  | conditionalVerifyExternalBilateralPipelineAgreementArt410_2_3
  | ordinaryArts402To408ApplyNoBilateralAgreement
  | ineligibleOccasionalOrNonEuUseOrdinaryArts402To408
  | needsEvidence
  deriving Repr, DecidableEq

structure Art410SimplifiedResult where
  simplifiedProcedureStatus : Art410SimplifiedStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art410SimplifiedMissingFacts (f : Art410SimplifiedFacts)
    (status : Art410SimplifiedStatus) : List FactKey :=
  if status != .needsEvidence then []
  else
    match f.movementScope with
    | .unknown => [.inputFact "f_movement_scope" []]
    | .crossBorderIntraEuFrequentAndRegular viaPipe agInForce =>
        (if agInForce.isNone then
          [.inputFact "f_movement_scope_cross_border_intra_eu_frequent_and_regular_bilateral_agreement_in_force" []]
        else []) ++
        (if agInForce == some true && viaPipe.isNone then
          [.inputFact "f_movement_scope_cross_border_intra_eu_frequent_and_regular_via_fixed_pipeline" []]
        else [])
    | _ => []

/-- `Art. 410(1)-(3)`: Routes wholly-domestic duty-suspension monitoring to AVR order procedures
    based on Arts. 402-408 (`410(1)`), excludes occasional and third-country movements from
    Art. 410(2) bilateral simplification, includes fixed-pipeline frequent/regular intra-EU
    movements (`410(3)`), and honestly flags external bilateral agreements for verification. -/
def evalArt410SimplifiedProceduresScope (f : Art410SimplifiedFacts) : Verdict Art410SimplifiedResult :=
  let status : Art410SimplifiedStatus :=
    match f.movementScope with
    | .whollyWithinRomaniaArt410_1 => .domesticMonitoringPerAvrOrderBasedOnArts402To408Art410_1
    | .crossBorderIntraEuOccasional | .thirdCountryMovement =>
        .ineligibleOccasionalOrNonEuUseOrdinaryArts402To408
    | .unknown => .needsEvidence
    | .crossBorderIntraEuFrequentAndRegular viaPipe agInForce =>
        match agInForce with
        | some false => .ordinaryArts402To408ApplyNoBilateralAgreement
        | none => .needsEvidence
        | some true =>
            match viaPipe with
            | some true => .conditionalVerifyExternalBilateralPipelineAgreementArt410_2_3
            | some false => .conditionalVerifyExternalBilateralAgreementArt410_2
            | none => .needsEvidence
  .value ⟨status, art410SimplifiedMissingFacts f status⟩

/-!
## 8. Article 411 — Duty-Suspension Movement After Simplified Customs Release for Free Circulation
Covers `Art. 411(1)-(2)`.
-/

inductive Art411Direction where
  | inboundOtherMsSingleAuthReleasedInRoArt411_1
  | outboundRoSingleAuthReleasedInOtherMsArt411_2 (consumptionMsParticipatesInSimplifiedProcedure : Option Bool)
  | unknown
  deriving Repr, DecidableEq

inductive Art411EntryRoute where
  | entryOfficeInConsumptionMsToWarehouseOrRegisteredConsigneeArt411_1_c_1
  | entryOfficeInOtherParticipatingMsToWarehouseOrConsigneeArt411_1_c_2 (coveredByBorderTransitProcedure : Option Bool)
  | entryOfficeInNonParticipatingMsToWarehouseOrConsigneeArt411_1_c_3 (coveredByBorderTransitProcedure : Option Bool)
  | otherUnpermittedRouteOrUnregisteredDestination
  | unknown
  deriving Repr, DecidableEq

structure Art411SimplifiedCustomsFacts where
  direction : Art411Direction
  releasedForFreeCirculationArt411_1 : Option Bool
  holdsSingleAuthForSimplifiedCustoms : Option Bool
  authorizedForSuspensiveOpsInAuthMsArt411_1_a : Option Bool
  holdsExciseCodeInAuthMsArt411_1_b : Option Bool
  entryRoute : Art411EntryRoute
  accompaniedByPrintedEadArt411_1_d : Option Bool
  deriving Repr, DecidableEq

inductive Art411EligibilityStatus where
  | permittedInboundArt411_1
  | permittedOutboundArt411_2
  | rejectedNotReleasedForFreeCirculationArt411_1
  | rejectedMissingSingleCustomsAuthorization
  | rejectedNonParticipatingConsumptionMsArt411_2
  | rejectedMissingSuspensiveAuthOrExciseCodeArt411_1_a_b
  | rejectedUnpermittedRouteOrDestinationArt411_1_c
  | rejectedMissingBorderTransitProcedureArt411_1_c_2_3
  | rejectedMissingPrintedEadArt411_1_d
  | needsEvidence
  deriving Repr, DecidableEq

structure Art411SimplifiedCustomsResult where
  eligibilityStatus : Art411EligibilityStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art411SimplifiedMissingFacts (f : Art411SimplifiedCustomsFacts)
    (status : Art411EligibilityStatus) : List FactKey :=
  if status != .needsEvidence then []
  else
    (if f.direction == .unknown then [.inputFact "f_direction" []] else []) ++
    (if f.releasedForFreeCirculationArt411_1.isNone then
      [.inputFact "f_released_for_free_circulation_art411_1" []] else []) ++
    (if f.holdsSingleAuthForSimplifiedCustoms.isNone then
      [.inputFact "f_holds_single_auth_for_simplified_customs" []] else []) ++
    (if f.authorizedForSuspensiveOpsInAuthMsArt411_1_a.isNone then
      [.inputFact "f_authorized_for_suspensive_ops_in_auth_ms_art411_1_a" []] else []) ++
    (if f.holdsExciseCodeInAuthMsArt411_1_b.isNone then
      [.inputFact "f_holds_excise_code_in_auth_ms_art411_1_b" []] else []) ++
    (if f.entryRoute == .unknown then [.inputFact "f_entry_route" []] else []) ++
    (if f.accompaniedByPrintedEadArt411_1_d.isNone then
      [.inputFact "f_accompanied_by_printed_ead_art411_1_d" []] else []) ++
    (match f.direction with
    | .outboundRoSingleAuthReleasedInOtherMsArt411_2 none =>
        [.inputFact "f_direction_outbound_ro_single_auth_released_in_other_ms_art411_2_consumption_ms_participates_in_simplified_procedure" []]
    | _ => []) ++
    (match f.entryRoute with
    | .entryOfficeInOtherParticipatingMsToWarehouseOrConsigneeArt411_1_c_2 none =>
        [.inputFact "f_entry_route_entry_office_in_other_participating_ms_to_warehouse_or_consignee_art411_1_c_2_covered_by_border_transit_procedure" []]
    | .entryOfficeInNonParticipatingMsToWarehouseOrConsigneeArt411_1_c_3 none =>
        [.inputFact "f_entry_route_entry_office_in_non_participating_ms_to_warehouse_or_consignee_art411_1_c_3_covered_by_border_transit_procedure" []]
    | _ => [])

/-- `Art. 411(1)-(2)`: Evaluates duty-suspension movement eligibility after release for free
    circulation under a single authorization for simplified customs procedures (both inbound into
    Romania under `411(1)` and outbound by a Romanian-authorized importer into another participating
    Member State under `411(2)`), enforcing authorization, excise code, entry-office/border-transit
    route, and printed Art. 402(1) e-AD requirements. The authorizing and consumption Member States are
    the other Member State and Romania under `411(1)`, and Romania and the other Member State under
    `411(2)`; the destination warehouse or registered consignee is always in the consumption one. -/
def evalArt411SimplifiedCustomsSuspension (f : Art411SimplifiedCustomsFacts) :
    Verdict Art411SimplifiedCustomsResult :=
  let status : Art411EligibilityStatus :=
    if f.releasedForFreeCirculationArt411_1 == some false then
      .rejectedNotReleasedForFreeCirculationArt411_1
    else if f.holdsSingleAuthForSimplifiedCustoms == some false then
      .rejectedMissingSingleCustomsAuthorization
    else if (match f.direction with
             | .outboundRoSingleAuthReleasedInOtherMsArt411_2 (some false) => true
             | _ => false) then
      .rejectedNonParticipatingConsumptionMsArt411_2
    else if f.authorizedForSuspensiveOpsInAuthMsArt411_1_a == some false ||
            f.holdsExciseCodeInAuthMsArt411_1_b == some false then
      .rejectedMissingSuspensiveAuthOrExciseCodeArt411_1_a_b
    else if f.entryRoute == .otherUnpermittedRouteOrUnregisteredDestination then
      .rejectedUnpermittedRouteOrDestinationArt411_1_c
    else if (match f.entryRoute with
             | .entryOfficeInOtherParticipatingMsToWarehouseOrConsigneeArt411_1_c_2 (some false) => true
             | .entryOfficeInNonParticipatingMsToWarehouseOrConsigneeArt411_1_c_3 (some false) => true
             | _ => false) then
      .rejectedMissingBorderTransitProcedureArt411_1_c_2_3
    else if f.accompaniedByPrintedEadArt411_1_d == some false then
      .rejectedMissingPrintedEadArt411_1_d
    else
      let routeReady : Bool :=
        match f.entryRoute with
        | .entryOfficeInConsumptionMsToWarehouseOrRegisteredConsigneeArt411_1_c_1 => true
        | .entryOfficeInOtherParticipatingMsToWarehouseOrConsigneeArt411_1_c_2 (some true) => true
        | .entryOfficeInNonParticipatingMsToWarehouseOrConsigneeArt411_1_c_3 (some true) => true
        | _ => false
      if f.releasedForFreeCirculationArt411_1 != some true ||
         f.holdsSingleAuthForSimplifiedCustoms != some true ||
         f.authorizedForSuspensiveOpsInAuthMsArt411_1_a != some true ||
         f.holdsExciseCodeInAuthMsArt411_1_b != some true ||
         !routeReady ||
         f.accompaniedByPrintedEadArt411_1_d != some true then
        .needsEvidence
      else
        match f.direction with
        | .inboundOtherMsSingleAuthReleasedInRoArt411_1 => .permittedInboundArt411_1
        | .outboundRoSingleAuthReleasedInOtherMsArt411_2 (some true) => .permittedOutboundArt411_2
        | _ => .needsEvidence
  .value ⟨status, art411SimplifiedMissingFacts f status⟩

/-!
## 9. Universal Lean Kernel Proofs (`∀`) & Concrete Regressions
-/

/-- **U1 (`Art. 402^1(5)`)**: Abandoned export universally triggers immediate EMCS notice and routes
    pre-start movements to Art. 402(9) cancellation and in-progress movements to Art. 402(10) redirection. -/
theorem art402_1_abandoned_export_actions
    (otherMs arc : Option Bool) (ver : Art402_1DataMatchStatus) :
    (∃ mf, evalArt402s1ExportEadProcessing
      ⟨.euExitArt401_2_a_3, otherMs, arc, ver, .goodsNoLongerLeavingEu .notYetBegunArt401_7⟩ =
      .value ⟨.abandonedExportMustCancelEadArt402_9, resolveArt402_1Forwarding otherMs,
              .immediateEmcsNoticeExportMsToDispatchMsToConsignorArt402_1_5, mf⟩) ∧
    (∃ mf, evalArt402s1ExportEadProcessing
      ⟨.exitOfficeExternalTransitArt401_2_a_5, otherMs, arc, ver, .goodsNoLongerLeavingEu .inProgress⟩ =
      .value ⟨.abandonedExportMustRedirectArt402_10, resolveArt402_1Forwarding otherMs,
              .immediateEmcsNoticeExportMsToDispatchMsToConsignorArt402_1_5, mf⟩) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **U2 (`Art. 403(1)-(3)`)**: Non-energy products and total-quantity changes are universally rejected
    from Art. 403 movement splitting. -/
theorem art403_non_energy_and_quantity_change_rejected
    (terr : Art403SplittingTerritory) (cnt : Option Nat) (o r : Rat) (ho : ¬(o ≤ 0)) (hr : ¬(r ≤ 0))
    (hne : o ≠ r) :
    evalArt403EnergyMovementSplitting ⟨some false, terr, cnt, some o, some o⟩ =
      .value ⟨.rejectedNotEnergyProduct, []⟩ ∧
    evalArt403EnergyMovementSplitting ⟨some true, terr, some 2, some o, some r⟩ =
      .value ⟨.rejectedTotalQuantityChangedArt403_2_3, []⟩ := by
  have h1 : decide (o ≤ 0) = false := decide_eq_false ho
  have h2 : decide (r ≤ 0) = false := decide_eq_false hr
  have h3 : decide (o ≠ r) = true := decide_eq_true hne
  constructor
  · simp [evalArt403EnergyMovementSplitting, art403SplittingMissingFacts, h1]
  · simp [evalArt403EnergyMovementSplitting, art403SplittingMissingFacts, h1, h2, h3]

/-- **U2b (`Art. 403`)**: A zero total quantity is never certified as a split, on any territory. -/
theorem art403_zero_quantity_blocked (terr : Art403SplittingTerritory) (cnt : Option Nat) (en : Option Bool) :
    evalArt403EnergyMovementSplitting ⟨en, terr, cnt, some 0, some 0⟩ = .blocked (.conflict 40300 40300) := by
  simp [evalArt403EnergyMovementSplitting]

/-- **U3 (`Art. 404(1)` + `Art. 336 pt. 8`)**: Domestic dispatch from Romania to a registered consignee
    or Art. 395(1) exempt recipient is universally rejected as inconsistent in Art. 404 receipt processing. -/
theorem art404_domestic_registered_consignee_inconsistent
    (arr ret just : Option Bool) (d1 d2 ev : Option Day) (val : Art404EmcsValidation) :
    evalArt404ReceiptReportAndConfirmation
      ⟨.registeredConsigneeArt401_2_a_2, .romania, arr, ret, d1, d2, just, val, ev⟩ =
      .value ⟨.inconsistentDomesticDispatchArt336_8_or_401_2_a_4,
              .notForwardedUnregisteredOrInapplicable, none, []⟩ ∧
    evalArt404ReceiptReportAndConfirmation
      ⟨.art395ExemptRecipientArt401_2_a_4, .romania, arr, ret, d1, d2, just, val, ev⟩ =
      .value ⟨.inconsistentDomesticDispatchArt336_8_or_401_2_a_4,
              .notForwardedUnregisteredOrInapplicable, none, []⟩ := by
  exact ⟨rfl, rfl⟩

/-- **U4 (`Art. 405(1)-(2)`)**: Route-to-exit-source mismatch is universally blocked (e.g., Art. 329(5)
    external-transit exit info cannot close an Art. 401(2)(a)(3) physical EU exit, and vice versa). -/
theorem art405_route_exit_source_mismatch_blocked (comp diffMs : Option Bool) :
    evalArt405ExportReportFormalities
      ⟨.euExitArt401_2_a_3_or_2_b, some true, .exitCustomsOfficeExternalTransitArt329_5, comp, diffMs⟩ =
      .value ⟨.blockedExitInfoSourceMismatchedForRoute, .notTransmittedReportNotIssued, []⟩ ∧
    evalArt405ExportReportFormalities
      ⟨.exitOfficeExternalTransitArt401_2_a_5, some true, .exitCustomsOfficeArt329Reg2015_2447, comp, diffMs⟩ =
      .value ⟨.blockedExitInfoSourceMismatchedForRoute, .notTransmittedReportNotIssued, []⟩ := by
  exact ⟨rfl, rfl⟩

/-- **U5 (`Art. 406(1)`)**: When EMCS is available at dispatch, Art. 406 fallback dispatch is universally
    not applicable regardless of scenario or recovery inputs. -/
theorem art406_not_applicable_when_emcs_available
    (sc : Art406OutageScenario) (rest sub val kept : Option Bool) :
    evalArt406DispatchOutageFallback ⟨some false, sc, rest, sub, val, kept⟩ =
      .value ⟨.notApplicableEmcsAvailableUseArt402, .notApplicable, .notApplicable, []⟩ := by
  rfl

/-- **U5b (`Art. 406(1)-(5)`)**: A non-export dispatch blocked under Art. 406(1) never carries recovery or
    record-keeping duties, and contradictory recovery facts never yield a result. -/
theorem art406_blocked_dispatch_and_contradictions
    (prior kept rest : Option Bool) (sc : Art406OutageScenario) :
    evalArt406DispatchOutageFallback
      ⟨some true, .initialDispatchNonExportArt406_1 (some false) prior, none, none, none, kept⟩ =
      .value ⟨.blockedMissingFallbackAnnex34OrPriorNoticeArt406_1, .notApplicable, .notApplicable, []⟩ ∧
    evalArt406DispatchOutageFallback ⟨some true, sc, rest, some false, some true, kept⟩ =
      .blocked (.conflict 40602 40602) ∧
    evalArt406DispatchOutageFallback ⟨some true, sc, some false, some true, none, kept⟩ =
      .blocked (.conflict 40602 40602) := by
  exact ⟨rfl, rfl, rfl⟩

/-- **U6 (`Art. 408(2),(6)`)**: Art. 407 outage causes are universally routed back to Art. 407, and no
    alternative evidence ever closes the movement in EMCS unless the dispatch authorities admitted it. -/
theorem art408_art407_routing_and_closure_requires_admission
    (re : Art408RouteEvidence) (acc : Option Bool) :
    evalArt408AlternativeClosureProof ⟨.missingDueToArt407OutageOrUnreplacedFallback, re, acc⟩ =
      .value ⟨.routeToArt407FallbackNotArt408, .useArt407FallbackProcedure, []⟩ ∧
    (∀ (why : Art408AbsenceReason) (st : Art408ProofStatus) (mf : List FactKey),
      evalArt408AlternativeClosureProof ⟨why, re, acc⟩ =
        .value ⟨st, .dispatchMsMustCloseMovementInEmcsArt408_6, mf⟩ → acc = some true) := by
  refine ⟨rfl, ?_⟩
  intro why st mf h
  cases why <;> rcases re with ⟨_ | _ | _, _ | _ | _, _ | _ | _⟩ | ⟨_ | _ | _, _ | _ | _⟩ <;>
    rcases acc with _ | _ | _ <;> first | rfl | (simp [evalArt408AlternativeClosureProof] at h)

/-- **U7 (`Art. 410(2)-(3)`)**: Occasional cross-border and third-country movements are universally
    ineligible for Art. 410(2) simplified procedures, and fixed-pipeline bilateral agreements stay conditional. -/
theorem art410_scope_boundaries :
    evalArt410SimplifiedProceduresScope ⟨.crossBorderIntraEuOccasional⟩ =
      .value ⟨.ineligibleOccasionalOrNonEuUseOrdinaryArts402To408, []⟩ ∧
    evalArt410SimplifiedProceduresScope ⟨.thirdCountryMovement⟩ =
      .value ⟨.ineligibleOccasionalOrNonEuUseOrdinaryArts402To408, []⟩ ∧
    evalArt410SimplifiedProceduresScope ⟨.crossBorderIntraEuFrequentAndRegular (some true) (some true)⟩ =
      .value ⟨.conditionalVerifyExternalBilateralPipelineAgreementArt410_2_3, []⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- **U8 (`Art. 411(1)-(2)`)**: Outbound release for consumption in a non-participating Member State
    is universally rejected under Art. 411(2), and non-consumption-MS EU entry without border transit
    is universally rejected under Art. 411(1)(c)(2)-(3). Goods not released for free circulation are outside it. -/
theorem art411_participating_ms_and_border_transit_invariants
    (auth code ead : Option Bool) (rt : Art411EntryRoute) (dir : Art411Direction) (single : Option Bool) :
    evalArt411SimplifiedCustomsSuspension
      ⟨.outboundRoSingleAuthReleasedInOtherMsArt411_2 (some false), some true, some true, auth, code, rt, ead⟩ =
      .value ⟨.rejectedNonParticipatingConsumptionMsArt411_2, []⟩ ∧
    evalArt411SimplifiedCustomsSuspension
      ⟨.inboundOtherMsSingleAuthReleasedInRoArt411_1, some true, some true, some true, some true,
       .entryOfficeInOtherParticipatingMsToWarehouseOrConsigneeArt411_1_c_2 (some false), some true⟩ =
      .value ⟨.rejectedMissingBorderTransitProcedureArt411_1_c_2_3, []⟩ ∧
    evalArt411SimplifiedCustomsSuspension ⟨dir, some false, single, auth, code, rt, ead⟩ =
      .value ⟨.rejectedNotReleasedForFreeCirculationArt411_1, []⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete kernel-verified regressions across Art. 404 5-working-day deadline and Section 16 branches. -/
theorem art402s1_411_checks :
    -- Art. 404(1)(c): movement ended 2026-06-05 (Fri) -> 5 working days due 2026-06-12 (Fri); filed 2026-06-12 timely
    (evalArt404ReceiptReportAndConfirmation
      ⟨.fiscalWarehouseArt401_2_a_1, .otherMemberState, some true, some true,
       some (ymd 2026 6 5), some (ymd 2026 6 12), none, .dataCorrectRegisteredArt404_3_1, none⟩ =
      .value ⟨.compliantTimelyArt404_1, .forwardedViaOtherMsFiscalAuthorityArt404_4,
              some (ymd 2026 6 12), []⟩) ∧
    -- Art. 404(1)(c): filed 2026-06-15 (late) without justification -> non-compliant
    (evalArt404ReceiptReportAndConfirmation
      ⟨.fiscalWarehouseArt401_2_a_1, .romania, some true, some true,
       some (ymd 2026 6 5), some (ymd 2026 6 15), some false, .dataCorrectRegisteredArt404_3_1, none⟩ =
      .value ⟨.nonCompliantLateWithoutJustificationArt404_1_c,
              .notForwardedUnregisteredOrInapplicable, some (ymd 2026 6 12), []⟩) ∧
    -- Art. 404(1)(c): nothing filed yet is pending on the due day and non-compliant the day after
    (evalArt404ReceiptReportAndConfirmation
      ⟨.fiscalWarehouseArt401_2_a_1, .romania, some true, some true,
       some (ymd 2026 6 5), none, some false, .notYetSubmitted, some (ymd 2026 6 12)⟩ =
      .value ⟨.pendingReportWithinDeadlineArt404_1_c,
              .notForwardedUnregisteredOrInapplicable, some (ymd 2026 6 12), []⟩) ∧
    (evalArt404ReceiptReportAndConfirmation
      ⟨.fiscalWarehouseArt401_2_a_1, .romania, some true, some true,
       some (ymd 2026 6 5), none, some false, .notYetSubmitted, some (ymd 2026 6 13)⟩ =
      .value ⟨.nonCompliantReportNotSubmittedArt404_1_c,
              .notForwardedUnregisteredOrInapplicable, some (ymd 2026 6 12), []⟩) ∧
    -- Art. 403(3): 10000L split into 2 movements preserving 10000L in permitting MS with notice -> permitted
    (evalArt403EnergyMovementSplitting
      ⟨some true, .otherMemberStateArt403_3 (some true) (some true), some 2, some 10000, some 10000⟩ =
      .value ⟨.permittedInOtherMsArt403_3, []⟩) ∧
    -- Art. 411(1): inbound entry via non-participating MS with border transit and printed e-AD -> permitted
    (evalArt411SimplifiedCustomsSuspension
      ⟨.inboundOtherMsSingleAuthReleasedInRoArt411_1, some true, some true, some true, some true,
       .entryOfficeInNonParticipatingMsToWarehouseOrConsigneeArt411_1_c_3 (some true), some true⟩ =
      .value ⟨.permittedInboundArt411_1, []⟩) := by
  decide +kernel

theorem art402s1_411_missing_facts_checks :
    (match evalArt402s1ExportEadProcessing
      ⟨.euExitArt401_2_a_3, none, some true, .matchesExportDeclarationPreRelease, .goodsStillLeavingEu⟩ with
    | .value r => r.missingFacts == [.inputFact "f_export_ms_other_than_romania" []]
    | _ => false) = true ∧
    (match evalArt404ReceiptReportAndConfirmation
      ⟨.fiscalWarehouseArt401_2_a_1, .romania, some true, some true,
       some (ymd 2026 6 5), some (ymd 2026 6 15), none, .dataCorrectRegisteredArt404_3_1, none⟩ with
    | .value r => r.receiptReportDeadline == some (ymd 2026 6 12) &&
        r.missingFacts == [.inputFact "f_late_submission_justified_to_authority" []]
    | _ => false) = true ∧
    (match evalArt406DispatchOutageFallback
      ⟨some true, .initialDispatchExportArt406_7_8 (some true) (some true) none (some true),
       some true, some true, none, none⟩ with
    | .value r => r.missingFacts ==
        [.inputFact "f_scenario_initial_dispatch_export_art406_7_8_fallback_copy_given_to_declarant_art406_7" [],
         .inputFact "f_post_recovery_ead_validated_art406_3" [],
         .inputFact "f_fallback_copy_kept_in_records_art406_5" []]
    | _ => false) = true ∧
    (match evalArt410SimplifiedProceduresScope
      ⟨.crossBorderIntraEuFrequentAndRegular none (some true)⟩ with
    | .value r => r.missingFacts ==
        [.inputFact "f_movement_scope_cross_border_intra_eu_frequent_and_regular_via_fixed_pipeline" []]
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art402s1_411
