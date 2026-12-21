-- ABOUTME: Implements Fiscal Code Arts. 428-434 and 436-438 (Title VIII marine diesel marking/coloring, confiscated tobacco destruction, controls, Art. 433 suspension, border imports, bank settlements, and state/bankruptcy disposal).
-- ABOUTME: Incorporates HG 1/2016 Title VIII pct. 156-159, exact Rat 5 mg +/-10% diesel dye tolerance, CPF Art. 75 (2025-2032 holiday guard), and universal Lean kernel proofs.

import RoFiscal.Articles.Art420_427

namespace RoFiscal.Articles.Art428_438

open RoFiscal.Core
open RoFiscal.Resolve
open RoFiscal.Procedure.CpfBridge
open RoFiscal.Articles.Art420_427

/-!
## 0. Pinned Statutory Corpus Citations (`CF.T09` — Arts. 428–434 & 436–438)
-/

private def art428_438_cites : List RoFiscal.Corpus.Cite := [
  { art := 42800, para := 100, textSha := 0x775ffca38619e864f7bb8c64cb00a8476869e45c75bf7e5e65465a2efb3621ea }, -- Art. 428(1)
  { art := 42800, para := 200, textSha := 0xc8ea462e998c65204cf01aae4424acfe012aa4da15819865bd56afb862058a3f }, -- Art. 428(2)
  { art := 42800, para := 300, textSha := 0x3d42dbe83e3bce237acaac22aeb05c4f657651481468a10a53316c69306755b7 }, -- Art. 428(3)
  { art := 42900, para := 100, textSha := 0x86a24651545d942fe4ffc3c1da3288a5152841e411752cea9f9b24e6e7d9b7c8 }, -- Art. 429(1)
  { art := 42900, para := 200, textSha := 0x0610eea2a77b0b8aefed0fabfd808a1f2974f162d5a1ccb2eb561a86cdafc129 }, -- Art. 429(2)
  { art := 42900, para := 300, textSha := 0x119b4d945dd4e62764ee3e016eaf079a8069d7973e8c67dad9883106bf2620f1 }, -- Art. 429(3)
  { art := 42900, para := 400, textSha := 0x852ab05b1b79f62d7c7a1c3abd8959d16356849ce5e1c85eb47e4bb91244c49d }, -- Art. 429(4)
  { art := 42900, para := 500, textSha := 0x08b68f333097e854255a12c0d74f591326c124a6ac116870e6925c27ffb0c9ff }, -- Art. 429(5)
  { art := 43000, para := 100, textSha := 0x07642ed8f0b9ffcff256a688bc787ddd369a205abe3d8397c1c5bec39133fdbd }, -- Art. 430(1)
  { art := 43000, para := 200, textSha := 0x9756c2c1d8d775dcdaf6388eccd8100e02b97352993aab8148260f1998c90cd1 }, -- Art. 430(2)
  { art := 43000, para := 300, textSha := 0x291bfc25b7eaec4e9d2fed1fb6e1c4fddb3017c3147609a48be05f127df4c212 }, -- Art. 430(3)
  { art := 43000, para := 400, textSha := 0xcee2b4b9a88ba6198e152feb9b8c2a1e542ce7aaa1fec596e466adee3b66e140 }, -- Art. 430(4)
  { art := 43000, para := 401, textSha := 0x26a43692e9980b6786931bbf743a091d3eed6a06469ed8ea84be6a002832884a }, -- Art. 430(4^1)
  { art := 43000, para := 500, textSha := 0x8f91033e8d7bbc6f93dee4f29294b9cd95e2621c9a08e100a3cb2607da6a750a }, -- Art. 430(5)
  { art := 43100, para := 100, textSha := 0xefae524c8c14b1f9b252bb687c946b4b9bfd7088169d976aebe40dfd4cf554ee }, -- Art. 431(1)
  { art := 43100, para := 200, textSha := 0xb564c28f03cefbadce7ea2ec2125dc8534b7aac8c97bfd66c15aaa9d1216ed94 }, -- Art. 431(2)
  { art := 43100, para := 300, textSha := 0x58f5c2d9b565bbe16ae0401a5cfebbf3f4d0ba79dfef6ce939f14d347c9ea287 }, -- Art. 431(3)
  { art := 43200, para := 100, textSha := 0xbdc4bec9283a37c9e738288d700a0239f88024276983a184c82bb23b7160cd49 }, -- Art. 432(1)
  { art := 43200, para := 200, textSha := 0x67f861b562067976f320f145ce12877e49d6581e303d6419d57b3bbd13b032c6 }, -- Art. 432(2)
  { art := 43300, para :=   0, textSha := 0xdc23035645d3ad5cf28f68d370f657a8ae39bce7e8ec030dd7a5b62853cc66c7 }, -- Art. 433
  { art := 43400, para :=   0, textSha := 0x10d1fe76d7de82d70ea2fc7799651600ff8460478e71bf9fd4352108ad8b47ae }, -- Art. 434
  { art := 43600, para := 100, textSha := 0x18828d55f5ae54ecfb4ab276e26e109961610e832139e3435fb05c4d38d8dbfa }, -- Art. 436(1)
  { art := 43600, para := 200, textSha := 0x961f9d2eda97a23f22b4988ee4e3cc22f8fd200f7a527810282c5978967589d6 }, -- Art. 436(2)
  { art := 43700, para := 100, textSha := 0x19733b84f09b088e48e5dc51fedb224a24b93b373c15e4c99f144570fbadb18f }, -- Art. 437(1)
  { art := 43700, para := 200, textSha := 0xbe3fff64d6ab8875f445a25285354771103f56318a2f44d14452d62342bbd6f2 }, -- Art. 437(2)
  { art := 43700, para := 300, textSha := 0x407682bcddafdf564d4992b35632818f33ece132cf3831dd0e7aff885e5be926 }, -- Art. 437(3)
  { art := 43700, para := 400, textSha := 0xdb879a8473fc6ef9d0c7b094d8218dc3ee965a3c9c1c71c3460b288283d34857 }, -- Art. 437(4)
  { art := 43700, para := 500, textSha := 0xf9141e203772074d7d73370565b6886d56d14048ec2e0f8b6ed26b607dd5ab43 }, -- Art. 437(5)
  { art := 43800, para := 100, textSha := 0x0bb0f60a357f844cfd9165c69ca08f98cf864fab3946ac6324a067c0311edc04 }, -- Art. 438(1)
  { art := 43800, para := 200, textSha := 0x9ad42d519b699a94dc3d995cbbe0c795d0dbd31c7b1eec9ead085620fbf2c7da }, -- Art. 438(2)
  { art := 43800, para := 300, textSha := 0x035ee61624d914023dd932e5fa93aa263d5bcfbb7bd55ff44e16af9a27cb066d }  -- Art. 438(3)
]

theorem art428_438_cites_fresh :
    art428_438_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true ∧
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 42800, para := 100, textSha := 0x0 } = false := by
  decide +kernel

/-!
## 1. Articles 428, 429 & 430 — Direct-Exempt Diesel Marking & Coloring (5 mg/L Dye), Supervision & Neutralization Ban
Covers `Art. 428(1)-(3)`, `Art. 429(1)-(5)`, `Art. 430(1)-(5)` (incl. `430(4^1)`) + `HG 1/2016 pct. 156`, `pct. 157` + `CPF Art. 75`.
-/

/-- Exact closed interval check `4.5 ≤ x ≤ 5.5` for diesel Solvent Blue 35 (`5 mg ± 10%`, Art. 429(4)). -/
def isDieselSolventBlue35Compliant (mg : Rat) : Bool :=
  decide ((9 : Rat) / 2 ≤ mg ∧ mg ≤ (11 : Rat) / 2)

inductive Art428UsePurpose where
  | directExemptNavigationArt399_1_b
  | nonExemptOtherPurposeProhibitedArt428_3
  | unknown
  deriving Repr, DecidableEq

structure Art428To430DieselMarkingFacts where
  usePurpose : Art428UsePurpose
  markedAndColoredBeforeDeliveryArt428_2 : Option Bool
  marker : Art426MarkerMeasurement
  dieselDye : Art426DyeMeasurement
  markedInRoWarehouseUnderFiscalSupervisionAndHomogenizedArt430_1_2 : Option Bool
  priorCustomsNoticeAndMarkingMinutesPct157_3_4 : Option Bool
  substancesBoughtFromRegisteredTraderArt429_5Art430_4 : Option Bool
  hasIso17025OrProducerCoaPct154_4 : Option Bool
  neutralizingSubstanceOrProcessUsedArt430_5 : Option Bool
  strictMarkerDyeUsageRecordsKeptArt430_3 : Option Bool
  traderRegistrationAppDate : Option Day
  markedAndColoredAtEventArt428_3 : Option Bool
  markedBeforeReleaseForConsumptionPct157_1 : Option Bool
  supervisedDedicatedStoragePct157_2 : Option Bool
  deriving Repr, DecidableEq

inductive Art428To430DieselComplianceStatus where
  | compliantDirectExemptMarkedDieselArt428_430
  | notSubjectUnmarkedNonExemptDiesel
  | prohibitedUseOutsideArt399_1_bExemptionArt428_3
  | prohibitedNeutralizationUsedArt430_5
  | blockedDeliveryBeforeMarkingAndColoringArt428_2
  | prohibitedSolventYellow124ExpiredFrom1June2024Art430_4_1
  | prohibitedUnauthorizedSubstanceOrSupplierArt430_4
  | nonCompliantMarkerOrDyeConcentrationArt429_2_4
  | breachWarehouseSupervisionOrHomogenizationArt430_1_2
  | breachReleaseTimingOrStoragePct157_1_2
  | breachMissingStrictUsageRecordsArt430_3
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art429RegistrationClock where
  | noApplicationDate
  | needsCertificateEvidence
  | missingRequiredCertificate
  | outsideWorkingDayCalendar
  | deadlineDetermined
  deriving Repr, DecidableEq

structure Art428To430DieselMarkingResult where
  complianceStatus : Art428To430DieselComplianceStatus
  traderRegistrationDeadline2WorkingDays : Option Day
  registrationClock : Art429RegistrationClock
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- HG points 156 and 154(2),(4) condition the trader's clock on the dossier.
    An application is independent of the warehousekeeper's marking assessment. -/
private def registrationClock (f : Art428To430DieselMarkingFacts) : Art429RegistrationClock × Option Day :=
  match f.traderRegistrationAppDate, f.hasIso17025OrProducerCoaPct154_4 with
  | none, _ => (.noApplicationDate, none)
  | some _, none => (.needsCertificateEvidence, none)
  | some _, some false => (.missingRequiredCertificate, none)
  | some d, some true =>
      match RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d 2 with
      | .value due => (.deadlineDetermined, some due)
      | _ => (.outsideWorkingDayCalendar, none)

private def checkMarker (f : Art428To430DieselMarkingFacts) :
    Option Bool × Option Art428To430DieselComplianceStatus :=
  match f.marker with
  | .unauthorizedMarkerSubstance => (some false, some .prohibitedUnauthorizedSubstanceOrSupplierArt430_4)
  | .unknown => (none, none)
  | .accutracePlusMarkerMgPerLitre none => (none, none)
  | .accutracePlusMarkerMgPerLitre (some x) =>
      if isAccutracePlusMarkerCompliant x then (some true, none)
      else (some false, some .nonCompliantMarkerOrDyeConcentrationArt429_2_4)
  | .accutracePlusButoxybenzeneMgPerLitre none => (none, none)
  | .accutracePlusButoxybenzeneMgPerLitre (some x) =>
      if isButoxybenzeneCompliant x then (some true, none)
      else (some false, some .nonCompliantMarkerOrDyeConcentrationArt429_2_4)
  | .solventYellow124TransitionalArt427_5_1 mgOpt dtOpt =>
      match dtOpt with
      | none =>
          if mgOpt.any (fun x => !isSolventYellow124Compliant x) then
            (some false, some .nonCompliantMarkerOrDyeConcentrationArt429_2_4)
          else (none, none)
      | some dt =>
          if dt ≥ ymd 2024 6 1 then
            (some false, some .prohibitedSolventYellow124ExpiredFrom1June2024Art430_4_1)
          else
            match mgOpt with
            | none => (none, none)
            | some x =>
                if isSolventYellow124Compliant x then (some true, none)
                else (some false, some .nonCompliantMarkerOrDyeConcentrationArt429_2_4)

private def checkDye (f : Art428To430DieselMarkingFacts) :
    Option Bool × Option Art428To430DieselComplianceStatus :=
  match f.dieselDye with
  | .unauthorizedDyeSubstance => (some false, some .prohibitedUnauthorizedSubstanceOrSupplierArt430_4)
  | .unknown => (none, none)
  | .solventBlue35OrEquivalentMgPerLitre none => (none, none)
  | .solventBlue35OrEquivalentMgPerLitre (some x) =>
      if isDieselSolventBlue35Compliant x then (some true, none)
      else (some false, some .nonCompliantMarkerOrDyeConcentrationArt429_2_4)

-- Optional assays must agree with the reported state of the diesel at the event.
-- A single positive test rules out an assertion of wholly unmarked, uncolored fuel.
private def hasMarkingEvidence (f : Art428To430DieselMarkingFacts) : Bool :=
  let marker := match f.marker with
    | .accutracePlusMarkerMgPerLitre mg | .accutracePlusButoxybenzeneMgPerLitre mg |
      .solventYellow124TransitionalArt427_5_1 mg _ => mg.any (fun x => decide (0 < x))
    | .unauthorizedMarkerSubstance => true
    | .unknown => false
  match f.dieselDye with
  | .solventBlue35OrEquivalentMgPerLitre mg => marker || mg.any (fun x => decide (0 < x))
  | .unauthorizedDyeSubstance => true
  | .unknown => marker

private def art428To430MissingFacts (f : Art428To430DieselMarkingFacts)
    (status : Art428To430DieselComplianceStatus) (clock : Art429RegistrationClock) : List FactKey :=
  (if status == .needsEvidence then
    match f.usePurpose with
    | .unknown => [.inputFact "f_use_purpose" []]
    | .nonExemptOtherPurposeProhibitedArt428_3 =>
        if f.markedAndColoredAtEventArt428_3.isNone then
          [.inputFact "f_marked_and_colored_at_event_art428_3" []]
        else []
    | .directExemptNavigationArt399_1_b =>
        (if f.markedAndColoredBeforeDeliveryArt428_2.isNone then
          [.inputFact "f_marked_and_colored_before_delivery_art428_2" []] else []) ++
        (if f.markedInRoWarehouseUnderFiscalSupervisionAndHomogenizedArt430_1_2.isNone then
          [.inputFact "f_marked_in_ro_warehouse_under_fiscal_supervision_and_homogenized_art430_1_2" []] else []) ++
        (if f.priorCustomsNoticeAndMarkingMinutesPct157_3_4.isNone then
          [.inputFact "f_prior_customs_notice_and_marking_minutes_pct157_3_4" []] else []) ++
        (if f.substancesBoughtFromRegisteredTraderArt429_5Art430_4.isNone then
          [.inputFact "f_substances_bought_from_registered_trader_art429_5_art430_4" []] else []) ++
        (if f.markedBeforeReleaseForConsumptionPct157_1.isNone then
          [.inputFact "f_marked_before_release_for_consumption_pct157_1" []] else []) ++
        (if f.supervisedDedicatedStoragePct157_2.isNone then
          [.inputFact "f_supervised_dedicated_storage_pct157_2" []] else []) ++
        (if f.neutralizingSubstanceOrProcessUsedArt430_5.isNone then
          [.inputFact "f_neutralizing_substance_or_process_used_art430_5" []] else []) ++
        (if f.strictMarkerDyeUsageRecordsKeptArt430_3.isNone then
          [.inputFact "f_strict_marker_dye_usage_records_kept_art430_3" []] else []) ++
        (match f.marker with
        | .accutracePlusMarkerMgPerLitre none =>
            [.inputFact "f_marker_accutrace_plus_marker_mg_per_litre_mg_per_litre" []]
        | .accutracePlusButoxybenzeneMgPerLitre none =>
            [.inputFact "f_marker_accutrace_plus_butoxybenzene_mg_per_litre_mg_per_litre" []]
        | .solventYellow124TransitionalArt427_5_1 mgOpt dtOpt =>
            (if dtOpt.isNone then
              [.inputFact "f_marker_solvent_yellow124_transitional_art427_5_1_marking_date" []] else []) ++
            (if mgOpt.isNone then
              [.inputFact "f_marker_solvent_yellow124_transitional_art427_5_1_mg_per_litre" []] else [])
        | .unknown => [.inputFact "f_marker" []]
        | _ => []) ++
        (match f.dieselDye with
        | .solventBlue35OrEquivalentMgPerLitre none =>
            [.inputFact "f_diesel_dye_solvent_blue35_or_equivalent_mg_per_litre_mg_per_litre" []]
        | .unknown => [.inputFact "f_diesel_dye" []]
        | _ => [])
  else []) ++
  (if clock == .needsCertificateEvidence && f.hasIso17025OrProducerCoaPct154_4.isNone then
    [.inputFact "f_has_iso17025_or_producer_coa_pct154_4" []]
  else [])

/-- `Art. 428(1)-(3), 429(1)-(5), 430(1)-(5)` & `HG 1/2016 pct. 154, 156, 157`: Evaluates marking and
    coloring of Art. 355(3)(c) diesel for Art. 399(1)(b) direct exemption (ACCUTRACE PLUS 14 mg ±10%
    or 10.64 mg ±10% butoxybenzene; transitional Solvent Yellow 124 7 mg ±10% strictly before
    1 June 2024; Solvent Blue 35 at 5 mg ±10% -> [4.5, 5.5] mg/L), distinguishing ordinary unmarked
    non-exempt road diesel from Art. 428(3) misuse of marked/colored diesel, checking pre-delivery
    marking only once Art. 399(1)(b) direct-exempt purpose is established, verifying pct. 154(4)
    producer/ISO 17025 CoA and pct. 157(3)-(4) prior customs notice and marking minutes, and
    computing the 2-working-day trader registration deadline within 2025-2032 without aborting
    historical pre-2025 compliance evaluations. -/
def evalArt428To430MarineDieselMarking (f : Art428To430DieselMarkingFacts) :
    Verdict Art428To430DieselMarkingResult :=
  let (clock, due) := registrationClock f
  let answer := fun status =>
    Verdict.value (Art428To430DieselMarkingResult.mk status due clock (art428To430MissingFacts f status clock))
  if f.neutralizingSubstanceOrProcessUsedArt430_5 == some true then
    answer .prohibitedNeutralizationUsedArt430_5
  else
    match f.usePurpose with
    | .unknown =>
        answer .needsEvidence
    | .nonExemptOtherPurposeProhibitedArt428_3 =>
        -- Art. 428(3) prohibits holding/selling/using MARKED & COLORED diesel for other purposes;
        -- ordinary unmarked road diesel is outside Art. 428(3).
        -- Pre-delivery timing does not establish the state at possession, sale or use.
        match f.markedAndColoredAtEventArt428_3 with
        | some true =>
            if (checkMarker f).2.isSome || (checkDye f).2.isSome then .blocked (.conflict 42803 42902)
            else answer .prohibitedUseOutsideArt399_1_bExemptionArt428_3
        | some false =>
            if hasMarkingEvidence f then .blocked (.conflict 42803 42902)
            else answer .notSubjectUnmarkedNonExemptDiesel
        | none => answer .needsEvidence
    | .directExemptNavigationArt399_1_b =>
        if f.markedAndColoredBeforeDeliveryArt428_2 == some false then
          answer .blockedDeliveryBeforeMarkingAndColoringArt428_2
        else if f.substancesBoughtFromRegisteredTraderArt429_5Art430_4 == some false then
          answer .prohibitedUnauthorizedSubstanceOrSupplierArt430_4
        else
          let markerCheck := checkMarker f
          match markerCheck.2 with
          | some errSt => answer errSt
          | none =>
              let dyeCheck := checkDye f
              match dyeCheck.2 with
              | some errSt => answer errSt
              | none =>
                  if f.markedInRoWarehouseUnderFiscalSupervisionAndHomogenizedArt430_1_2 == some false ||
                     f.priorCustomsNoticeAndMarkingMinutesPct157_3_4 == some false then
                    answer .breachWarehouseSupervisionOrHomogenizationArt430_1_2
                  else if f.markedBeforeReleaseForConsumptionPct157_1 == some false ||
                          f.supervisedDedicatedStoragePct157_2 == some false then
                    answer .breachReleaseTimingOrStoragePct157_1_2
                  else if f.strictMarkerDyeUsageRecordsKeptArt430_3 == some false then
                    answer .breachMissingStrictUsageRecordsArt430_3
                  else if f.markedAndColoredBeforeDeliveryArt428_2 == none ||
                          markerCheck.1 != some true ||
                          dyeCheck.1 != some true ||
                          f.markedInRoWarehouseUnderFiscalSupervisionAndHomogenizedArt430_1_2 == none ||
                          f.priorCustomsNoticeAndMarkingMinutesPct157_3_4 == none ||
                          f.substancesBoughtFromRegisteredTraderArt429_5Art430_4 == none ||
                          f.markedBeforeReleaseForConsumptionPct157_1 == none ||
                          f.supervisedDedicatedStoragePct157_2 == none ||
                          f.neutralizingSubstanceOrProcessUsedArt430_5 == none ||
                          f.strictMarkerDyeUsageRecordsKeptArt430_3 == none then
                    answer .needsEvidence
                  else
                    answer .compliantDirectExemptMarkedDieselArt428_430

/-!
## 2. Article 431 — Confiscated & State-Owned Manufactured Tobacco Allocation, Custody & Destruction
Covers `Art. 431(1)-(3)` + `HG 1/2016 pct. 158` + `CPF Art. 75`.
-/

inductive Art431TobaccoCatalogStatus where
  | inOperatorProductCatalogArt431_1_a
  | notInAnyOperatorCatalogArt431_1_b
  | unknown
  deriving Repr, DecidableEq

structure Art431ConfiscatedTobaccoFacts where
  catalogStatus : Art431TobaccoCatalogStatus
  confiscationNoticeDate : Option Day
  operatorPickupDate : Option Day
  operatorCoversCustodyTransportStorageCostArt431_3 : Option Bool
  centralCustomsDestructionApprovalDate : Option Day
  actualDestructionDate : Option Day
  destructionCommissionPresentAndIrreversiblePct158_6_8 : Option Bool
  signedHandoverSealsAndInventoryPct158_4_5 : Option Bool
  destructionApplicationWithSitePct158_7 : Option Bool
  notCollectedThroughDate : Option Day
  deriving Repr, DecidableEq

inductive Art431AllocationRule where
  | handOverInFullToCatalogOperatorArt431_1_a
  | allocateInCustodyByMarketShareToTobaccoWarehousesArt431_1_bPct158_2
  | undeterminedNeedsCatalogStatus
  deriving Repr, DecidableEq

inductive Art431ProcedureComplianceStatus where
  | compliantPickupAndDestructionArt431Pct158
  | compliantPickupAwaitingDestructionApprovalPct158
  | suspendedAuthorizationMissed30WorkingDayPickupPct158_10
  | pickupWindowStillOpenPct158_10
  | breachHandoverDocumentsOrSealsPct158_4_5
  | breachDestructionApplicationPct158_7
  | breachOperatorMustBearCustodyTransportStorageCostArt431_3
  | breachPrematureDestructionBeforeCustomsApprovalPct158_8
  | breachLateOrNonCompliantDestructionPct158_6_8
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art431DeadlineClock where
  | deadlineDetermined
  | receiptDateNotSupplied
  deriving Repr, DecidableEq

structure Art431ConfiscatedTobaccoResult where
  allocationRule : Art431AllocationRule
  complianceStatus : Art431ProcedureComplianceStatus
  pickupDeadline30WorkingDays : Option Day
  destructionDeadline30WorkingDays : Option Day
  pickupDeadlineStatus : Art431DeadlineClock
  destructionDeadlineStatus : Art431DeadlineClock
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art431MissingFacts (f : Art431ConfiscatedTobaccoFacts) (alloc : Art431AllocationRule)
    (status : Art431ProcedureComplianceStatus) : List FactKey :=
  let init : List FactKey :=
    if alloc == .undeterminedNeedsCatalogStatus && f.catalogStatus == .unknown then
      [.inputFact "f_catalog_status" []]
    else []
  if status != .needsEvidence then init
  else
    let step1 := init ++
      (if f.confiscationNoticeDate.isNone then [.inputFact "f_confiscation_notice_date" []] else [])
    if f.notCollectedThroughDate.isSome then step1
    else
      let step2 := step1 ++
        (if f.operatorPickupDate.isNone then [.inputFact "f_operator_pickup_date" []] else []) ++
        (if f.operatorCoversCustodyTransportStorageCostArt431_3.isNone then
          [.inputFact "f_operator_covers_custody_transport_storage_cost_art431_3" []] else [])
      if f.catalogStatus == .unknown || f.operatorPickupDate.isNone then step2
      else
        let step3 := step2 ++
          (if f.signedHandoverSealsAndInventoryPct158_4_5.isNone then
            [.inputFact "f_signed_handover_seals_and_inventory_pct158_4_5" []] else [])
        let step4 :=
          if f.centralCustomsDestructionApprovalDate.isNone then
            [.inputFact "f_central_customs_destruction_approval_date" []]
          else
            (if f.destructionApplicationWithSitePct158_7.isNone then
              [.inputFact "f_destruction_application_with_site_pct158_7" []] else []) ++
            (if f.actualDestructionDate.isNone then [.inputFact "f_actual_destruction_date" []] else []) ++
            (if f.actualDestructionDate.isSome && f.destructionCommissionPresentAndIrreversiblePct158_6_8.isNone then
              [.inputFact "f_destruction_commission_present_and_irreversible_pct158_6_8" []] else [])
        step3 ++ step4

private def eventBefore (event reference : Option Day) : Bool :=
  match event, reference with
  | some d, some start => decide (d < start)
  | _, _ => false

/-- `Art. 431(1)-(3)` & `HG 1/2016 pct. 158`: Allocates confiscated or state-owned manufactured
    tobacco for destruction (full handover for catalogued varieties; market-share custody allocation
    to authorized tobacco warehouses otherwise), enforces operator-funded custody/transport/storage,
    validates chronology (pickup >= notice, approval >= pickup, destruction >= approval per pct. 158(8)),
    supports staged evaluation of compliant pickup before destruction approval, and computes the
    30-working-day pickup deadline (pct. 158(10)) and 30-working-day destruction deadline (pct. 158(8))
    using CPF Art. 75 (2025-2032 guard). -/
def evalArt431ConfiscatedTobaccoDestruction (f : Art431ConfiscatedTobaccoFacts) :
    Verdict Art431ConfiscatedTobaccoResult :=
  -- Check non-adjacent events too, even when an intermediate date was omitted.
  if eventBefore f.operatorPickupDate f.confiscationNoticeDate then
    .blocked (.conflict 43101 43101)
  else if eventBefore f.centralCustomsDestructionApprovalDate f.operatorPickupDate then
    .blocked (.conflict 43102 43102)
  else if eventBefore f.centralCustomsDestructionApprovalDate f.confiscationNoticeDate ||
          eventBefore f.actualDestructionDate f.confiscationNoticeDate ||
          eventBefore f.actualDestructionDate f.operatorPickupDate then
    .blocked (.conflict 43103 43103)
  else if eventBefore f.notCollectedThroughDate f.confiscationNoticeDate ||
          (f.notCollectedThroughDate.isSome && (f.operatorPickupDate.isSome ||
            f.centralCustomsDestructionApprovalDate.isSome || f.actualDestructionDate.isSome)) then
    .blocked (.conflict 43104 43104)
  else
    let alloc : Art431AllocationRule :=
      match f.catalogStatus with
      | .inOperatorProductCatalogArt431_1_a => .handOverInFullToCatalogOperatorArt431_1_a
      | .notInAnyOperatorCatalogArt431_1_b => .allocateInCustodyByMarketShareToTobaccoWarehousesArt431_1_bPct158_2
      | .unknown => .undeterminedNeedsCatalogStatus
    let pickVerdict : Verdict (Option Day) :=
      match f.confiscationNoticeDate with
      | none => .value none
      | some d => Core.Verdict.bind (RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d 30) fun due => .value (some due)
    let destVerdict : Verdict (Option Day) :=
      match f.centralCustomsDestructionApprovalDate with
      | none => .value none
      | some d => Core.Verdict.bind (RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d 30) fun due => .value (some due)
    Core.Verdict.bind pickVerdict fun pickDueOpt =>
      Core.Verdict.bind destVerdict fun destDueOpt =>
        let pickClock : Art431DeadlineClock :=
          if pickDueOpt.isSome then .deadlineDetermined else .receiptDateNotSupplied
        let destClock : Art431DeadlineClock :=
          if destDueOpt.isSome then .deadlineDetermined else .receiptDateNotSupplied
        let answer := fun status =>
          Verdict.value (Art431ConfiscatedTobaccoResult.mk alloc status pickDueOpt destDueOpt
            pickClock destClock (art431MissingFacts f alloc status))
        if eventBefore pickDueOpt f.operatorPickupDate || eventBefore pickDueOpt f.notCollectedThroughDate then
          answer .suspendedAuthorizationMissed30WorkingDayPickupPct158_10
        else if eventBefore f.actualDestructionDate f.centralCustomsDestructionApprovalDate then
          answer .breachPrematureDestructionBeforeCustomsApprovalPct158_8
        else if f.operatorCoversCustodyTransportStorageCostArt431_3 == some false then
          answer .breachOperatorMustBearCustodyTransportStorageCostArt431_3
        else if f.signedHandoverSealsAndInventoryPct158_4_5 == some false then
          answer .breachHandoverDocumentsOrSealsPct158_4_5
        else if f.destructionApplicationWithSitePct158_7 == some false then
          answer .breachDestructionApplicationPct158_7
        else if f.destructionCommissionPresentAndIrreversiblePct158_6_8 == some false ||
                eventBefore destDueOpt f.actualDestructionDate then
          answer .breachLateOrNonCompliantDestructionPct158_6_8
        else if f.notCollectedThroughDate.isSome && pickDueOpt.isSome then
          answer .pickupWindowStillOpenPct158_10
        else if f.catalogStatus == .unknown || pickDueOpt.isNone || f.operatorPickupDate.isNone ||
                f.operatorCoversCustodyTransportStorageCostArt431_3.isNone ||
                f.signedHandoverSealsAndInventoryPct158_4_5.isNone then
          answer .needsEvidence
        else if f.centralCustomsDestructionApprovalDate.isNone && f.actualDestructionDate.isNone &&
                f.destructionCommissionPresentAndIrreversiblePct158_6_8.isNone then
          answer .compliantPickupAwaitingDestructionApprovalPct158
        else if destDueOpt.isNone || f.actualDestructionDate.isNone ||
                f.destructionApplicationWithSitePct158_7.isNone ||
                f.destructionCommissionPresentAndIrreversiblePct158_6_8.isNone then
          answer .needsEvidence
        else
          answer .compliantPickupAndDestructionArt431Pct158

/-!
## 3. Articles 432, 433 & 434 — Controls, >15-Day Payment Delay Suspension & Petrol/Diesel Border Imports
Covers `Art. 432(1)-(2)`, `Art. 433`, `Art. 434` + `HG 1/2016 pct. 159`.
-/

inductive Art432To434Track where
  | exciseControlAcceptanceArt432
      (operatorAcceptsJointOrderAuthorityControls : Option Bool)
      (hgFiscalSupervisionMeasuresObserved : Option Bool)
  | excisePaymentDelaySuspensionArt433
      (daysPastLegalDueDate : Option Nat)
      (cleanCpf158CertificateOrGuaranteeReplenishedPct159_3 : Option Bool)
  | petrolDieselBorderImportArt434
      (importAtAvrDesignatedBorderCustomsOffice : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art432To434Facts where
  track : Art432To434Track
  deriving Repr, DecidableEq

inductive Art432To434OutcomeStatus where
  | compliantControlsAndSupervisionArt432
  | breachRefusedControlsOrSupervisionArt432
  | noSuspensionArrearsNotOver15DaysArt433
  | authorizationSuspendedUntilArrearsPaidArt433
  | suspensionLiftedCertificateOrGuaranteeReplenishedPct159_3
  | compliantBorderCustomsImportArt434
  | blockedMustImportPetrolDieselViaAvrBorderOfficeArt434
  | needsEvidence
  deriving Repr, DecidableEq

structure Art432To434Result where
  outcomeStatus : Art432To434OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art432To434MissingFacts (f : Art432To434Facts) (status : Art432To434OutcomeStatus) :
    List FactKey :=
  if status != .needsEvidence then []
  else
    match f.track with
    | .unknown => [.inputFact "f_track" []]
    | .exciseControlAcceptanceArt432 accOpt supvOpt =>
        (if accOpt.isNone then
          [.inputFact "f_track_excise_control_acceptance_art432_operator_accepts_joint_order_authority_controls" []]
        else []) ++
        (if supvOpt.isNone then
          [.inputFact "f_track_excise_control_acceptance_art432_hg_fiscal_supervision_measures_observed" []]
        else [])
    | .excisePaymentDelaySuspensionArt433 daysOpt liftOpt =>
        if daysOpt.isNone then
          [.inputFact "f_track_excise_payment_delay_suspension_art433_days_past_legal_due_date" []]
        else if liftOpt.isNone then
          [.inputFact "f_track_excise_payment_delay_suspension_art433_clean_cpf158_certificate_or_guarantee_replenished_pct159_3" []]
        else []
    | .petrolDieselBorderImportArt434 borderOpt =>
        if borderOpt.isNone then
          [.inputFact "f_track_petrol_diesel_border_import_art434_import_at_avr_designated_border_customs_office" []]
        else []

/-- `Art. 432(1)-(2), 433, 434` & `HG 1/2016 pct. 159`: Evaluates mandatory acceptance of excise
    controls and fiscal supervision (Art. 432), authorization suspension for excise payment delays
    strictly > 15 days continuing until arrears are cleared via CPF Art. 158 certificate or guarantee
    replenishment (Art. 433, pct. 159(3)), and mandatory AVR-designated border customs office routing
    for petrol and diesel imports (Art. 434). -/
def evalArt432To434ControlsSuspensionAndFuelImport (f : Art432To434Facts) :
    Verdict Art432To434Result :=
  let status : Art432To434OutcomeStatus :=
    match f.track with
    | .unknown => .needsEvidence
    | .exciseControlAcceptanceArt432 accOpt supvOpt =>
        if accOpt == some false || supvOpt == some false then
          .breachRefusedControlsOrSupervisionArt432
        else if accOpt == some true && supvOpt == some true then
          .compliantControlsAndSupervisionArt432
        else
          .needsEvidence
    | .excisePaymentDelaySuspensionArt433 daysOpt liftOpt =>
        match daysOpt with
        | none => .needsEvidence
        | some d =>
            if d ≤ 15 then .noSuspensionArrearsNotOver15DaysArt433
            else
              match liftOpt with
              | some true => .suspensionLiftedCertificateOrGuaranteeReplenishedPct159_3
              | some false => .authorizationSuspendedUntilArrearsPaidArt433
              | none => .needsEvidence
    | .petrolDieselBorderImportArt434 borderOpt =>
        match borderOpt with
        | some true => .compliantBorderCustomsImportArt434
        | some false => .blockedMustImportPetrolDieselViaAvrBorderOfficeArt434
        | none => .needsEvidence
  .value ⟨status, art432To434MissingFacts f status⟩

/-!
## 4. Article 436 — Mandatory Bank Settlements & Retail/Compensation Exceptions
Covers `Art. 436(1)-(2)`.
-/

inductive Art436TransactionKind where
  | standardWholesaleBetweenExciseOperatorsArt436_1
      (settledEntirelyViaBanks : Option Bool)
  | retailSaleArt436_2_a
  | deliveryToRetailOperatorArt436_2_b
  | specialActBudgetCompensationArt436_2_c
      (includesExciseAmounts : Option Bool)
      (specialActAllowsExciseOffset : Option Bool)
      (excisePaymentToStateBudgetProved : Option Bool)
  | imiInterOperatorCompensationArt436_2_d
      (includesExciseAmounts : Option Bool)
      (excisePaymentToStateBudgetProved : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art436SettlementFacts where
  transactionKind : Art436TransactionKind
  deriving Repr, DecidableEq

inductive Art436SettlementStatus where
  | compliantBankSettlementArt436_1
  | breachMustSettleEntirelyThroughBanksArt436_1
  | exemptFromBankRuleRetailArt436_2_a_b
  | compliantCompensationExceptionArt436_2_c_d
  | prohibitedExciseOffsetWithoutSpecialActOrPaymentProofArt436_2_c_d
  | needsEvidence
  deriving Repr, DecidableEq

structure Art436SettlementResult where
  settlementStatus : Art436SettlementStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art436MissingFacts (f : Art436SettlementFacts) (status : Art436SettlementStatus) :
    List FactKey :=
  if status != .needsEvidence then []
  else
    match f.transactionKind with
    | .unknown => [.inputFact "f_transaction_kind" []]
    | .standardWholesaleBetweenExciseOperatorsArt436_1 bankOpt =>
        if bankOpt.isNone then
          [.inputFact "f_transaction_kind_standard_wholesale_between_excise_operators_art436_1_settled_entirely_via_banks" []]
        else []
    | .specialActBudgetCompensationArt436_2_c excOpt actOpt paidOpt =>
        (if excOpt.isNone then
          [.inputFact "f_transaction_kind_special_act_budget_compensation_art436_2_c_includes_excise_amounts" []]
        else []) ++
        (if excOpt == some true then
          (if actOpt.isNone then
            [.inputFact "f_transaction_kind_special_act_budget_compensation_art436_2_c_special_act_allows_excise_offset" []]
          else []) ++
          (if paidOpt.isNone then
            [.inputFact "f_transaction_kind_special_act_budget_compensation_art436_2_c_excise_payment_to_state_budget_proved" []]
          else [])
        else [])
    | .imiInterOperatorCompensationArt436_2_d excOpt paidOpt =>
        (if excOpt.isNone then
          [.inputFact "f_transaction_kind_imi_inter_operator_compensation_art436_2_d_includes_excise_amounts" []]
        else []) ++
        (if excOpt == some true && paidOpt.isNone then
          [.inputFact "f_transaction_kind_imi_inter_operator_compensation_art436_2_d_excise_payment_to_state_budget_proved" []]
        else [])
    | _ => []

/-- `Art. 436(1)-(2)`: Enforces full settlement via banking institutions between excise-paying
    operators and business buyers, applies the retail and sales-to-retail exceptions, and enforces
    the restriction against offsetting excise amounts in special-act or IMI compensations without
    both express permission and payment proof for (c), or payment proof alone for (d). -/
def evalArt436ExciseBankSettlement (f : Art436SettlementFacts) : Verdict Art436SettlementResult :=
  let status : Art436SettlementStatus :=
    match f.transactionKind with
    | .unknown => .needsEvidence
    | .retailSaleArt436_2_a | .deliveryToRetailOperatorArt436_2_b => .exemptFromBankRuleRetailArt436_2_a_b
    | .standardWholesaleBetweenExciseOperatorsArt436_1 bankOpt =>
        match bankOpt with
        | some true => .compliantBankSettlementArt436_1
        | some false => .breachMustSettleEntirelyThroughBanksArt436_1
        | none => .needsEvidence
    | .specialActBudgetCompensationArt436_2_c excOpt actOpt paidOpt =>
        match excOpt with
        | some false => .compliantCompensationExceptionArt436_2_c_d
        | none => .needsEvidence
        | some true =>
            -- The statutory ban is triggered by either negative condition (Art. 436(2)(c)).
            if actOpt == some false || paidOpt == some false then
              .prohibitedExciseOffsetWithoutSpecialActOrPaymentProofArt436_2_c_d
            else if actOpt == some true && paidOpt == some true then
              .compliantCompensationExceptionArt436_2_c_d
            else
              .needsEvidence
    | .imiInterOperatorCompensationArt436_2_d excOpt paidOpt =>
        match excOpt with
        | some false => .compliantCompensationExceptionArt436_2_c_d
        | none => .needsEvidence
        | some true =>
            match paidOpt with
            | some true => .compliantCompensationExceptionArt436_2_c_d
            | some false => .prohibitedExciseOffsetWithoutSpecialActOrPaymentProofArt436_2_c_d
            | none => .needsEvidence
  .value ⟨status, art436MissingFacts f status⟩

/-!
## 5. Article 437 — Disposal of State-Owned or Forced-Execution Excisable Goods
Covers `Art. 437(1)-(5)`.
-/

inductive Art437ProductCategory where
  | ethylAlcoholBeveragesOrEnergyProductsArt437
  | manufacturedTobaccoGovernedByArt431
  | unknown
  deriving Repr, DecidableEq

inductive Art437OwnershipRegime where
  | statePrivatePropertyArt437
  | forcedExecutionDebtorPropertyArt437
  | unknown
  deriving Repr, DecidableEq

inductive Art437ProductMarketability where
  | meetsLegalMarketingConditionsArt437_2
  | failsLegalMarketingConditionsArt437_1
  | cannotBeDisposedMustDestroyArt437_4
  | unknown
  deriving Repr, DecidableEq

inductive Art437BuyerCategory where
  | productionFiscalWarehouseForProcessingOnly
  | commercialTraderOperator
  | otherIneligibleBuyer
  | unknown
  deriving Repr, DecidableEq

inductive Art437InvoicePricing where
  | invoiceExcludesExciseArt437_1
  | invoiceIncludesExciseArt437_2
  | noInvoiceOrWrongTaxTreatment
  | unknown
  deriving Repr, DecidableEq

structure Art437DisposalFacts where
  productCategory : Art437ProductCategory
  ownershipRegime : Art437OwnershipRegime
  marketability : Art437ProductMarketability
  buyerCategory : Art437BuyerCategory
  invoicePricing : Art437InvoicePricing
  buyerMeetsStatutoryAndNormConditionsArt437_5 : Option Bool
  deriving Repr, DecidableEq

inductive Art437DisposalStatus where
  | compliantProcessingDisposalToProdWarehouseExclExciseArt437_1
  | compliantCommercialDisposalToTraderInclExciseArt437_2
  | mustDestroyUnderStatePropertyRegulationsArt437_4
  | outsideArt437_4MandatoryDestructionDebtorOwnedGoods
  | excludedManufacturedTobaccoGovernedByArt431
  | debtorTobaccoOutsideArt437NoConfiscationEstablished
  | blockedWrongBuyerOrWrongInvoicePricingArt437_1_2
  | blockedBuyerFailsStatutoryConditionsArt437_5
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art437Section16Scope where
  | excludedFromSection16Art437_3
  | notApplicableDestructionOnly
  | notApplicableExcludedOrUnlawful
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art437DisposalResult where
  disposalStatus : Art437DisposalStatus
  section16MovementScope : Art437Section16Scope
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art437MissingFacts (f : Art437DisposalFacts) (status : Art437DisposalStatus) :
    List FactKey :=
  if status != .needsEvidence then []
  else if f.productCategory == .unknown then [.inputFact "f_product_category" []]
  else if f.ownershipRegime == .unknown then [.inputFact "f_ownership_regime" []]
  else
    match f.marketability with
    | .failsLegalMarketingConditionsArt437_1 | .meetsLegalMarketingConditionsArt437_2 =>
        (if f.buyerCategory == .unknown then [.inputFact "f_buyer_category" []] else []) ++
        (if f.invoicePricing == .unknown then [.inputFact "f_invoice_pricing" []] else []) ++
        (if f.buyerMeetsStatutoryAndNormConditionsArt437_5.isNone then
          [.inputFact "f_buyer_meets_statutory_and_norm_conditions_art437_5" []] else [])
    | _ => [.inputFact "f_marketability" []]

/-- `Art. 437(1)-(5)`: Evaluates disposal of state-owned or forced-execution ethyl alcohol, alcoholic
    beverages, and energy products (excluding manufactured tobacco, which is governed strictly by
    Art. 431 destruction): non-marketable -> production fiscal warehouse for processing only with
    excise-exclusive invoice (Art. 437(1)); marketable -> commercial traders ONLY with excise-inclusive
    invoice (Art. 437(2)); undisposable state-owned goods -> destruction (Art. 437(4)); acquirer
    eligibility under Art. 437(5); Section 16 exclusion (Art. 437(3)) certified ONLY on lawful disposals. -/
def evalArt437StatePropertyAndEnforcementDisposal (f : Art437DisposalFacts) :
    Verdict Art437DisposalResult :=
  let (status, scope) : Art437DisposalStatus × Art437Section16Scope :=
    match f.productCategory with
    | .manufacturedTobaccoGovernedByArt431 =>
        match f.ownershipRegime with
        | .statePrivatePropertyArt437 =>
            (.excludedManufacturedTobaccoGovernedByArt431, .notApplicableExcludedOrUnlawful)
        | .forcedExecutionDebtorPropertyArt437 =>
            (.debtorTobaccoOutsideArt437NoConfiscationEstablished, .notApplicableExcludedOrUnlawful)
        | .unknown => (.needsEvidence, .undeterminedNeedsEvidence)
    | .unknown => (.needsEvidence, .undeterminedNeedsEvidence)
    | .ethylAlcoholBeveragesOrEnergyProductsArt437 =>
        if f.ownershipRegime == .unknown then (.needsEvidence, .undeterminedNeedsEvidence)
        else match f.marketability with
        | .cannotBeDisposedMustDestroyArt437_4 =>
            match f.ownershipRegime with
            | .statePrivatePropertyArt437 =>
                (.mustDestroyUnderStatePropertyRegulationsArt437_4, .notApplicableDestructionOnly)
            | .forcedExecutionDebtorPropertyArt437 =>
                (.outsideArt437_4MandatoryDestructionDebtorOwnedGoods, .notApplicableExcludedOrUnlawful)
            | .unknown => (.needsEvidence, .undeterminedNeedsEvidence)
        | .unknown => (.needsEvidence, .undeterminedNeedsEvidence)
        | .failsLegalMarketingConditionsArt437_1 =>
            if f.buyerMeetsStatutoryAndNormConditionsArt437_5 == some false then
              (.blockedBuyerFailsStatutoryConditionsArt437_5, .notApplicableExcludedOrUnlawful)
            else if f.buyerCategory == .commercialTraderOperator ||
                    f.buyerCategory == .otherIneligibleBuyer ||
                    f.invoicePricing == .invoiceIncludesExciseArt437_2 ||
                    f.invoicePricing == .noInvoiceOrWrongTaxTreatment then
              (.blockedWrongBuyerOrWrongInvoicePricingArt437_1_2, .notApplicableExcludedOrUnlawful)
            else if f.buyerCategory == .productionFiscalWarehouseForProcessingOnly &&
                    f.invoicePricing == .invoiceExcludesExciseArt437_1 &&
                    f.buyerMeetsStatutoryAndNormConditionsArt437_5 == some true then
              (.compliantProcessingDisposalToProdWarehouseExclExciseArt437_1, .excludedFromSection16Art437_3)
            else (.needsEvidence, .undeterminedNeedsEvidence)
        | .meetsLegalMarketingConditionsArt437_2 =>
            if f.buyerMeetsStatutoryAndNormConditionsArt437_5 == some false then
              (.blockedBuyerFailsStatutoryConditionsArt437_5, .notApplicableExcludedOrUnlawful)
            else if f.buyerCategory == .productionFiscalWarehouseForProcessingOnly ||
                    f.buyerCategory == .otherIneligibleBuyer ||
                    f.invoicePricing == .invoiceExcludesExciseArt437_1 ||
                    f.invoicePricing == .noInvoiceOrWrongTaxTreatment then
              (.blockedWrongBuyerOrWrongInvoicePricingArt437_1_2, .notApplicableExcludedOrUnlawful)
            else if f.buyerCategory == .commercialTraderOperator &&
                    f.invoicePricing == .invoiceIncludesExciseArt437_2 &&
                    f.buyerMeetsStatutoryAndNormConditionsArt437_5 == some true then
              (.compliantCommercialDisposalToTraderInclExciseArt437_2, .excludedFromSection16Art437_3)
            else (.needsEvidence, .undeterminedNeedsEvidence)
  .value ⟨status, scope, art437MissingFacts f status⟩

/-!
## 6. Article 438 — Disposal of Excisable Goods Owned by Operators in Bankruptcy (Law 85/2014)
Covers `Art. 438(1)-(3)`.
-/

structure Art438BankruptcyDisposalFacts where
  ownerInBankruptcyUnderLaw85_2014 : Option Bool
  meetsLegalMarketingConditions : Option Bool
  disposedToAuthorizedWarehousekeeperForProcessingOnlyArt438_2 : Option Bool
  deliveredUnderFiscalSupervisionWithArt319InvoiceArt438_3 : Option Bool
  deriving Repr, DecidableEq

inductive Art438DisposalStatus where
  | compliantNonMarketableProcessingToWarehouseArt438_2_3
  | marketableBankruptcyGoodsOutsideArt438_2Restriction
  | blockedNonMarketableMustGoToAuthorizedWarehouseForProcessingArt438_2
  | breachMissingFiscalSupervisionOrArt319InvoiceArt438_3
  | notApplicableOutsideLaw85_2014Bankruptcy
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art438Section16Scope where
  | excludedFromSection16Art438_1
  | checkOtherMovementRulesOutsideArt438
  | bankruptcyMovementExcludedSalePending
  | notApplicableBlockedOrBreachDisposal
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art438BankruptcyDisposalResult where
  disposalStatus : Art438DisposalStatus
  section16MovementScope : Art438Section16Scope
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art438MissingFacts (f : Art438BankruptcyDisposalFacts) (status : Art438DisposalStatus) :
    List FactKey :=
  if status != .needsEvidence then []
  else if f.ownerInBankruptcyUnderLaw85_2014 != some true then
    if f.ownerInBankruptcyUnderLaw85_2014.isNone then
      [.inputFact "f_owner_in_bankruptcy_under_law85_2014" []]
    else []
  else if f.meetsLegalMarketingConditions != some false then
    if f.meetsLegalMarketingConditions.isNone then
      [.inputFact "f_meets_legal_marketing_conditions" []]
    else []
  else
    (if f.disposedToAuthorizedWarehousekeeperForProcessingOnlyArt438_2.isNone then
      [.inputFact "f_disposed_to_authorized_warehousekeeper_for_processing_only_art438_2" []] else []) ++
    (if f.deliveredUnderFiscalSupervisionWithArt319InvoiceArt438_3.isNone then
      [.inputFact "f_delivered_under_fiscal_supervision_with_art319_invoice_art438_3" []] else [])

/-- `Art. 438(1)-(3)`: Separates movement of goods owned by operators in bankruptcy
    proceedings under Law 85/2014 (outside Section 16 per Art. 438(1)) from sale conditions, restricts disposal of non-marketable
    goods strictly to authorized warehousekeepers for processing only (Art. 438(2)), and mandates
    delivery under fiscal supervision with an Art. 319 compliant invoice (Art. 438(3)). -/
def evalArt438BankruptcyExciseDisposal (f : Art438BankruptcyDisposalFacts) :
    Verdict Art438BankruptcyDisposalResult :=
  let (status, scope) : Art438DisposalStatus × Art438Section16Scope :=
    match f.ownerInBankruptcyUnderLaw85_2014 with
    | some false => (.notApplicableOutsideLaw85_2014Bankruptcy, .checkOtherMovementRulesOutsideArt438)
    | none => (.needsEvidence, .undeterminedNeedsEvidence)
    | some true =>
        match f.meetsLegalMarketingConditions with
        | some true => (.marketableBankruptcyGoodsOutsideArt438_2Restriction, .excludedFromSection16Art438_1)
        | none => (.needsEvidence, .bankruptcyMovementExcludedSalePending)
        | some false =>
            if f.disposedToAuthorizedWarehousekeeperForProcessingOnlyArt438_2 == some false then
              (.blockedNonMarketableMustGoToAuthorizedWarehouseForProcessingArt438_2,
               .notApplicableBlockedOrBreachDisposal)
            else if f.deliveredUnderFiscalSupervisionWithArt319InvoiceArt438_3 == some false then
              (.breachMissingFiscalSupervisionOrArt319InvoiceArt438_3,
               .notApplicableBlockedOrBreachDisposal)
            else if f.disposedToAuthorizedWarehousekeeperForProcessingOnlyArt438_2 == some true &&
                    f.deliveredUnderFiscalSupervisionWithArt319InvoiceArt438_3 == some true then
              (.compliantNonMarketableProcessingToWarehouseArt438_2_3, .excludedFromSection16Art438_1)
            else
              (.needsEvidence, .bankruptcyMovementExcludedSalePending)
  .value ⟨status, scope, art438MissingFacts f status⟩

/-!
## 7. Universal Lean Kernel Proofs (`∀`) & Concrete Regressions
-/

/-- **U1 (`Art. 430(5)`)**: Using any neutralizing substance or process on marked diesel is
    universally prohibited under Art. 430(5). -/
theorem art430_5_diesel_neutralization_prohibited
    (u : Art428UsePurpose) (del supv notice reg coa rec : Option Bool)
    (mk : Art426MarkerMeasurement) (dy : Art426DyeMeasurement) (event release storage : Option Bool) :
    evalArt428To430MarineDieselMarking
        ⟨u, del, mk, dy, supv, notice, reg, coa, some true, rec, none, event, release, storage⟩ =
      .value ⟨.prohibitedNeutralizationUsedArt430_5, none, .noApplicationDate, []⟩ := by
  rfl

/-- **U2 (`Art. 429(4)`)**: Exact diesel Solvent Blue 35 boundaries `[4.5, 5.5]` mg/L (`5 mg ± 10%`)
    are kernel-verified (distinct from fuel oil's `25 mg ± 10%`). -/
theorem art429_4_diesel_dye_bounds :
    isDieselSolventBlue35Compliant ((9 : Rat) / 2) = true ∧
    isDieselSolventBlue35Compliant ((11 : Rat) / 2) = true ∧
    isDieselSolventBlue35Compliant ((44 : Rat) / 10) = false ∧
    isDieselSolventBlue35Compliant ((56 : Rat) / 10) = false := by
  decide +kernel

/-- **U3 (`Art. 433`)**: Payment delay `≤ 15` days universally does NOT trigger Art. 433 authorization
    suspension, while delay `> 15` days suspends authorization when arrears are not cleared via pct. 159(3),
    and requests evidence when clearance status is omitted. -/
theorem art433_15_day_suspension_threshold (d : Nat) :
    (d ≤ 15 →
      evalArt432To434ControlsSuspensionAndFuelImport
        ⟨.excisePaymentDelaySuspensionArt433 (some d) (some false)⟩ =
        .value ⟨.noSuspensionArrearsNotOver15DaysArt433, []⟩) ∧
    (d > 15 →
      evalArt432To434ControlsSuspensionAndFuelImport
        ⟨.excisePaymentDelaySuspensionArt433 (some d) (some false)⟩ =
        .value ⟨.authorizationSuspendedUntilArrearsPaidArt433, []⟩) ∧
    (d > 15 →
      evalArt432To434ControlsSuspensionAndFuelImport
        ⟨.excisePaymentDelaySuspensionArt433 (some d) none⟩ =
        .value ⟨.needsEvidence,
          [.inputFact "f_track_excise_payment_delay_suspension_art433_clean_cpf158_certificate_or_guarantee_replenished_pct159_3" []]⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    simp [evalArt432To434ControlsSuspensionAndFuelImport, art432To434MissingFacts, hle]
  · intro hgt
    have hnot : ¬(d ≤ 15) := Nat.not_le.mpr hgt
    simp [evalArt432To434ControlsSuspensionAndFuelImport, art432To434MissingFacts, hnot]
  · intro hgt
    have hnot : ¬(d ≤ 15) := Nat.not_le.mpr hgt
    simp [evalArt432To434ControlsSuspensionAndFuelImport, art432To434MissingFacts, hnot]

/-- For an excise-inclusive special-act offset neither positive fact alone is sufficient. -/
theorem art436_budget_offset_requires_both (act paid : Option Bool) :
    evalArt436ExciseBankSettlement ⟨.specialActBudgetCompensationArt436_2_c (some true) act paid⟩ =
      .value ⟨.compliantCompensationExceptionArt436_2_c_d, []⟩ ↔ act = some true ∧ paid = some true := by
  cases act with
  | none => cases paid with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel
  | some a =>
    cases paid with
    | none => cases a <;> decide +kernel
    | some b => cases a <;> cases b <;> decide +kernel

/-- **U4 (`Art. 436(2)(d)`)**: In IMI inter-operator compensations, offsetting excise amounts without
    proof of state-budget excise payment is universally prohibited. -/
theorem art436_2_d_imi_excise_offset_requires_payment_proof :
    evalArt436ExciseBankSettlement
      ⟨.imiInterOperatorCompensationArt436_2_d (some true) (some false)⟩ =
      .value ⟨.prohibitedExciseOffsetWithoutSpecialActOrPaymentProofArt436_2_c_d, []⟩ := by
  rfl

/-- **U5 (`Art. 437(3)-(4)`)**: Undisposable state-owned alcohol/energy goods must be destroyed under
    Art. 437(4), while confiscated manufactured tobacco is universally excluded to Art. 431. -/
theorem art437_4_undisposable_must_destroy
    (b : Art437BuyerCategory) (inv : Art437InvoicePricing) (cond : Option Bool) :
    evalArt437StatePropertyAndEnforcementDisposal
      ⟨.ethylAlcoholBeveragesOrEnergyProductsArt437, .statePrivatePropertyArt437,
       .cannotBeDisposedMustDestroyArt437_4, b, inv, cond⟩ =
      .value ⟨.mustDestroyUnderStatePropertyRegulationsArt437_4, .notApplicableDestructionOnly, []⟩ := by
  rfl

theorem art437_excludes_manufactured_tobacco_to_art431
    (m : Art437ProductMarketability)
    (b : Art437BuyerCategory) (inv : Art437InvoicePricing) (cond : Option Bool) :
    evalArt437StatePropertyAndEnforcementDisposal
      ⟨.manufacturedTobaccoGovernedByArt431, .statePrivatePropertyArt437, m, b, inv, cond⟩ =
      .value ⟨.excludedManufacturedTobaccoGovernedByArt431, .notApplicableExcludedOrUnlawful, []⟩ := by
  rfl

/-- **U6 (`Art. 438(1)-(2)`)**: Non-marketable excisable goods owned by a bankrupt operator under
    Law 85/2014 cannot be sold outside authorized warehousekeepers for processing (the movement
    exception does not authorize an unlawful disposal). -/
theorem art438_2_bankrupt_non_marketable_processing_only (supvOpt : Option Bool) :
    evalArt438BankruptcyExciseDisposal ⟨some true, some false, some false, supvOpt⟩ =
      .value ⟨.blockedNonMarketableMustGoToAuthorizedWarehouseForProcessingArt438_2,
              .notApplicableBlockedOrBreachDisposal, []⟩ := by
  rfl

/-- Kernel-checked concrete regressions covering all core rules and audit #11 counterexamples. -/
theorem art428_438_checks :
    -- 1. Art. 428-430: compliant marine diesel; unmarked non-exempt road diesel NOT prohibited; pre-2025 app date does NOT crash
    (evalArt428To430MarineDieselMarking
      ⟨.directExemptNavigationArt399_1_b, some true,
       .accutracePlusMarkerMgPerLitre (some (14 : Rat)),
       .solventBlue35OrEquivalentMgPerLitre (some (5 : Rat)),
       some true, some true, some true, some true, some false, some true, some (ymd 2026 5 29), none, some true, some true⟩ =
      .value ⟨.compliantDirectExemptMarkedDieselArt428_430, some (ymd 2026 6 3), .deadlineDetermined, []⟩) ∧
    (evalArt428To430MarineDieselMarking
      ⟨.nonExemptOtherPurposeProhibitedArt428_3, some false, .unknown, .unknown,
       none, none, none, none, none, none, none, some false, none, none⟩ =
      .value ⟨.notSubjectUnmarkedNonExemptDiesel, none, .noApplicationDate, []⟩) ∧
    (evalArt428To430MarineDieselMarking
      ⟨.directExemptNavigationArt399_1_b, some true,
       .solventYellow124TransitionalArt427_5_1 (some (7 : Rat)) (some (ymd 2024 5 20)),
       .solventBlue35OrEquivalentMgPerLitre (some (5 : Rat)),
       some true, some true, some true, some true, some false, some true, some (ymd 2024 5 15), none, some true, some true⟩ =
      .value ⟨.compliantDirectExemptMarkedDieselArt428_430, none, .outsideWorkingDayCalendar, []⟩) ∧
    -- 2. Art. 431 / HG pct. 158: missed pickup suspended; pickup before notice blocked; destruction before approval breached; staged pickup compliant
    (evalArt431ConfiscatedTobaccoDestruction
      ⟨.notInAnyOperatorCatalogArt431_1_b, some (ymd 2026 6 2), some (ymd 2026 7 15),
       some true, none, none, none, some true, none, none⟩ =
      .value ⟨.allocateInCustodyByMarketShareToTobaccoWarehousesArt431_1_bPct158_2,
              .suspendedAuthorizationMissed30WorkingDayPickupPct158_10,
              some (ymd 2026 7 14), none, .deadlineDetermined, .receiptDateNotSupplied, []⟩) ∧
    (evalArt431ConfiscatedTobaccoDestruction
      ⟨.inOperatorProductCatalogArt431_1_a, some (ymd 2026 6 2), some (ymd 2026 5 1),
       some true, some (ymd 2026 6 15), some (ymd 2026 6 20), some true, some true, none, none⟩ =
      .blocked (.conflict 43101 43101)) ∧
    (evalArt431ConfiscatedTobaccoDestruction
      ⟨.inOperatorProductCatalogArt431_1_a, some (ymd 2026 6 2), some (ymd 2026 6 10),
       some true, some (ymd 2026 6 15), some (ymd 2026 6 12), some true, some true, none, none⟩ =
      .value ⟨.handOverInFullToCatalogOperatorArt431_1_a,
              .breachPrematureDestructionBeforeCustomsApprovalPct158_8,
              some (ymd 2026 7 14), some (ymd 2026 7 27), .deadlineDetermined, .deadlineDetermined, []⟩) ∧
    (evalArt431ConfiscatedTobaccoDestruction
      ⟨.inOperatorProductCatalogArt431_1_a, some (ymd 2026 6 2), some (ymd 2026 6 10),
       some true, none, none, none, some true, none, none⟩ =
      .value ⟨.handOverInFullToCatalogOperatorArt431_1_a,
              .compliantPickupAwaitingDestructionApprovalPct158,
              some (ymd 2026 7 14), none, .deadlineDetermined, .receiptDateNotSupplied, []⟩) ∧
    -- 3. Art. 433 & 434: >15 days with lift=none -> needsEvidence; petrol/diesel import outside AVR border office -> blocked
    (evalArt432To434ControlsSuspensionAndFuelImport
      ⟨.excisePaymentDelaySuspensionArt433 (some 20) none⟩ =
      .value ⟨.needsEvidence,
        [.inputFact "f_track_excise_payment_delay_suspension_art433_clean_cpf158_certificate_or_guarantee_replenished_pct159_3" []]⟩) ∧
    (evalArt432To434ControlsSuspensionAndFuelImport
      ⟨.petrolDieselBorderImportArt434 (some false)⟩ =
      .value ⟨.blockedMustImportPetrolDieselViaAvrBorderOfficeArt434, []⟩) ∧
    -- 4. Art. 437: non-marketable alcohol to prod warehouse compliant; Art. 437(2) rejects processing warehouse; debtor-owned not Art. 437(4)
    (evalArt437StatePropertyAndEnforcementDisposal
      ⟨.ethylAlcoholBeveragesOrEnergyProductsArt437, .statePrivatePropertyArt437,
       .failsLegalMarketingConditionsArt437_1, .productionFiscalWarehouseForProcessingOnly,
       .invoiceExcludesExciseArt437_1, some true⟩ =
      .value ⟨.compliantProcessingDisposalToProdWarehouseExclExciseArt437_1,
              .excludedFromSection16Art437_3, []⟩) ∧
    (evalArt437StatePropertyAndEnforcementDisposal
      ⟨.ethylAlcoholBeveragesOrEnergyProductsArt437, .statePrivatePropertyArt437,
       .meetsLegalMarketingConditionsArt437_2, .productionFiscalWarehouseForProcessingOnly,
       .invoiceIncludesExciseArt437_2, some true⟩ =
      .value ⟨.blockedWrongBuyerOrWrongInvoicePricingArt437_1_2,
              .notApplicableExcludedOrUnlawful, []⟩) ∧
    -- 5. Art. 438(1)-(3): bankrupt non-marketable goods to warehouse for processing under supervision + Art. 319 invoice -> compliant
    (evalArt438BankruptcyExciseDisposal ⟨some true, some false, some true, some true⟩ =
      .value ⟨.compliantNonMarketableProcessingToWarehouseArt438_2_3,
              .excludedFromSection16Art438_1, []⟩) := by
  decide +kernel

theorem art428_438_missing_facts_checks :
    (match evalArt428To430MarineDieselMarking
      ⟨.nonExemptOtherPurposeProhibitedArt428_3, none, .unknown, .unknown,
       none, none, none, none, none, none, some (ymd 2026 5 29), none, none, none⟩ with
    | .value r => r.registrationClock == .needsCertificateEvidence &&
        r.missingFacts ==
          [.inputFact "f_marked_and_colored_at_event_art428_3" [],
           .inputFact "f_has_iso17025_or_producer_coa_pct154_4" []]
    | _ => false) = true ∧
    (match evalArt431ConfiscatedTobaccoDestruction
      ⟨.inOperatorProductCatalogArt431_1_a, some (ymd 2026 6 2), some (ymd 2026 6 10),
       some true, some (ymd 2026 6 15), none, none, some true, none, none⟩ with
    | .value r => r.pickupDeadlineStatus == .deadlineDetermined &&
        r.destructionDeadlineStatus == .deadlineDetermined &&
        r.missingFacts ==
          [.inputFact "f_destruction_application_with_site_pct158_7" [],
           .inputFact "f_actual_destruction_date" []]
    | _ => false) = true ∧
    (match evalArt431ConfiscatedTobaccoDestruction
      ⟨.inOperatorProductCatalogArt431_1_a, some (ymd 2026 6 2), some (ymd 2026 6 10),
       none, none, none, none, some true, none, none⟩ with
    | .value r => r.complianceStatus == .needsEvidence &&
        r.missingFacts ==
          [.inputFact "f_operator_covers_custody_transport_storage_cost_art431_3" [],
           .inputFact "f_central_customs_destruction_approval_date" []]
    | _ => false) = true ∧
    (match evalArt438BankruptcyExciseDisposal ⟨some true, some false, none, none⟩ with
    | .value r => r.section16MovementScope == .bankruptcyMovementExcludedSalePending &&
        r.missingFacts ==
          [.inputFact "f_disposed_to_authorized_warehousekeeper_for_processing_only_art438_2" [],
           .inputFact "f_delivered_under_fiscal_supervision_with_art319_invoice_art438_3" []]
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art428_438
