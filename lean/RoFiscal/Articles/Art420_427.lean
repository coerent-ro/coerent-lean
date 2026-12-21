-- ABOUTME: Implements Fiscal Code Arts. 420 through 427 (Title VIII exempt end-user movements, alcohol/tobacco fiscal marking, stamp issuance, and fuel marking/coloring).
-- ABOUTME: Checks HG 1/2016 Title VIII points 6 and 142-155, guarded working days, exact concentrations and statutory digests.

import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art420_427

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-- The unnumbered Art. 422 uses the article digest. All other pins are paragraph digests. -/
def markingCites : List RoFiscal.Corpus.Cite := [
  { art := 42000, para := 100, textSha := 0x2f9dcda5394b177a18403050a18aba1ff3992831beb150299228fbc456c137d5 },
  { art := 42000, para := 200, textSha := 0xf7fa385e77b20b67f4bed2d24a6d0951a3787668fd49361c97cd646fad7f170a },
  { art := 42000, para := 300, textSha := 0x4652687cf20ba5a7bf74648b86855da2140c2395d22831a5db4058ce5ebf1c44 },
  { art := 42100, para := 100, textSha := 0x0c566da06a876f8a202a4ea5b851f8ddf77df14b335a96335d79d0031516876f },
  { art := 42100, para := 200, textSha := 0xbf75edc20ba65cc0f6af8ec307e7e2d62d7d6769e6931bd1a5b11f70660402da },
  { art := 42100, para := 300, textSha := 0x0d4f133419ac6df3fa55975a5fc451deaafd15fede2473b1b1e70ab52b00d6e9 },
  { art := 42200, para :=   0, textSha := 0x86fb7e22bf197e55f8824a18ed2aa9af6bb5a8616962c6850ed343b0abd9186f },
  { art := 42300, para := 100, textSha := 0xd68af734e3ffac0c583c87998726cb1f0f0660915e698678535ee087fe330717 },
  { art := 42300, para := 200, textSha := 0x58f1ffaa85c6cd7d3aaeb851743d5d4f6343c968058d495a54baf5284abee75e },
  { art := 42300, para := 300, textSha := 0x64aaa26af092b5bf467de237517b3c9ba3697b749d80fcf0e6a0f0a53be6ab7c },
  { art := 42300, para := 400, textSha := 0xfb089875aa889ce79fce9b7f7cfc4eac340291e85e6fa19484c931ad186983a6 },
  { art := 42400, para := 100, textSha := 0xc2076bb735cd9027950be472b76fb38c7ddb15625e8841174e4360a04e10dabb },
  { art := 42400, para := 200, textSha := 0xa34805f134fb7807b23575b25a8a0adac8dcfbb89afbc2c6ecf810a9a42b23ca },
  { art := 42400, para := 300, textSha := 0x465fb64d0e201bf3c65fca757a7b047bced0d0efb5d1067ddd21862d7a417a2c },
  { art := 42400, para := 400, textSha := 0x34aec937d47f1bed752d30fd3fc51e4207fd2f78171ab77c7ab42cfdcddb2aa1 },
  { art := 42400, para := 500, textSha := 0x13132069de5d4db838e124500499b3efb5fa4299b4e3ade988684d9a883f80de },
  { art := 42400, para := 600, textSha := 0x1657e252a20892692e61e8af36e50c4b53930428cc4ff1a54efc0416304e4fa0 },
  { art := 42500, para := 100, textSha := 0x0e664598c41cf74c7c5e753b332c18b42cfa78ac03782c9e8705d1afd03de295 },
  { art := 42500, para := 200, textSha := 0xafb3a5e3f285ae3e374c806884576d6d932bfb45090314c9053a14934972fe33 },
  { art := 42600, para := 100, textSha := 0x96c13683bf7a2e993591bc115aa5beee26dd5bced53b38b01315cdd4e854b290 },
  { art := 42600, para := 200, textSha := 0x5fca907626768b67c5b8929015190eb385e67c560daa09d35a311aeaa31ee289 },
  { art := 42600, para := 300, textSha := 0x5502a4fbac85cc5884206a40c6458c49fb9eb702fa62f1fa74b73555611fd716 },
  { art := 42600, para := 400, textSha := 0x0a7e5f126fd21b0795e59fa5989894ac408d3acb7fd1ff95fe9e2132ba834184 },
  { art := 42600, para := 500, textSha := 0x08b68f333097e854255a12c0d74f591326c124a6ac116870e6925c27ffb0c9ff },
  { art := 42700, para := 100, textSha := 0x5b10546fdc50373ccbe0f4d07bfacc8004709dc570efe3c6d4d81963af58cdbe },
  { art := 42700, para := 200, textSha := 0xb0068b8afb2723dba49fc416d174cd91b4ca1dead7fb5c58df12862a30572c73 },
  { art := 42700, para := 300, textSha := 0x856e566bacd54d93c90d91d1dc2875cd66d973fbeabc8f0a84d89ebc0fb5821e },
  { art := 42700, para := 400, textSha := 0xf2abd61e66877a1a397f471610073b227d466befd83b98715f8d2716f4a6b530 },
  { art := 42700, para := 500, textSha := 0x4fa3ea640e2b975e4b8773776aea839cd51d9f29e338d9016e8e44d3299edefe },
  { art := 42700, para := 501, textSha := 0x642592d9cbb2ce188c56b051cb0e5cfe0de2ff507ff0c397bf00be3028e47fcd },
  { art := 42700, para := 600, textSha := 0x619e358ca749d7caa72c2b3c37ef05c5959c01105cc7782ab9965c673d0fc337 },
  { art := 42700, para := 700, textSha := 0x09cf54e306e131609247fc4dbd970667a39c0dc02ddf083a5093c30dc2dfd5a4 }
]

/-- HG 1/2016 Title VIII has point-level digests in hg_1_2016_norme.json, checked against these by the corpus test. -/
def markingNorms : List (Nat × Nat) := [
  (6, 0x0b09171e333d99aa7b71968b5a4c3df09dd3d1918d08918c4fcbf081f1e1518f),
  (142, 0x771ecb40ff2a4924b066af1b67e6a7518478869bd5937f55dacdf0a8976ead54),
  (143, 0x65a296437977fe388b9f0e691dce1dde0236ecc3c7940f799dc7a1a0bd1952d2),
  (144, 0x7d187c06e19865a39573f350eedde752e94bcb6e409fd11927e5f222b73b56de),
  (145, 0xc1f05974cf8b29efb2e43e34279bdbc0476f379a40cba1324136b2d0a5e02033),
  (146, 0x5a0ddb4e78edcce03b570a245db0aef9e27ce6e5ba8408cbbd8d3177ef27ac29),
  (147, 0xf0635d80646fe38e8cd6eb592f116acc7140695e21414e6400ffaac75788df83),
  (148, 0x6e0a299a95a2b521a82b009fc52418c1eb8b23e119d041b859df4da7824449a8),
  (149, 0xd97cf9a69cb4e027c75662b7804e4866f4a411f9f4833c1d1e4a4cfa55357687),
  (150, 0xe9e17a13bb472880c0eac4538d34c883e29283687d8fd3c209b05a9e1f4ccafa),
  (151, 0xfa16cb4f0e7623fff066aef2bc48a0da589a88cc470de2bdc87d81c07109d532),
  (152, 0x347817cd892d1010364b07ced65d89da5afffe99f86cb18f6a3dfd9d2b9b6fce),
  (153, 0x6ed925c35197a80d9d1e41262f6f0584cba780781fc7f2a9e16932c0c42aa62f),
  (154, 0x8c5c5cd8b903d49c1525194be464f741621764d6f84374bb422aa6d5bb7911d6),
  (155, 0x5c675c956696a7fce5f1c0ed17add259b74d4e8abf57a7ad60d4ecf8c3f75d61)
]

theorem markingCitesFresh :
    markingCites.length = 32 ∧
    markingCites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true ∧
    markingCites.all (fun c => !RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 1. Article 420 — Movement of Exempt or Directly Relieved Excisable Goods to End Users
-/

inductive Art420MovementChannel where
  | usedByEndUserInsideFiscalWarehouseArt420_2
  | fromFiscalWarehouseToEndUserArt420_1 (coveredByProcessedArt402Ead : Option Bool)
      (paperCopyAndSection16Met : Option Bool)
  | fromEndUserOwnImportPct142_2 (coveredByWrittenCustomsSad : Option Bool)
  | fromRegisteredConsigneeNonDirectPct142_3 (coveredByAnnex33CommercialDoc : Option Bool)
  | energyArt355_1Outside355_2Pct142_4 (coveredByPct59_3DeclarationCopy : Option Bool)
  | aircraftFuelingPct144_4 (dispatchNote : Option Bool)
  | vesselFuelingPct145_4 (dispatchNoteOrInvoice : Option Bool)
  | ownEuAircraftSupplyPct144_5 (annex33WithoutArc : Option Bool)
  | remoteAirportOrPortPct144_145 (printedEadWithConsignorAndDestination : Option Bool)
      (directDeliveryAuthorized : Option Bool) (receiptReportedWithinFiveWorkingDays : Option Bool)
  | energyWarehousePct146_1 (exciseFreePriceAndPrintedEad : Option Bool)
  | energyImportPct146_3 (customsSad : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art420EndUserMovementFacts where
  channel : Art420MovementChannel
  customsNotifiedAndHeldUpTo24hAtArrivalPct142_5 : Option Bool
  deriving Repr, DecidableEq

inductive Art420ComplianceStatus where
  | exemptFromEadUsedInsideWarehouseArt420_2
  | compliantWithProcessedArt402EadAndSection16Art420_1_3
  | compliantWithAlternativeNormDocumentPct142_143
  | compliantFuelSupplyPct144_145
  | compliantEnergyExemptionPct146
  | nonCompliantMovementProcedureArt420
  | nonCompliantMissingRequiredAccompanyingDocumentArt420_1
  | nonCompliantMissingCustomsArrivalNoticeOr24hHoldPct142_5
  | needsEvidence
  deriving Repr, DecidableEq

structure Art420EndUserMovementResult where
  complianceStatus : Art420ComplianceStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art420MissingFacts (f : Art420EndUserMovementFacts) (status : Art420ComplianceStatus) :
    List FactKey :=
  if status != .needsEvidence then []
  else
    let arrival := f.customsNotifiedAndHeldUpTo24hAtArrivalPct142_5
    let arrivalMf : List FactKey :=
      if arrival.isNone then [.inputFact "f_customs_notified_and_held_up_to24h_at_arrival_pct142_5" []]
      else []
    match f.channel with
    | .unknown => [.inputFact "f_channel" []]
    | .usedByEndUserInsideFiscalWarehouseArt420_2 => []
    | .fromFiscalWarehouseToEndUserArt420_1 ead procedure =>
        (if ead.isNone then
          [.inputFact "f_channel_from_fiscal_warehouse_to_end_user_art420_1_covered_by_processed_art402_ead" []]
        else []) ++
        (if procedure.isNone then
          [.inputFact "f_channel_from_fiscal_warehouse_to_end_user_art420_1_paper_copy_and_section16_met" []]
        else []) ++ arrivalMf
    | .fromEndUserOwnImportPct142_2 doc =>
        (if doc.isNone then
          [.inputFact "f_channel_from_end_user_own_import_pct142_2_covered_by_written_customs_sad" []]
        else []) ++ arrivalMf
    | .fromRegisteredConsigneeNonDirectPct142_3 doc =>
        (if doc.isNone then
          [.inputFact "f_channel_from_registered_consignee_non_direct_pct142_3_covered_by_annex33_commercial_doc" []]
        else []) ++ arrivalMf
    | .energyArt355_1Outside355_2Pct142_4 doc =>
        (if doc.isNone then
          [.inputFact "f_channel_energy_art355_1_outside355_2_pct142_4_covered_by_pct59_3_declaration_copy" []]
        else []) ++ arrivalMf
    | .aircraftFuelingPct144_4 doc =>
        if doc.isNone then [.inputFact "f_channel_aircraft_fueling_pct144_4_dispatch_note" []] else []
    | .vesselFuelingPct145_4 doc =>
        if doc.isNone then [.inputFact "f_channel_vessel_fueling_pct145_4_dispatch_note_or_invoice" []] else []
    | .ownEuAircraftSupplyPct144_5 doc =>
        if doc.isNone then [.inputFact "f_channel_own_eu_aircraft_supply_pct144_5_annex33_without_arc" []] else []
    | .remoteAirportOrPortPct144_145 doc authorized report =>
        (if doc.isNone then
          [.inputFact "f_channel_remote_airport_or_port_pct144_145_printed_ead_with_consignor_and_destination" []]
        else []) ++
        (if authorized.isNone then
          [.inputFact "f_channel_remote_airport_or_port_pct144_145_direct_delivery_authorized" []]
        else []) ++
        (if report.isNone then
          [.inputFact "f_channel_remote_airport_or_port_pct144_145_receipt_reported_within_five_working_days" []]
        else [])
    | .energyWarehousePct146_1 terms =>
        (if terms.isNone then
          [.inputFact "f_channel_energy_warehouse_pct146_1_excise_free_price_and_printed_ead" []]
        else []) ++ arrivalMf
    | .energyImportPct146_3 doc =>
        (if doc.isNone then [.inputFact "f_channel_energy_import_pct146_3_customs_sad" []] else []) ++
        arrivalMf

/-- The arrival notice and hold concern points 142, 143 and 146. The remote airport/port
    movement has its own report, distinct from the final fueling run at points 144(4) and 145(4). -/
def evalArt420ExemptEndUserMovement (f : Art420EndUserMovementFacts) :
    Verdict Art420EndUserMovementResult :=
  let check := fun (doc procedure arrival : Option Bool) (ok : Art420ComplianceStatus) =>
    if doc == some false then Art420ComplianceStatus.nonCompliantMissingRequiredAccompanyingDocumentArt420_1
    else if procedure == some false then .nonCompliantMovementProcedureArt420
    else if arrival == some false then .nonCompliantMissingCustomsArrivalNoticeOr24hHoldPct142_5
    else if doc.isSome && procedure.isSome && arrival.isSome then ok
    else .needsEvidence
  let arrival := f.customsNotifiedAndHeldUpTo24hAtArrivalPct142_5
  let status : Art420ComplianceStatus :=
    match f.channel with
    | .usedByEndUserInsideFiscalWarehouseArt420_2 => .exemptFromEadUsedInsideWarehouseArt420_2
    | .unknown => .needsEvidence
    | .fromFiscalWarehouseToEndUserArt420_1 ead procedure =>
        check ead procedure arrival .compliantWithProcessedArt402EadAndSection16Art420_1_3
    | .fromEndUserOwnImportPct142_2 doc
    | .fromRegisteredConsigneeNonDirectPct142_3 doc
    | .energyArt355_1Outside355_2Pct142_4 doc =>
        check doc (some true) arrival .compliantWithAlternativeNormDocumentPct142_143
    | .aircraftFuelingPct144_4 doc | .vesselFuelingPct145_4 doc | .ownEuAircraftSupplyPct144_5 doc =>
        check doc (some true) (some true) .compliantFuelSupplyPct144_145
    | .remoteAirportOrPortPct144_145 doc authorized report =>
        if authorized == some false || report == some false then .nonCompliantMovementProcedureArt420
        else check doc (authorized.bind fun _ => report) (some true) .compliantFuelSupplyPct144_145
    | .energyWarehousePct146_1 terms => check (some true) terms arrival .compliantEnergyExemptionPct146
    | .energyImportPct146_3 doc => check doc (some true) arrival .compliantEnergyExemptionPct146
  .value ⟨status, art420MissingFacts f status⟩

/-!
## 2. Articles 421, 422, 423 — Alcohol & Tobacco Marking Scope, Responsibility & Placement Validity
Covers `Art. 421(1)-(3)`, `Art. 422`, `Art. 423(1)-(4)` + `HG 1/2016 pct. 147`, `pct. 148`, `pct. 149`.
-/

inductive Art421ProductCategory where
  | intermediateOrEthylAlcoholArt421_1_a (abvPercent : Option Rat) (containerLitres : Option Rat)
      (heldUnderDutySuspension : Option Bool) (art397Applies : Option Bool)
  | manufacturedTobaccoArt421_1_b
  | exciseExemptProductArt421_2
  | denaturedOrTechnicalAlcoholPct147_a_b
  | domesticDestinedForExportPct147_d
  | importedInTransitOrTempImportPct147_e
  | foodFlavoringsExtractsConcentratesPct147_f
  | otherExcisableProductOutsideArt421
  | unknown
  deriving Repr, DecidableEq

inductive Art422OperatorRole where
  | authorizedWarehousekeeper
  | registeredConsignee
  | authorizedImporter
  | certifiedConsignee
  | occasionalNaturalPersonConsigneePct148_8
  | unauthorizedOperator
  | unknown
  deriving Repr, DecidableEq

structure Art421To423MarkingFacts where
  productCategory : Art421ProductCategory
  operatorRole : Art422OperatorRole
  markingAppliedVisiblyOnIndividualPackArt423_3 : Option Bool
  openingOrRemovalDamagesMarkingArt423_3 : Option Bool
  markingIntactAndConformsToNormsArt423_2_4 : Option Bool
  deriving Repr, DecidableEq

inductive Art421To423MarkingStatus where
  | compliantBanderoleMarkingPermittedForReleaseOrImportArt421_3
  | compliantTaxStampMarkingPermittedForReleaseOrImportArt421_3
  | exemptFromMarkingExciseExemptArt421_2
  | exemptFromMarkingHgPct147OrOutsideArt421
  | deemedUnmarkedDamagedOrNonCompliantArt423_4ReleaseBlockedArt421_3
  | bulkHoldingUnderDutySuspensionPct149_7
  | blockedBulkAlcoholOver3LitresProhibitedPct149_7
  | blockedOperatorLacksMarkingResponsibilityArt422Pct148_8
  | needsEvidence
  deriving Repr, DecidableEq

structure Art421To423MarkingResult where
  markingStatus : Art421To423MarkingStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def checkArt423Placement (isTobacco : Bool) (op : Art422OperatorRole)
    (vis dmg intact : Option Bool) : Art421To423MarkingStatus :=
  if intact == some false || vis == some false || dmg == some false then
    .deemedUnmarkedDamagedOrNonCompliantArt423_4ReleaseBlockedArt421_3
  else match op with
  | .occasionalNaturalPersonConsigneePct148_8 | .unauthorizedOperator =>
      .blockedOperatorLacksMarkingResponsibilityArt422Pct148_8
  | .unknown => .needsEvidence
  | .authorizedWarehousekeeper | .registeredConsignee | .authorizedImporter | .certifiedConsignee =>
      if vis.isSome && dmg.isSome && intact.isSome then
        if isTobacco then .compliantTaxStampMarkingPermittedForReleaseOrImportArt421_3
        else .compliantBanderoleMarkingPermittedForReleaseOrImportArt421_3
      else
        .needsEvidence

private def art421To423MissingFacts (f : Art421To423MarkingFacts)
    (status : Art421To423MarkingStatus) : List FactKey :=
  if status != .needsEvidence then []
  else
    let placementMissing : List FactKey :=
      (if f.operatorRole == .unknown then [.inputFact "f_operator_role" []] else []) ++
      (if f.markingAppliedVisiblyOnIndividualPackArt423_3.isNone then
        [.inputFact "f_marking_applied_visibly_on_individual_pack_art423_3" []] else []) ++
      (if f.openingOrRemovalDamagesMarkingArt423_3.isNone then
        [.inputFact "f_opening_or_removal_damages_marking_art423_3" []] else []) ++
      (if f.markingIntactAndConformsToNormsArt423_2_4.isNone then
        [.inputFact "f_marking_intact_and_conforms_to_norms_art423_2_4" []] else [])
    match f.productCategory with
    | .unknown => [.inputFact "f_product_category" []]
    | .intermediateOrEthylAlcoholArt421_1_a abvOpt volOpt suspended exempt =>
        let alcMissing : List FactKey :=
          (if abvOpt.isNone then
            [.inputFact "f_product_category_intermediate_or_ethyl_alcohol_art421_1_a_abv_percent" []]
          else []) ++
          (if volOpt.isNone then
            [.inputFact "f_product_category_intermediate_or_ethyl_alcohol_art421_1_a_container_litres" []]
          else [])
        if !alcMissing.isEmpty then alcMissing
        else
          match volOpt with
          | none => []
          | some vol =>
              if vol > 3 then
                (if suspended.isNone then
                  [.inputFact "f_product_category_intermediate_or_ethyl_alcohol_art421_1_a_held_under_duty_suspension" []]
                else []) ++
                (if exempt.isNone then
                  [.inputFact "f_product_category_intermediate_or_ethyl_alcohol_art421_1_a_art397_applies" []]
                else [])
              else placementMissing
    | _ => placementMissing

/-- `Art. 421(1)-(3), 422, 423(1)-(4)` & `HG 1/2016 pct. 147-149`: Evaluates mandatory fiscal
    marking via banderoles (intermediate products & ethyl alcohol ≤ 3L and > 10% ABV) or tax stamps
    (manufactured tobacco), Art. 421(2) and HG pct. 147 exemptions, Art. 422 operator marking
    responsibility (excluding Art. 414^4(2) natural persons per pct. 148(8)), and Art. 423(4)
    deemed-unmarked treatment blocking release for consumption or import under Art. 421(3). -/
def evalArt421To423MarkingScopeAndValidity (f : Art421To423MarkingFacts) :
    Verdict Art421To423MarkingResult :=
  let vSt : Verdict Art421To423MarkingStatus :=
    match f.productCategory with
    | .exciseExemptProductArt421_2 =>
        .value .exemptFromMarkingExciseExemptArt421_2
    | .denaturedOrTechnicalAlcoholPct147_a_b
    | .domesticDestinedForExportPct147_d
    | .importedInTransitOrTempImportPct147_e
    | .foodFlavoringsExtractsConcentratesPct147_f
    | .otherExcisableProductOutsideArt421 =>
        .value .exemptFromMarkingHgPct147OrOutsideArt421
    | .unknown =>
        .value .needsEvidence
    | .manufacturedTobaccoArt421_1_b =>
        .value (checkArt423Placement true f.operatorRole
          f.markingAppliedVisiblyOnIndividualPackArt423_3
          f.openingOrRemovalDamagesMarkingArt423_3
          f.markingIntactAndConformsToNormsArt423_2_4)
    | .intermediateOrEthylAlcoholArt421_1_a abvOpt volOpt suspended exempt =>
        if abvOpt.any (fun x => decide (x ≤ 0 ∨ x > 100)) || volOpt.any (fun x => decide (x ≤ 0)) then
          .blocked (.conflict 42101 42101)
        else if exempt == some true then .value .exemptFromMarkingExciseExemptArt421_2
        else match abvOpt, volOpt with
          | some abv, some vol =>
              if vol > 3 then
                if suspended == some true then .value .bulkHoldingUnderDutySuspensionPct149_7
                else if suspended.isNone || exempt.isNone then .value .needsEvidence
                else .value .blockedBulkAlcoholOver3LitresProhibitedPct149_7
              else if abv ≤ 10 then .value .exemptFromMarkingHgPct147OrOutsideArt421
              else .value (checkArt423Placement false f.operatorRole
                f.markingAppliedVisiblyOnIndividualPackArt423_3
                f.openingOrRemovalDamagesMarkingArt423_3
                f.markingIntactAndConformsToNormsArt423_2_4)
          | _, _ => .value .needsEvidence
  Core.Verdict.bind vSt fun status => .value ⟨status, art421To423MissingFacts f status⟩

/-!
## 3. Article 424 — Issuance, use, dispatch, return and deduction (HG points 6 and 150-153)
-/

structure Art424MarkingIssuanceFacts where
  operatorRole : Art422OperatorRole
  orderNoteAnnex41FiledAtCustomsArt424_2 : Option Bool
  purchaseContractCopyPct150_2 : Option Bool
  sixMonthDeliveryStatementAttachedOrNotApplicablePct150_2 : Option Bool
  orderExceedsSixMonthMonthlyAverage : Option Bool
  explanatoryMemoAttachedPct150_3 : Option Bool
  completeOrderNoteDate : Option Day
  printerOrderReceiptDate : Option Day
  printerReleaseDate : Option Day
  markingsAcquisitionDate : Option Day
  unusedMarkingsCheckDate : Option Day
  hasUnusedMarkingsRemaining : Option Bool
  dispatchedInTimePct151 : Option Bool
  unitCostExVat : Option Rat
  markingsOnMonthlyReleases : Option Nat
  markingsActuallyApplied : Option Nat
  markingsOnCurrentImport : Option Nat
  deriving Repr, DecidableEq

inductive Art424IssuanceStatus where
  | eligibleForCustomsApprovalAndPrinterIssuanceArt424_1_3
  | ineligibleOperatorCannotReceiveMarkingsArt424_1
  | blockedMissingOrderNoteOrExplanatoryMemoArt424_2Pct150_3
  | blockedMissingEnclosuresPct150_2
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art424UnusedReturnStatus where
  | mustReturnUnusedMarkingsForDestructionArt424_6
  | withinSixMonthUsageWindowArt424_6
  | warehouseReturnOverduePct152
  | withinDispatchPeriodPct151
  | returnUndispatchedForDestructionPct151
  | noUnusedMarkingsRemaining
  | notEligibleForMarkings
  | calendarUnavailable
  | undeterminedNeedsDates
  deriving Repr, DecidableEq

structure Art424MarkingIssuanceResult where
  issuanceStatus : Art424IssuanceStatus
  customsApprovalDeadline7WorkingDays : Option Day
  printerExecutionDeadline15WorkingDays : Option Day
  unusedReturnStatus : Art424UnusedReturnStatus
  usageDeadline6Months : Option Day
  dispatchDeadline15WorkingDays : Option Day
  unusedReturnDeadline6Months : Option Day
  deductibleMarkingCostExVat : Option Rat
  calendarOutOfRange : Bool
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- An unavailable holiday calendar affects only the dependent date. -/
private def calendarDay : Verdict Day → Option Day
  | .value day => some day
  | _ => none

private def workingDeadline (day : Option Day) (n : Nat) : Option Day :=
  day.bind fun d => calendarDay (RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d n)

private def sixMonths (day : Option Day) : Option Day :=
  day.bind fun d => calendarDay (evalNextWorkingDayVerdict (addMonthsToDay d 6))

private def orderStatus (f : Art424MarkingIssuanceFacts) : Art424IssuanceStatus :=
  match f.operatorRole with
  | .occasionalNaturalPersonConsigneePct148_8 | .unauthorizedOperator =>
      .ineligibleOperatorCannotReceiveMarkingsArt424_1
  | .unknown => .needsEvidence
  | role =>
      let contract := if role == .authorizedWarehousekeeper then some true else f.purchaseContractCopyPct150_2
      let statement := f.sixMonthDeliveryStatementAttachedOrNotApplicablePct150_2
      let memo := f.orderExceedsSixMonthMonthlyAverage.bind fun excess =>
        if excess then f.explanatoryMemoAttachedPct150_3 else some true
      if f.orderNoteAnnex41FiledAtCustomsArt424_2 == some false || memo == some false then
        .blockedMissingOrderNoteOrExplanatoryMemoArt424_2Pct150_3
      else if contract == some false || statement == some false then .blockedMissingEnclosuresPct150_2
      else if f.orderNoteAnnex41FiledAtCustomsArt424_2.isSome && memo.isSome &&
              contract.isSome && statement.isSome then .eligibleForCustomsApprovalAndPrinterIssuanceArt424_1_3
      else .needsEvidence

private def unusedStatus (f : Art424MarkingIssuanceFacts) (dispatchRequired : Bool)
    (usage dispatch restitution : Option Day) : Art424UnusedReturnStatus :=
  if f.hasUnusedMarkingsRemaining == some false then .noUnusedMarkingsRemaining
  else if f.hasUnusedMarkingsRemaining.isNone || f.markingsAcquisitionDate.isNone ||
          f.operatorRole == .unknown ||
          ((dispatchRequired || f.operatorRole == .authorizedWarehousekeeper) && f.printerReleaseDate.isNone)
    then .undeterminedNeedsDates
  else match f.unusedMarkingsCheckDate with
    | none => .undeterminedNeedsDates
    | some check =>
        if restitution.any (check > ·) then .warehouseReturnOverduePct152
        else if dispatchRequired && dispatch.isNone then .calendarUnavailable
        else if dispatch.any (check ≤ ·) then .withinDispatchPeriodPct151
        else if dispatchRequired && f.dispatchedInTimePct151 == some false then
          .returnUndispatchedForDestructionPct151
        else if usage.any (check > ·) then .mustReturnUnusedMarkingsForDestructionArt424_6
        else if dispatchRequired && f.dispatchedInTimePct151.isNone then .undeterminedNeedsDates
        else if usage.isNone then .calendarUnavailable
        else .withinSixMonthUsageWindowArt424_6

private def art424MissingFacts (f : Art424MarkingIssuanceFacts) (issuance : Art424IssuanceStatus)
    (unusedSt : Art424UnusedReturnStatus) : List FactKey :=
  if f.operatorRole == .unknown then [.inputFact "f_operator_role" []]
  else if issuance == .ineligibleOperatorCannotReceiveMarkingsArt424_1 then []
  else
    let countOpt := match f.operatorRole with
      | .authorizedWarehousekeeper => f.markingsOnMonthlyReleases
      | .authorizedImporter => f.markingsOnCurrentImport
      | _ => f.markingsActuallyApplied
    (if issuance == .needsEvidence then
      (if f.orderNoteAnnex41FiledAtCustomsArt424_2.isNone then
        [.inputFact "f_order_note_annex41_filed_at_customs_art424_2" []] else []) ++
      (if f.operatorRole != .authorizedWarehousekeeper && f.purchaseContractCopyPct150_2.isNone then
        [.inputFact "f_purchase_contract_copy_pct150_2" []] else []) ++
      (if f.sixMonthDeliveryStatementAttachedOrNotApplicablePct150_2.isNone then
        [.inputFact "f_six_month_delivery_statement_attached_or_not_applicable_pct150_2" []] else []) ++
      (if f.orderExceedsSixMonthMonthlyAverage.isNone then
        [.inputFact "f_order_exceeds_six_month_monthly_average" []] else []) ++
      (if f.orderExceedsSixMonthMonthlyAverage == some true && f.explanatoryMemoAttachedPct150_3.isNone then
        [.inputFact "f_explanatory_memo_attached_pct150_3" []] else [])
    else if issuance == .eligibleForCustomsApprovalAndPrinterIssuanceArt424_1_3 then
      (if f.completeOrderNoteDate.isNone then [.inputFact "f_complete_order_note_date" []] else []) ++
      (if f.printerOrderReceiptDate.isNone then [.inputFact "f_printer_order_receipt_date" []] else [])
    else []) ++
    (if unusedSt == .undeterminedNeedsDates then
      (if f.hasUnusedMarkingsRemaining.isNone then [.inputFact "f_has_unused_markings_remaining" []] else []) ++
      (if f.hasUnusedMarkingsRemaining == some true then
        (if f.operatorRole != .certifiedConsignee && f.printerReleaseDate.isNone then
          [.inputFact "f_printer_release_date" []] else []) ++
        (if f.markingsAcquisitionDate.isNone then [.inputFact "f_markings_acquisition_date" []] else []) ++
        (if f.unusedMarkingsCheckDate.isNone then [.inputFact "f_unused_markings_check_date" []] else []) ++
        (if (f.operatorRole == .registeredConsignee || f.operatorRole == .authorizedImporter) &&
            f.printerReleaseDate.isSome && f.markingsAcquisitionDate.isSome &&
            f.unusedMarkingsCheckDate.isSome && f.dispatchedInTimePct151.isNone then
          [.inputFact "f_dispatched_in_time_pct151" []] else [])
      else [])
    else []) ++
    (if f.unitCostExVat.isSome || countOpt.isSome then
      (if f.unitCostExVat.isNone then [.inputFact "f_unit_cost_ex_vat_lei" []] else []) ++
      (match f.operatorRole with
      | .authorizedWarehousekeeper =>
          if f.markingsOnMonthlyReleases.isNone then [.inputFact "f_markings_on_monthly_releases" []] else []
      | .authorizedImporter =>
          if f.markingsOnCurrentImport.isNone then [.inputFact "f_markings_on_current_import" []] else []
      | _ =>
          if f.markingsActuallyApplied.isNone then [.inputFact "f_markings_actually_applied" []] else [])
    else [])

/-- All dates concern one lot. Release by the printer precedes or coincides with acquisition.
    Thus the warehouse use period in point 152 expires no later than the general Art. 424(6)
    period. Its rolled expiry starts the separate six-month return period. Point 151 counts
    dispatch from release for registered consignees and importers. -/
def evalArt424MarkingIssuanceAndReturn (f : Art424MarkingIssuanceFacts) :
    Verdict Art424MarkingIssuanceResult :=
  let issuance := orderStatus f
  let dates := [f.completeOrderNoteDate, f.printerOrderReceiptDate, f.printerReleaseDate,
                f.markingsAcquisitionDate, f.unusedMarkingsCheckDate].filterMap id
  if issuance == .ineligibleOperatorCannotReceiveMarkingsArt424_1 then
    .value ⟨issuance, none, none, .notEligibleForMarkings, none, none, none, none, false, []⟩
  else if !(dates.zip (dates.drop 1)).all (fun (a, b) => decide (a ≤ b)) ||
          f.unitCostExVat.any (· < 0) then
    .blocked (.conflict 42402 42406)
  else
    let eligible := issuance == .eligibleForCustomsApprovalAndPrinterIssuanceArt424_1_3
    let customs := if eligible then workingDeadline f.completeOrderNoteDate 7 else none
    let printer := if eligible then workingDeadline f.printerOrderReceiptDate 15 else none
    let warehouse := f.operatorRole == .authorizedWarehousekeeper
    let useStart := if warehouse then f.printerReleaseDate else f.markingsAcquisitionDate
    let usage := sixMonths useStart
    let dispatchRequired := f.operatorRole == .registeredConsignee || f.operatorRole == .authorizedImporter
    let dispatch := if dispatchRequired then workingDeadline f.printerReleaseDate 15 else none
    let restitution := if warehouse then sixMonths usage else none
    let outOfRange := (eligible && ((f.completeOrderNoteDate.isSome && customs.isNone) ||
                                     (f.printerOrderReceiptDate.isSome && printer.isNone))) ||
      (useStart.isSome && (usage.isNone || (warehouse && restitution.isNone))) ||
      (dispatchRequired && f.printerReleaseDate.isSome && dispatch.isNone)
    let count := match f.operatorRole with
      | .authorizedWarehousekeeper => f.markingsOnMonthlyReleases
      | .registeredConsignee | .certifiedConsignee => f.markingsActuallyApplied
      | .authorizedImporter => f.markingsOnCurrentImport
      | _ => none
    let deduction := f.unitCostExVat.bind fun price => count.map fun n => price * n
    let unusedSt := unusedStatus f dispatchRequired usage dispatch restitution
    .value ⟨issuance, customs, printer, unusedSt,
            usage, dispatch, restitution, deduction, outOfRange,
            art424MissingFacts f issuance unusedSt⟩

/-!
## 4. Article 425 — Energy Products (Art. 355(3)(g) & Assimilated) Marking/Coloring Scope & Exceptions
Covers `Art. 425(1)-(2)`.
-/

inductive Art425ExceptionGround where
  | noExceptionApplies
  | exportIntraEuOrTransitArt425_2_a (fiscalSupervisionProceduresMet : Option Bool)
  | stateReservesAnrspsArt425_2_b
  | wasteOilsAuthorizedCollectorOrHeatingArt425_2_c
  | dieselRateExcisePaymentProvedArt425_2_d
  | transportedViaFixedPipelinesArt425_2_e
  | unknown
  deriving Repr, DecidableEq

structure Art425FuelScopeFacts where
  isArt355_3_gOrAssimilatedFuel : Option Bool
  exceptionGround : Art425ExceptionGround
  deriving Repr, DecidableEq

inductive Art425FuelMarkingRequirement where
  | markingAndColoringMandatoryArt425_1
  | exemptFromMarkingAndColoringArt425_2
  | notCoveredOutsideArt355_3_gScope
  | markingMandatorySupervisionNotMetArt425_2_a
  | needsEvidence
  deriving Repr, DecidableEq

structure Art425FuelScopeResult where
  markingRequirement : Art425FuelMarkingRequirement
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art425MissingFacts (f : Art425FuelScopeFacts) (status : Art425FuelMarkingRequirement) :
    List FactKey :=
  if status != .needsEvidence then []
  else if f.isArt355_3_gOrAssimilatedFuel.isNone then
    [.inputFact "f_is_art355_3_g_or_assimilated_fuel" []]
  else if f.isArt355_3_gOrAssimilatedFuel == some true then
    match f.exceptionGround with
    | .unknown => [.inputFact "f_exception_ground" []]
    | .exportIntraEuOrTransitArt425_2_a none =>
        [.inputFact "f_exception_ground_export_intra_eu_or_transit_art425_2_a_fiscal_supervision_procedures_met" []]
    | _ => []
  else []

/-- `Art. 425(1)-(2)`: Determines whether Art. 355(3)(g) or excise-assimilated energy products
    must be marked and colored in Romania (including under duty suspension) or fall under one of
    the five statutory exceptions in Art. 425(2)(a)-(e). -/
def evalArt425FuelMarkingScopeAndExceptions (f : Art425FuelScopeFacts) :
    Verdict Art425FuelScopeResult :=
  let status : Art425FuelMarkingRequirement :=
    match f.isArt355_3_gOrAssimilatedFuel with
    | some false => .notCoveredOutsideArt355_3_gScope
    | none => .needsEvidence
    | some true =>
        match f.exceptionGround with
        | .noExceptionApplies => .markingAndColoringMandatoryArt425_1
        | .stateReservesAnrspsArt425_2_b
        | .wasteOilsAuthorizedCollectorOrHeatingArt425_2_c
        | .dieselRateExcisePaymentProvedArt425_2_d
        | .transportedViaFixedPipelinesArt425_2_e => .exemptFromMarkingAndColoringArt425_2
        | .exportIntraEuOrTransitArt425_2_a supOpt =>
            match supOpt with
            | some true => .exemptFromMarkingAndColoringArt425_2
            | some false => .markingMandatorySupervisionNotMetArt425_2_a
            | none => .needsEvidence
        | .unknown => .needsEvidence
  .value ⟨status, art425MissingFacts f status⟩

/-!
## 5. Article 426 & Article 427(5^1) — Marker/Dye Substances, Exact ±10% Tolerances & Trader Registration
Covers `Art. 426(1)-(5)`, `Art. 427(5^1)` + `HG 1/2016 pct. 154` + `CPF Art. 75`.
-/

inductive Art426MarkerMeasurement where
  | accutracePlusMarkerMgPerLitre (mgPerLitre : Option Rat)
  | accutracePlusButoxybenzeneMgPerLitre (mgPerLitre : Option Rat)
  | solventYellow124TransitionalArt427_5_1 (mgPerLitre : Option Rat) (markingDate : Option Day)
  | unauthorizedMarkerSubstance
  | unknown
  deriving Repr, DecidableEq

inductive Art426DyeMeasurement where
  | solventBlue35OrEquivalentMgPerLitre (mgPerLitre : Option Rat)
  | unauthorizedDyeSubstance
  | unknown
  deriving Repr, DecidableEq

structure Art426SubstanceAndRegFacts where
  marker : Art426MarkerMeasurement
  dye : Art426DyeMeasurement
  traderRegisteredAtCustomsArt426_5 : Option Bool
  hasIso17025OrManufacturerCoaPct154_4 : Option Bool
  traderRegistrationAppDate : Option Day
  deriving Repr, DecidableEq

inductive Art426MarkerComplianceStatus where
  | compliantAccutracePlusArt426_1_2
  | compliantTransitionalSolventYellow124PreJune2024Art427_5_1
  | nonCompliantMarkerOutOfTolerance10Pct
  | prohibitedSolventYellow124ExpiredFrom1June2024Art427_5_1
  | prohibitedUnauthorizedMarkerArt427_5
  | prohibitedUnregisteredSolventYellowSupplierArt427_5_1
  | invalidMarkerConcentration
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art426DyeComplianceStatus where
  | compliantSolventBlue35Art426_3_4
  | nonCompliantDyeOutOfTolerance10PctArt426_4
  | prohibitedUnauthorizedDyeArt427_5
  | invalidDyeConcentration
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art426TraderRegStatus where
  | compliantRegisteredWithCoaArt426_5Pct154
  | blockedMissingRegistrationOrCoaArt426_5Pct154
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art426SubstanceAndRegResult where
  markerStatus : Art426MarkerComplianceStatus
  dyeStatus : Art426DyeComplianceStatus
  traderRegistrationStatus : Art426TraderRegStatus
  customsRegistrationDeadline2WorkingDays : Option Day
  calendarOutOfRange : Bool
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- Exact closed interval check `12.6 ≤ x ≤ 15.4` for ACCUTRACE™ PLUS (`14 mg ± 10%`). -/
def isAccutracePlusMarkerCompliant (mg : Rat) : Bool :=
  decide ((63 : Rat) / 5 ≤ mg ∧ mg ≤ (77 : Rat) / 5)

/-- Exact closed interval check `9.576 ≤ x ≤ 11.704` for pure butoxybenzene (`10.64 mg ± 10%`). -/
def isButoxybenzeneCompliant (mg : Rat) : Bool :=
  decide ((1197 : Rat) / 125 ≤ mg ∧ mg ≤ (1463 : Rat) / 125)

/-- Exact closed interval check `6.3 ≤ x ≤ 7.7` for transitional Solvent Yellow 124 (`7 mg ± 10%`). -/
def isSolventYellow124Compliant (mg : Rat) : Bool :=
  decide ((63 : Rat) / 10 ≤ mg ∧ mg ≤ (77 : Rat) / 10)

/-- Exact closed interval check `22.5 ≤ x ≤ 27.5` for Solvent Blue 35 or equivalent (`25 mg ± 10%`). -/
def isSolventBlue35Compliant (mg : Rat) : Bool :=
  decide ((45 : Rat) / 2 ≤ mg ∧ mg ≤ (55 : Rat) / 2)

/-- `Art. 426(1)-(5), 427(5^1)` & `HG 1/2016 pct. 154`: Verifies exact rational ±10% concentration
    tolerances for ACCUTRACE™ PLUS (14 mg/L or 10.64 mg/L butoxybenzene), transitional Solvent Yellow
    124 (7 mg/L strictly before 1 June 2024), Solvent Blue 35 (25 mg/L), and marker/dye trader
    registration at territorial customs with ISO 17025/manufacturer certificate within 2 working days. -/
def evalArt426FuelMarkerDyeAndSupplierReg (f : Art426SubstanceAndRegFacts) :
    Verdict Art426SubstanceAndRegResult :=
  let regDue := if f.hasIso17025OrManufacturerCoaPct154_4 == some true then
      workingDeadline f.traderRegistrationAppDate 2
    else none
  let outOfRange := f.hasIso17025OrManufacturerCoaPct154_4 == some true &&
    f.traderRegistrationAppDate.isSome && regDue.isNone
  let mkSt : Art426MarkerComplianceStatus :=
    match f.marker with
    | .unauthorizedMarkerSubstance => .prohibitedUnauthorizedMarkerArt427_5
    | .unknown => .needsEvidence
    | .accutracePlusMarkerMgPerLitre none => .needsEvidence
    | .accutracePlusMarkerMgPerLitre (some x) =>
        if x < 0 then .invalidMarkerConcentration
        else if isAccutracePlusMarkerCompliant x then .compliantAccutracePlusArt426_1_2
        else .nonCompliantMarkerOutOfTolerance10Pct
    | .accutracePlusButoxybenzeneMgPerLitre none => .needsEvidence
    | .accutracePlusButoxybenzeneMgPerLitre (some x) =>
        if x < 0 then .invalidMarkerConcentration
        else if isButoxybenzeneCompliant x then .compliantAccutracePlusArt426_1_2
        else .nonCompliantMarkerOutOfTolerance10Pct
    | .solventYellow124TransitionalArt427_5_1 mgOpt dateOpt =>
        if mgOpt.any (· < 0) then .invalidMarkerConcentration
        else if dateOpt.any (· ≥ ymd 2024 6 1) then .prohibitedSolventYellow124ExpiredFrom1June2024Art427_5_1
        else if f.traderRegisteredAtCustomsArt426_5 == some false then
          .prohibitedUnregisteredSolventYellowSupplierArt427_5_1
        else match mgOpt, dateOpt, f.traderRegisteredAtCustomsArt426_5 with
          | some x, some _, some true =>
              if isSolventYellow124Compliant x then .compliantTransitionalSolventYellow124PreJune2024Art427_5_1
              else .nonCompliantMarkerOutOfTolerance10Pct
          | _, _, _ => .needsEvidence
  let dyeSt : Art426DyeComplianceStatus :=
    match f.dye with
    | .unauthorizedDyeSubstance => .prohibitedUnauthorizedDyeArt427_5
    | .unknown => .needsEvidence
    | .solventBlue35OrEquivalentMgPerLitre none => .needsEvidence
    | .solventBlue35OrEquivalentMgPerLitre (some x) =>
        if x < 0 then .invalidDyeConcentration
        else if isSolventBlue35Compliant x then .compliantSolventBlue35Art426_3_4
        else .nonCompliantDyeOutOfTolerance10PctArt426_4
  let trSt : Art426TraderRegStatus :=
    if f.traderRegisteredAtCustomsArt426_5 == some false ||
       f.hasIso17025OrManufacturerCoaPct154_4 == some false then
      .blockedMissingRegistrationOrCoaArt426_5Pct154
    else if f.traderRegisteredAtCustomsArt426_5 == some true &&
            f.hasIso17025OrManufacturerCoaPct154_4 == some true then
      .compliantRegisteredWithCoaArt426_5Pct154
    else
      .undeterminedNeedsEvidence
  let baseMf : List FactKey :=
    ((if mkSt == .needsEvidence then
      match f.marker with
      | .unknown => [FactKey.inputFact "f_marker" []]
      | .accutracePlusMarkerMgPerLitre none =>
          [FactKey.inputFact "f_marker_accutrace_plus_marker_mg_per_litre_mg_per_litre" []]
      | .accutracePlusButoxybenzeneMgPerLitre none =>
          [FactKey.inputFact "f_marker_accutrace_plus_butoxybenzene_mg_per_litre_mg_per_litre" []]
      | .solventYellow124TransitionalArt427_5_1 mgOpt dateOpt =>
          (if dateOpt.isNone then
            [FactKey.inputFact "f_marker_solvent_yellow124_transitional_art427_5_1_marking_date" []]
          else []) ++
          (if f.traderRegisteredAtCustomsArt426_5.isNone then
            [FactKey.inputFact "f_trader_registered_at_customs_art426_5" []]
          else []) ++
          (if mgOpt.isNone then
            [FactKey.inputFact "f_marker_solvent_yellow124_transitional_art427_5_1_mg_per_litre" []]
          else [])
      | _ => []
    else []) ++
    (if dyeSt == .needsEvidence then
      match f.dye with
      | .unknown => [FactKey.inputFact "f_dye" []]
      | .solventBlue35OrEquivalentMgPerLitre none =>
          [FactKey.inputFact "f_dye_solvent_blue35_or_equivalent_mg_per_litre_mg_per_litre" []]
      | _ => []
    else []) ++
    (if trSt == .undeterminedNeedsEvidence then
      (if f.traderRegisteredAtCustomsArt426_5.isNone then
        [FactKey.inputFact "f_trader_registered_at_customs_art426_5" []] else []) ++
      (if f.hasIso17025OrManufacturerCoaPct154_4.isNone then
        [FactKey.inputFact "f_has_iso17025_or_manufacturer_coa_pct154_4" []] else [])
    else [])).eraseDups
  let mf : List FactKey :=
    if baseMf.isEmpty && f.hasIso17025OrManufacturerCoaPct154_4 == some true &&
       f.traderRegistrationAppDate.isNone then
      [.inputFact "f_trader_registration_app_date" []]
    else baseMf
  .value ⟨mkSt, dyeSt, trSt, regDue, outOfRange, mf⟩

/-!
## 6. Article 427 — Marking Responsibility, Fiscal Supervision, Neutralization Ban & Diesel-Rate Liability
Covers `Art. 427(1)-(7)` + `HG 1/2016 pct. 155`.
-/

inductive Art427OperationKind where
  | domesticFiscalWarehouseMarkingArt427_1_2
  | icaOrImportArt427_1
  | circulationOrHoldingOutsideWarehouseArt427_4
  | unknown
  deriving Repr, DecidableEq

structure Art427ComplianceFacts where
  operationKind : Art427OperationKind
  exceptionGround : Option Art425ExceptionGround
  purchasesMarkersAndDyesArt427_3 : Option Bool
  properlyMarkedColoredAndHomogenized : Option Bool
  substancesBoughtFromRegisteredTraderArt427_5 : Option Bool
  neutralizingSubstanceOrProcessUsedArt427_6 : Option Bool
  fiscalSupervisionAndPct155ProceduresMetArt427_2 : Option Bool
  strictMarkerDyeUsageRecordsKeptArt427_3 : Option Bool
  deriving Repr, DecidableEq

inductive Art427ComplianceStatus where
  | compliantArt427
  | exemptUnderArt425_2Exception
  | prohibitedNeutralizationUsedArt427_6
  | prohibitedUnauthorizedSubstanceOrSupplierArt427_5
  | prohibitedUnmarkedOrImproperlyMarkedArt427_4
  | breachExportOrTransitSupervisionArt425_2_a
  | breachFiscalSupervisionOrPct155ProcedureArt427_2
  | breachMissingStrictUsageRecordsArt427_3
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art427ExciseRateConsequence where
  | dieselRateExciseDueArt427_7
  | noDieselRateTriggerArt427_7
  | dieselRateAlreadyPaidArt425_2_d
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art427ComplianceResult where
  complianceStatus : Art427ComplianceStatus
  exciseRateConsequence : Art427ExciseRateConsequence
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art427MissingFacts (f : Art427ComplianceFacts) (status : Art427ComplianceStatus)
    (rate : Art427ExciseRateConsequence) : List FactKey :=
  if status != .needsEvidence && rate != .undeterminedNeedsEvidence then []
  else
    (match f.exceptionGround with
    | none | some .unknown => [.inputFact "f_exception_ground" []]
    | some (.exportIntraEuOrTransitArt425_2_a none) =>
        [.inputFact "f_exception_ground_export_intra_eu_or_transit_art425_2_a_fiscal_supervision_procedures_met" []]
    | _ => []) ++
    (if f.neutralizingSubstanceOrProcessUsedArt427_6.isNone then
      [.inputFact "f_neutralizing_substance_or_process_used_art427_6" []] else []) ++
    (if f.exceptionGround == some .noExceptionApplies then
      (if f.operationKind == .unknown then [.inputFact "f_operation_kind" []] else []) ++
      (if f.properlyMarkedColoredAndHomogenized.isNone then
        [.inputFact "f_properly_marked_colored_and_homogenized" []] else []) ++
      (if f.operationKind == .domesticFiscalWarehouseMarkingArt427_1_2 &&
          f.fiscalSupervisionAndPct155ProceduresMetArt427_2.isNone then
        [.inputFact "f_fiscal_supervision_and_pct155_procedures_met_art427_2" []] else []) ++
      (if f.operationKind == .domesticFiscalWarehouseMarkingArt427_1_2 ||
          f.operationKind == .icaOrImportArt427_1 then
        (if f.substancesBoughtFromRegisteredTraderArt427_5.isNone then
          [.inputFact "f_substances_bought_from_registered_trader_art427_5" []] else []) ++
        (if f.purchasesMarkersAndDyesArt427_3.isNone then
          [.inputFact "f_purchases_markers_and_dyes_art427_3" []] else []) ++
        (if f.purchasesMarkersAndDyesArt427_3 == some true &&
            f.strictMarkerDyeUsageRecordsKeptArt427_3.isNone then
          [.inputFact "f_strict_marker_dye_usage_records_kept_art427_3" []] else [])
      else [])
    else [])

/-- A records breach is independent of the marking and supervision triggers in Art. 427(7).
    A downstream holder supplies product conformity, not the warehouse's procedural facts. -/
private def evalMandatoryMarking (f : Art427ComplianceFacts) : Art427ComplianceResult :=
  let warehouse := f.operationKind == .domesticFiscalWarehouseMarkingArt427_1_2
  let markingOperator := warehouse || f.operationKind == .icaOrImportArt427_1
  let buyer := markingOperator && f.purchasesMarkersAndDyesArt427_3 == some true
  let supervision := f.fiscalSupervisionAndPct155ProceduresMetArt427_2
  let supplier := f.substancesBoughtFromRegisteredTraderArt427_5
  let records := f.strictMarkerDyeUsageRecordsKeptArt427_3
  let (status, rate) : Art427ComplianceStatus × Art427ExciseRateConsequence :=
    if f.properlyMarkedColoredAndHomogenized == some false then
      (.prohibitedUnmarkedOrImproperlyMarkedArt427_4, .dieselRateExciseDueArt427_7)
    else if markingOperator && supplier == some false then
      (.prohibitedUnauthorizedSubstanceOrSupplierArt427_5, .dieselRateExciseDueArt427_7)
    else if warehouse && supervision == some false then
      (.breachFiscalSupervisionOrPct155ProcedureArt427_2, .dieselRateExciseDueArt427_7)
    else
      let unresolved := f.operationKind == .unknown || f.properlyMarkedColoredAndHomogenized.isNone ||
        f.neutralizingSubstanceOrProcessUsedArt427_6.isNone || (warehouse && supervision.isNone) ||
        (markingOperator && supplier.isNone)
      let r := if unresolved then Art427ExciseRateConsequence.undeterminedNeedsEvidence
        else .noDieselRateTriggerArt427_7
      if buyer && records == some false then (.breachMissingStrictUsageRecordsArt427_3, r)
      else if unresolved || (markingOperator && f.purchasesMarkersAndDyesArt427_3.isNone) ||
              (buyer && records.isNone) then (.needsEvidence, r)
      else (.compliantArt427, r)
  ⟨status, rate, art427MissingFacts f status rate⟩

/-- Only point (a) of Art. 425(2) makes supervision a condition of the exception.
    Neutralization remains prohibited independently of the movement channel. -/
def evalArt427FuelMarkingComplianceAndDieselRate (f : Art427ComplianceFacts) :
    Verdict Art427ComplianceResult :=
  if f.neutralizingSubstanceOrProcessUsedArt427_6 == some true then
    .value ⟨.prohibitedNeutralizationUsedArt427_6, .dieselRateExciseDueArt427_7, []⟩
  else match f.exceptionGround with
    | none | some .unknown | some (.exportIntraEuOrTransitArt425_2_a none) =>
        .value ⟨.needsEvidence, .undeterminedNeedsEvidence,
          art427MissingFacts f .needsEvidence .undeterminedNeedsEvidence⟩
    | some (.exportIntraEuOrTransitArt425_2_a (some false)) =>
        .value ⟨.breachExportOrTransitSupervisionArt425_2_a, .dieselRateExciseDueArt427_7, []⟩
    | some .noExceptionApplies => .value (evalMandatoryMarking f)
    | some ground =>
        if f.neutralizingSubstanceOrProcessUsedArt427_6.isNone then
          .value ⟨.needsEvidence, .undeterminedNeedsEvidence,
            art427MissingFacts f .needsEvidence .undeterminedNeedsEvidence⟩
        else if ground == .dieselRateExcisePaymentProvedArt425_2_d then
          .value ⟨.exemptUnderArt425_2Exception, .dieselRateAlreadyPaidArt425_2_d, []⟩
        else .value ⟨.exemptUnderArt425_2Exception, .noDieselRateTriggerArt427_7, []⟩

/-!
## 7. Universal Lean Kernel Proofs (`∀`) & Concrete Regressions
-/

/-- **U1 (`Art. 420(2)`)**: Excisable products used by an end user within a fiscal warehouse are
    universally exempt from the Art. 420(1) e-AD requirement. -/
theorem art420_2_in_warehouse_use_exempt (holdOpt : Option Bool) :
    evalArt420ExemptEndUserMovement ⟨.usedByEndUserInsideFiscalWarehouseArt420_2, holdOpt⟩ =
      .value ⟨.exemptFromEadUsedInsideWarehouseArt420_2, []⟩ := by
  rfl

/-- **U2 (`Art. 421(2)`)**: Any excise-exempt product is universally exempt from fiscal marking. -/
theorem art421_2_excise_exempt_never_marked
    (op : Art422OperatorRole) (vis dmg intact : Option Bool) :
    evalArt421To423MarkingScopeAndValidity ⟨.exciseExemptProductArt421_2, op, vis, dmg, intact⟩ =
      .value ⟨.exemptFromMarkingExciseExemptArt421_2, []⟩ := by
  rfl

/-- **U3 (`Art. 423(4)`)**: Manufactured tobacco with a damaged or non-conforming stamp is universally
    deemed unmarked and blocked from release for consumption or import. -/
theorem art423_4_damaged_tobacco_stamp_deemed_unmarked (op : Art422OperatorRole) (vis dmg : Option Bool) :
    evalArt421To423MarkingScopeAndValidity
      ⟨.manufacturedTobaccoArt421_1_b, op, vis, dmg, some false⟩ =
      .value ⟨.deemedUnmarkedDamagedOrNonCompliantArt423_4ReleaseBlockedArt421_3, []⟩ := by
  rfl

/-- **U4 (`Art. 426(2),(4)`)**: Exact nominal statutory concentrations (14 mg/L ACCUTRACE™ PLUS,
    10.64 mg/L butoxybenzene, 7 mg/L Solvent Yellow 124, 25 mg/L Solvent Blue 35) and their ±10%
    boundaries are kernel-verified. -/
theorem art426_nominal_and_boundary_concentrations :
    isAccutracePlusMarkerCompliant ((63 : Rat) / 5) = true ∧
    isAccutracePlusMarkerCompliant ((77 : Rat) / 5) = true ∧
    isButoxybenzeneCompliant ((1197 : Rat) / 125) = true ∧
    isButoxybenzeneCompliant ((1463 : Rat) / 125) = true ∧
    isSolventYellow124Compliant ((63 : Rat) / 10) = true ∧
    isSolventYellow124Compliant ((77 : Rat) / 10) = true ∧
    isSolventBlue35Compliant ((45 : Rat) / 2) = true ∧
    isSolventBlue35Compliant ((55 : Rat) / 2) = true := by
  decide +kernel

/-- **U5 (`Art. 427(5^1)`)**: From 1 June 2024 onward, Solvent Yellow 124 is universally prohibited
    at every valid concentration. -/
theorem art427_5_1_solvent_yellow_prohibited_from_june_2024
    (mg : Option Rat) (valid : mg.any (· < 0) = false) (dt : Day) (hdt : dt ≥ ymd 2024 6 1)
    (dye : Art426DyeMeasurement) (tr coa : Option Bool) (appDate : Option Day) :
    Core.Verdict.bind (evalArt426FuelMarkerDyeAndSupplierReg
      ⟨.solventYellow124TransitionalArt427_5_1 mg (some dt), dye, tr, coa, appDate⟩)
      (fun r => .value r.markerStatus) =
      .value .prohibitedSolventYellow124ExpiredFrom1June2024Art427_5_1 := by
  simp [evalArt426FuelMarkerDyeAndSupplierReg, Core.Verdict.bind, valid, hdt]

/-- **U6 (`Art. 427(6),(7)`)**: Using any neutralizing substance or process is universally prohibited
    and triggers diesel-rate excise liability under Art. 427(7). -/
theorem art427_6_neutralization_always_prohibited_with_diesel_rate
    (op : Art427OperationKind) (exc : Option Art425ExceptionGround) (buyer mk supv rec tr : Option Bool) :
    evalArt427FuelMarkingComplianceAndDieselRate ⟨op, exc, buyer, mk, tr, some true, supv, rec⟩ =
      .value ⟨.prohibitedNeutralizationUsedArt427_6, .dieselRateExciseDueArt427_7, []⟩ := by
  rfl

/-- Kernel-checked concrete regressions across Art. 421/424 deadlines, Art. 425 exceptions, and Art. 426 tolerances. -/
theorem art420_427_checks :
    -- 1. Art. 421(1)(a) / HG pct. 147(c): 10% ABV beverage is exempt
    (evalArt421To423MarkingScopeAndValidity
      ⟨.intermediateOrEthylAlcoholArt421_1_a (some (10 : Rat)) (some ((7 : Rat) / 10)) none none,
       .authorizedWarehousekeeper, none, none, none⟩ =
      .value ⟨.exemptFromMarkingHgPct147OrOutsideArt421, []⟩) ∧
    -- Last day of use falls on Saturday 15 August. The return period runs from Monday 17 August.
    (sixMonths (some (ymd 2026 2 15)) = some (ymd 2026 8 17)) ∧
    (sixMonths (some (ymd 2026 8 17)) = some (ymd 2027 2 17)) ∧
    (evalArt421To423MarkingScopeAndValidity
      ⟨.intermediateOrEthylAlcoholArt421_1_a (some 40) (some 0) none none,
        .authorizedWarehousekeeper, some true, some true, some true⟩ = .blocked (.conflict 42101 42101)) ∧
    (evalArt427FuelMarkingComplianceAndDieselRate
      ⟨.domesticFiscalWarehouseMarkingArt427_1_2, some .noExceptionApplies, some true,
       none, none, none, none, some false⟩ =
      .value ⟨.breachMissingStrictUsageRecordsArt427_3, .undeterminedNeedsEvidence,
              [.inputFact "f_neutralizing_substance_or_process_used_art427_6" [],
               .inputFact "f_properly_marked_colored_and_homogenized" [],
               .inputFact "f_fiscal_supervision_and_pct155_procedures_met_art427_2" [],
               .inputFact "f_substances_bought_from_registered_trader_art427_5" []]⟩) ∧
    (evalArt426FuelMarkerDyeAndSupplierReg
      ⟨.accutracePlusMarkerMgPerLitre (some (-1)), .solventBlue35OrEquivalentMgPerLitre (some (-1)),
       none, none, none⟩ =
      .value ⟨.invalidMarkerConcentration, .invalidDyeConcentration,
              .undeterminedNeedsEvidence, none, false,
              [.inputFact "f_trader_registered_at_customs_art426_5" [],
               .inputFact "f_has_iso17025_or_manufacturer_coa_pct154_4" []]⟩) ∧
    -- 3. Art. 425(2)(e): fixed-pipeline fuel transport exempt from marking/coloring
    (evalArt425FuelMarkingScopeAndExceptions ⟨some true, .transportedViaFixedPipelinesArt425_2_e⟩ =
      .value ⟨.exemptFromMarkingAndColoringArt425_2, []⟩) ∧
    -- 4. Art. 426(2),(4),(5): 12.5 mg/L ACCUTRACE (< 12.6) fails; 25 mg/L Solvent Blue 35 passes; 2-working-day reg from 2026-05-29 (Fri) skipping 2026-06-01 holiday -> 2026-06-03 (Wed)
    (evalArt426FuelMarkerDyeAndSupplierReg
      ⟨.accutracePlusMarkerMgPerLitre (some ((25 : Rat) / 2)),
       .solventBlue35OrEquivalentMgPerLitre (some (25 : Rat)),
       some true, some true, some (ymd 2026 5 29)⟩ =
      .value ⟨.nonCompliantMarkerOutOfTolerance10Pct,
              .compliantSolventBlue35Art426_3_4,
              .compliantRegisteredWithCoaArt426_5Pct154,
              some (ymd 2026 6 3), false, []⟩) ∧
    -- 5. Art. 427(5^1): Solvent Yellow 124 at 7 mg/L on 2024-05-31 compliant
    (evalArt426FuelMarkerDyeAndSupplierReg
      ⟨.solventYellow124TransitionalArt427_5_1 (some (7 : Rat)) (some (ymd 2024 5 31)),
       .solventBlue35OrEquivalentMgPerLitre (some (25 : Rat)),
       some true, some true, some (ymd 2024 5 15)⟩ =
      .value ⟨.compliantTransitionalSolventYellow124PreJune2024Art427_5_1,
              .compliantSolventBlue35Art426_3_4,
              .compliantRegisteredWithCoaArt426_5Pct154,
              none, true, []⟩) := by
  decide +kernel

theorem art420_427_missing_facts_checks :
    (match evalArt420ExemptEndUserMovement
      ⟨.fromEndUserOwnImportPct142_2 none, none⟩ with
    | .value r => r.missingFacts ==
        [.inputFact "f_channel_from_end_user_own_import_pct142_2_covered_by_written_customs_sad" [],
         .inputFact "f_customs_notified_and_held_up_to24h_at_arrival_pct142_5" []]
    | _ => false) = true ∧
    (match evalArt424MarkingIssuanceAndReturn
      ⟨.authorizedWarehousekeeper, some true, none, some true, some false, none,
       none, none, none, none, none, some false, none, some 2, none, none, none⟩ with
    | .value r => r.issuanceStatus == .eligibleForCustomsApprovalAndPrinterIssuanceArt424_1_3 &&
        r.missingFacts ==
          [.inputFact "f_complete_order_note_date" [],
           .inputFact "f_printer_order_receipt_date" [],
           .inputFact "f_markings_on_monthly_releases" []]
    | _ => false) = true ∧
    (match evalArt426FuelMarkerDyeAndSupplierReg
      ⟨.accutracePlusMarkerMgPerLitre (some 14), .solventBlue35OrEquivalentMgPerLitre (some 25),
       some true, some true, none⟩ with
    | .value r => r.missingFacts == [.inputFact "f_trader_registration_app_date" []]
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art420_427
