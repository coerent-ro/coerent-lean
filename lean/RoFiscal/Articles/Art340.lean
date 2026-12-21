-- ABOUTME: Implements Fiscal Code Art. 340 release-for-consumption events, warehouse termination, destruction/loss, partial natural loss, and cigarette anti-forestalling rules.
-- ABOUTME: Pins all 18 active Art. 340 statutory leaves against RoFiscal.Generated.CF.T09.tree with explicit pendingEvidence/notApplicable outcomes, OUG 68/2025 2026-07-01 commencement gate, and kernel-checked proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve

namespace RoFiscal.Articles.Art340

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 18 active leaves of Fiscal Code Art. 340 (Legea 227/2015, 10 Dec 2026 snapshot) pinned and
kernel-verified against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art340Cites : List Cite := [
  { art := 34000, para :=  100, textSha := 0x86936ec0354df3997b1dc2ce970ea4c3830711acbdb32962febfcbfce3acf221 }, -- Art. 340(1)
  { art := 34000, para :=  200, textSha := 0xd855d456ad297256974d5286c28ce001ab869c4e0a7f73f22f2726b7a110660f }, -- Art. 340(2)
  { art := 34000, para :=  300, textSha := 0xc6ed531710c4ca6952bb4a7aff60fd94952b0da267f2117519c756ed92cd1ede }, -- Art. 340(3)
  { art := 34000, para :=  400, textSha := 0x45eddc0db2b941437436364717ceed5709c4d4ff008915db640d6c03584ea94a }, -- Art. 340(4)
  { art := 34000, para :=  500, textSha := 0xef12aaa96c938a4eb170aed213a9d056e1636431be5ba141117404e302f66ab8 }, -- Art. 340(5)
  { art := 34000, para :=  600, textSha := 0xaf19dac19d48f795fb9febcfeef719901938a3ab73e89c24bea1bcf792aa807b }, -- Art. 340(6)
  { art := 34000, para :=  601, textSha := 0x5ed7db21c2a5d619ceee1b14a6651c2a28f27a19d5f5a2c7bb03ff8d95e310ab }, -- Art. 340(6^1)
  { art := 34000, para :=  700, textSha := 0xb47f85ee46fa17462881022a80f6f8b88fab59d3933cd78ff3101c34e11cb861 }, -- Art. 340(7)
  { art := 34000, para :=  800, textSha := 0xf434d83d5d80fa77fdb1d717790b2609394864941bfd201f47277bbce6c99b77 }, -- Art. 340(8)
  { art := 34000, para :=  900, textSha := 0x3991a92f3afae30575ac7925df82b0c15882f5851034a6df3ddbbff002e0845e }, -- Art. 340(9)
  { art := 34000, para := 1000, textSha := 0x1053a65c133e45fac430728feffe861d4893e24e2928c0dfc5cdbf819efce548 }, -- Art. 340(10)
  { art := 34000, para := 1100, textSha := 0xdd94d306e8b09cf3b0969eb75024be5de6a08ecda01622c9e4b4c776f82ebf82 }, -- Art. 340(11)
  { art := 34000, para := 1101, textSha := 0x2fec424b2b9ada9184262c02a88d674c009c1d7f8b9f82941905d687a03f60b4 }, -- Art. 340(11^1)
  { art := 34000, para := 1102, textSha := 0xa25eec34d2c325edf48b5cd90fc5092f1a2bb01d0dd7022898933d975452e17c }, -- Art. 340(11^2)
  { art := 34000, para := 1103, textSha := 0xf12071948e5f5470a8f6cd0f75955bf1566bf787050960959873b1ca4c45996f }, -- Art. 340(11^3)
  { art := 34000, para := 1200, textSha := 0x94a7e0799ac3432c696469fc7e159dbeaf0cd7e1179fe8793a4f3413bc23e7df }, -- Art. 340(12)
  { art := 34000, para := 1300, textSha := 0xa218b4c2de0f728fe4365646acbe8133ae125eddfeb07655c86e3e025a87c958 }, -- Art. 340(13)
  { art := 34000, para := 1400, textSha := 0xa3d25937126fce13ae35c55f2fe2e89ddab3fbad1574aa7700e141b054d0875b }  -- Art. 340(14)
]

theorem art340_cites_count : art340Cites.length = 18 := by
  decide +kernel

theorem art340_cites_fresh :
    art340Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art340_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 34000, para := 100, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Typed Outcomes & Calendar Helpers
-/

inductive Art340BoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art340DateStatus where
  | determined (day : Day)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art340QtyStatus where
  | determined (qty : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art340AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

private def shiftMonthStart (y : Int) (m : Nat) (deltaMonths : Int) : Int × Nat :=
  let total : Int := y * 12 + ((m : Int) - 1) + deltaMonths
  let ny : Int := total / 12
  let nm0 : Int := total - ny * 12
  (ny, nm0.toNat + 1)

private def addCalendarMonths (d : Day) (months : Nat) : Day :=
  let (y, m, dom) := Core.dayToYmd d
  let (ny, nm) := shiftMonthStart y m (months : Int)
  ymd ny nm (min dom (daysInMonth ny nm))

private def subtractCalendarMonths (d : Day) (months : Nat) : Day :=
  let (y, m, dom) := Core.dayToYmd d
  let (ny, nm) := shiftMonthStart y m (-(months : Int))
  ymd ny nm (min dom (daysInMonth ny nm))

/-- OUG 68/2025 Art. I pct. 1 & Art. V(1)(b): Art. 340(13)-(14) enter into force on 1 July 2026. -/
private def art340_13_14CommencementDay : Day := ymd 2026 7 1

/-!
## 3. Core Release-for-Consumption Events, Exit Timing, Misuse, Energy Trigger, Suspended Movements & Non-EU Fueling (`Art. 340(1)-(5), (9), (12)`)
-/

inductive Art340EventKind where
  | exitFromSuspension
  | holdingOrStorageOutsideSuspension
  | productionOrTransformationOutsideSuspension
  | importOrIrregularEntry
  | warehouseInternalUse
  | commercialHoldingFromOtherEuMs
  | exemptOrExceptedProductUse
  | energyProductOfferOrFuelUse
  | suspendedMovementFromWarehouse
  | energyFuelingNonEuVesselOrAircraft
deriving DecidableEq, Repr

inductive Art340SuspensionExitTiming where
  | registeredConsigneeReceiptArt401_2a2
  | exemptConsigneeReceiptArt401_2a4
  | directDeliveryPlaceReceiptArt401_3
  | otherExitFromSuspension
deriving DecidableEq, Repr

inductive Art340ImportEntryKind where
  | regularImport
  | irregularEntry
deriving DecidableEq, Repr

inductive Art340Ucc124ExtinguishmentGround where
  | noneOrNotExtinguished
  | ucc124_1_eConfiscationOrSeizure
  | ucc124_1_fDestructionOrAbandonmentToState
  | ucc124_1_gDestructionOrLossNatureUnforeseeableForceMajeureOrCustomsInstruction
  | ucc124_1_kArt79GoodsLeftEuUnusedUnconsumedNoDeception
  | ucc124_1_hNonComplianceWithoutSignificantEffectNotArt340_1_d
  | otherUccGroundOutsideArt340_1_d
deriving DecidableEq, Repr

inductive Art340EuHoldingPurpose where
  | establishedCommercialHoldingArt414_417
  | privatePersonalUseWithinArt413Limits
  | disputedPersonalTransportExceedingArt413Limits
deriving DecidableEq, Repr

inductive Art340SuspendedDestination where
  | anotherTaxWarehouseRoOrEu
  | registeredConsigneeOtherEuMs
  | territoryOutsideEu
  | art395ExemptBeneficiaryArt401_2a4
  | directDeliveryPlaceArt401_3
  | otherDestination
deriving DecidableEq, Repr

inductive Art340VesselAircraftOp where
  | warehouseMovementForFueling
  | directFuelingOperation
deriving DecidableEq, Repr

inductive Art340ExitTimingBasis where
  | receiptByRegisteredConsignee
  | receiptByArt395ExemptConsignee
  | receiptAtDirectDeliveryPlace
  | generalExitMoment
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art340ReleaseStatus where
  | releaseForConsumption
  | exitAtExemptBeneficiaryReceiptSubjectToArt395Exemption
  | excisePaymentDueOnContraryUseArt340_4
  | notReleaseForConsumption
  | notReleaseOtherLawfulSection16Movement
  | notReleaseAssimilatedToExportArt340_12Sentence1
  | fuelingAssimilatedToExportArt340_12Sentence2
  | outsideArt340_4ReferGeneralRules
  | outsideArt340_9ReferSection16OrArt412
  | outsideArt340_12ReferIndependentReleaseGround
  | referCommercialStatusArt413_414_417
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art340ReleaseEventFacts where
  eventKind : Art340EventKind
  eventDay : Option Day
  exitTimingScenario : Option Art340SuspensionExitTiming
  receiptAndOriginConditionsMetArt340_3 : Option Bool
  exciseAlreadyCollectedUnderEuAndChapterI : Option Bool
  entryKind : Option Art340ImportEntryKind
  placedImmediatelyUnderSuspension : Option Bool
  ucc124ExtinguishmentGround : Option Art340Ucc124ExtinguishmentGround
  usedAsRawMaterialInWarehouse : Option Bool
  releasedInOtherEuMs : Option Bool
  euHoldingPurpose : Option Art340EuHoldingPurpose
  exciseCollectedInRomania : Option Bool
  productHeldUnderExemptionOrExceptionArt340_4 : Option Bool
  usedContraryToExemptionOrException : Option Bool
  excisePreviouslyChargeable : Option Bool
  offeredOrUsedAsMotorOrHeatingFuel : Option Bool
  suspendedDestination : Option Art340SuspendedDestination
  section16ConditionsMet : Option Bool
  isEnergyProduct : Option Bool
  destinationOutsideEu : Option Bool
  vesselAircraftOperationKind : Option Art340VesselAircraftOp
deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

structure Art340ReleaseEventResult where
  status : Art340ReleaseStatus
  isReleaseForConsumption : Art340BoolStatus
  excisePaymentTriggeredArt340_4 : Art340BoolStatus
  assimilatedToExportArt340_12 : Art340BoolStatus
  exitTimingBasisArt340_3 : Art340ExitTimingBasis
  releaseDay : Art340DateStatus
  contraryUseEventDayArt340_4 : Art340DateStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def mkRelRes
    (status : Art340ReleaseStatus)
    (isRel : Art340BoolStatus)
    (pay4 : Art340BoolStatus := .notApplicable)
    (exp12 : Art340BoolStatus := .notApplicable)
    (basis : Art340ExitTimingBasis := .notApplicable)
    (day : Art340DateStatus := .notApplicable)
    (contraryDay : Art340DateStatus := .notApplicable)
    (missing : List FactKey := []) : Art340ReleaseEventResult :=
  { status := status
  , isReleaseForConsumption := isRel
  , excisePaymentTriggeredArt340_4 := pay4
  , assimilatedToExportArt340_12 := exp12
  , exitTimingBasisArt340_3 := basis
  , releaseDay := day
  , contraryUseEventDayArt340_4 := contraryDay
  , missingFacts := missing }

private def art340ReleaseMissingFacts (f : Art340ReleaseEventFacts) : List FactKey :=
  match f.eventKind with
  | .exitFromSuspension =>
      match f.exitTimingScenario with
      | none => [.inputFact "f_exit_timing_scenario" []]
      | some .otherExitFromSuspension =>
          missingIfNone (.inputFact "f_event_date" []) f.eventDay
      | some _ =>
          missingIfNone (.inputFact "f_receipt_and_origin_conditions_met_art340_3" [])
            f.receiptAndOriginConditionsMetArt340_3 ++
          missingIfNone (.inputFact "f_event_date" []) f.eventDay
  | .holdingOrStorageOutsideSuspension =>
      if f.exciseAlreadyCollectedUnderEuAndChapterI == some false then
        missingIfNone (.inputFact "f_event_date" []) f.eventDay
      else
        missingIfNone (.inputFact "f_excise_already_collected_under_eu_and_chapter_i" [])
          f.exciseAlreadyCollectedUnderEuAndChapterI
  | .productionOrTransformationOutsideSuspension =>
      missingIfNone (.inputFact "f_event_date" []) f.eventDay
  | .importOrIrregularEntry =>
      match f.entryKind with
      | none => [.inputFact "f_entry_kind" []]
      | some .regularImport =>
          if f.placedImmediatelyUnderSuspension == some false then
            missingIfNone (.inputFact "f_event_date" []) f.eventDay
          else
            missingIfNone (.inputFact "f_placed_immediately_under_suspension" [])
              f.placedImmediatelyUnderSuspension
      | some .irregularEntry =>
          match f.ucc124ExtinguishmentGround with
          | some .noneOrNotExtinguished
          | some .ucc124_1_hNonComplianceWithoutSignificantEffectNotArt340_1_d
          | some .otherUccGroundOutsideArt340_1_d =>
              missingIfNone (.inputFact "f_event_date" []) f.eventDay
          | _ =>
              missingIfNone (.inputFact "f_ucc124_extinguishment_ground" []) f.ucc124ExtinguishmentGround
  | .warehouseInternalUse =>
      if f.usedAsRawMaterialInWarehouse == some false then
        missingIfNone (.inputFact "f_event_date" []) f.eventDay
      else
        missingIfNone (.inputFact "f_used_as_raw_material_in_warehouse" []) f.usedAsRawMaterialInWarehouse
  | .commercialHoldingFromOtherEuMs =>
      if f.releasedInOtherEuMs == some true &&
          f.euHoldingPurpose == some .establishedCommercialHoldingArt414_417 &&
          f.exciseCollectedInRomania == some false then
        missingIfNone (.inputFact "f_event_date" []) f.eventDay
      else
        missingIfNone (.inputFact "f_released_in_other_eu_ms" []) f.releasedInOtherEuMs ++
        missingIfNone (.inputFact "f_eu_holding_purpose" []) f.euHoldingPurpose ++
        missingIfNone (.inputFact "f_excise_collected_in_romania" []) f.exciseCollectedInRomania
  | .exemptOrExceptedProductUse =>
      if f.productHeldUnderExemptionOrExceptionArt340_4 == some true &&
          f.usedContraryToExemptionOrException == some true then
        missingIfNone (.inputFact "f_event_date" []) f.eventDay
      else
        missingIfNone (.inputFact "f_product_held_under_exemption_or_exception_art340_4" [])
          f.productHeldUnderExemptionOrExceptionArt340_4 ++
        missingIfNone (.inputFact "f_used_contrary_to_exemption_or_exception" [])
          f.usedContraryToExemptionOrException
  | .energyProductOfferOrFuelUse =>
      if f.isEnergyProduct.isNone then
        [.inputFact "f_is_energy_product" []]
      else if f.excisePreviouslyChargeable == some false &&
          f.offeredOrUsedAsMotorOrHeatingFuel == some true then
        missingIfNone (.inputFact "f_event_date" []) f.eventDay
      else
        missingIfNone (.inputFact "f_excise_previously_chargeable" []) f.excisePreviouslyChargeable ++
        missingIfNone (.inputFact "f_offered_or_used_as_motor_or_heating_fuel" [])
          f.offeredOrUsedAsMotorOrHeatingFuel
  | .suspendedMovementFromWarehouse =>
      missingIfNone (.inputFact "f_suspended_destination" []) f.suspendedDestination ++
      missingIfNone (.inputFact "f_section16_conditions_met" []) f.section16ConditionsMet
  | .energyFuelingNonEuVesselOrAircraft =>
      missingIfNone (.inputFact "f_is_energy_product" []) f.isEnergyProduct ++
      missingIfNone (.inputFact "f_destination_outside_eu" []) f.destinationOutsideEu ++
      missingIfNone (.inputFact "f_vessel_aircraft_operation_kind" []) f.vesselAircraftOperationKind

/-- Evaluates `Art. 340(1)-(5), (9), (12)`:
    - `(1)(a)` + `(3)(a)-(c)`: requires explicit exit scenario and event date; distinguishes registered
      consignee receipt, Art. 395 exempt beneficiary receipt (subject to Art. 395 exemption, not implying
      duty payable by an exempt beneficiary), direct delivery receipt (subject to another-MS origin and
      Art. 371(2)/401(3)/HG 124 limits including manufactured tobacco exclusion), and general exit.
    - `(1)(b)-(e)`: holding/storage outside suspension without collected excise, production/transformation
      outside suspension, regular import vs irregular entry with explicit UCC Art. 124(1)(e),(f),(g),(k)
      ground check, and warehouse internal use other than raw material.
    - `(2)`: commercial holding from another EU MS; refers disputed personal transport above Art. 413
      indicative limits to Art. 413/414/417 assessment.
    - `(4)`: separates exemption/exception entitlement, contrary use, and the express excise payment
      consequence (with HG 73/89 recovery where applicable).
    - `(5)`: rejects contradictory non-energy input, preserves prior-charge veto, and records first
      offer/use day.
    - `(9)`: separates the 3 Art. 340(9) destinations, other lawful Section 16 destinations (such as
      Art. 395 exempt beneficiary under Art. 401(2)(a) pct. 4), and non-qualifying movements referred to
      Section 16 / Art. 412 rather than fabricating release on dispatch.
    - `(12)`: separates sentence-1 warehouse movement non-release + export assimilation from sentence-2
      direct fueling export assimilation; never fabricates release when non-EU destination or energy
      status is false, and keeps export assimilation pending when evidence is missing. -/
private def evalArt340ReleaseEventCore (f : Art340ReleaseEventFacts) : Art340ReleaseEventResult :=
  match f.eventKind with
  | .exitFromSuspension =>
      match f.exitTimingScenario with
      | none =>
          mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .pendingEvidence .pendingEvidence
      | some .otherExitFromSuspension =>
          match f.eventDay with
          | some d =>
              mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .generalExitMoment (.determined d)
          | none =>
              mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .generalExitMoment .pendingEvidence
      | some .registeredConsigneeReceiptArt401_2a2 =>
          match f.receiptAndOriginConditionsMetArt340_3, f.eventDay with
          | some true, some d =>
              mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .receiptByRegisteredConsignee (.determined d)
          | some false, _ =>
              mkRelRes .outsideArt340_9ReferSection16OrArt412 .pendingEvidence .notApplicable .notApplicable .receiptByRegisteredConsignee .pendingEvidence
          | _, _ =>
              mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .receiptByRegisteredConsignee .pendingEvidence
      | some .exemptConsigneeReceiptArt401_2a4 =>
          match f.receiptAndOriginConditionsMetArt340_3, f.eventDay with
          | some true, some d =>
              mkRelRes .exitAtExemptBeneficiaryReceiptSubjectToArt395Exemption .yes .notApplicable .notApplicable .receiptByArt395ExemptConsignee (.determined d)
          | some false, _ =>
              mkRelRes .outsideArt340_9ReferSection16OrArt412 .pendingEvidence .notApplicable .notApplicable .receiptByArt395ExemptConsignee .pendingEvidence
          | _, _ =>
              mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .receiptByArt395ExemptConsignee .pendingEvidence
      | some .directDeliveryPlaceReceiptArt401_3 =>
          match f.receiptAndOriginConditionsMetArt340_3, f.eventDay with
          | some true, some d =>
              mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .receiptAtDirectDeliveryPlace (.determined d)
          | some false, _ =>
              mkRelRes .outsideArt340_9ReferSection16OrArt412 .pendingEvidence .notApplicable .notApplicable .receiptAtDirectDeliveryPlace .pendingEvidence
          | _, _ =>
              mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .receiptAtDirectDeliveryPlace .pendingEvidence
  | .holdingOrStorageOutsideSuspension =>
      match f.exciseAlreadyCollectedUnderEuAndChapterI with
      | some true => mkRelRes .notReleaseForConsumption .no
      | some false =>
          match f.eventDay with
          | some d => mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .notApplicable (.determined d)
          | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
      | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
  | .productionOrTransformationOutsideSuspension =>
      match f.eventDay with
      | some d => mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .notApplicable (.determined d)
      | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
  | .importOrIrregularEntry =>
      match f.entryKind with
      | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
      | some .regularImport =>
          match f.placedImmediatelyUnderSuspension with
          | some true => mkRelRes .notReleaseForConsumption .no
          | some false =>
              match f.eventDay with
              | some d => mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .notApplicable (.determined d)
              | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
          | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
      | some .irregularEntry =>
          match f.ucc124ExtinguishmentGround with
          | some .ucc124_1_eConfiscationOrSeizure
          | some .ucc124_1_fDestructionOrAbandonmentToState
          | some .ucc124_1_gDestructionOrLossNatureUnforeseeableForceMajeureOrCustomsInstruction
          | some .ucc124_1_kArt79GoodsLeftEuUnusedUnconsumedNoDeception =>
              mkRelRes .notReleaseForConsumption .no
          | some .noneOrNotExtinguished
          | some .ucc124_1_hNonComplianceWithoutSignificantEffectNotArt340_1_d
          | some .otherUccGroundOutsideArt340_1_d =>
              match f.eventDay with
              | some d => mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .notApplicable (.determined d)
              | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
          | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
  | .warehouseInternalUse =>
      match f.usedAsRawMaterialInWarehouse with
      | some true => mkRelRes .notReleaseForConsumption .no
      | some false =>
          match f.eventDay with
          | some d => mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .notApplicable (.determined d)
          | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
      | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
  | .commercialHoldingFromOtherEuMs =>
      match f.releasedInOtherEuMs, f.euHoldingPurpose, f.exciseCollectedInRomania with
      | some false, _, _
      | _, some .privatePersonalUseWithinArt413Limits, _
      | _, _, some true =>
          mkRelRes .notReleaseForConsumption .no
      | _, some .disputedPersonalTransportExceedingArt413Limits, _ =>
          mkRelRes .referCommercialStatusArt413_414_417 .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
      | some true, some .establishedCommercialHoldingArt414_417, some false =>
          match f.eventDay with
          | some d => mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .notApplicable (.determined d)
          | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
      | _, _, _ =>
          mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
  | .exemptOrExceptedProductUse =>
      match f.productHeldUnderExemptionOrExceptionArt340_4, f.usedContraryToExemptionOrException with
      | some false, _ =>
          mkRelRes .outsideArt340_4ReferGeneralRules .pendingEvidence .no
      | some true, some false =>
          mkRelRes .notReleaseForConsumption .no .no
      | some true, some true =>
          match f.eventDay with
          | some d => mkRelRes .excisePaymentDueOnContraryUseArt340_4 .notApplicable .yes .notApplicable .notApplicable .notApplicable (.determined d)
          | none => mkRelRes .needsEvidence .notApplicable .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
      | _, _ =>
          mkRelRes .needsEvidence .pendingEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
  | .energyProductOfferOrFuelUse =>
      match f.isEnergyProduct with
      | some false =>
          mkRelRes .invalidInput .notApplicable
      | none =>
          mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
      | some true =>
          match f.excisePreviouslyChargeable, f.offeredOrUsedAsMotorOrHeatingFuel with
          | some true, _ | _, some false =>
              mkRelRes .notReleaseForConsumption .no
          | some false, some true =>
              match f.eventDay with
              | some d => mkRelRes .releaseForConsumption .yes .notApplicable .notApplicable .notApplicable (.determined d)
              | none => mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
          | _, _ =>
              mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
  | .suspendedMovementFromWarehouse =>
      match f.suspendedDestination, f.section16ConditionsMet with
      | some .anotherTaxWarehouseRoOrEu, some true
      | some .registeredConsigneeOtherEuMs, some true
      | some .territoryOutsideEu, some true =>
          mkRelRes .notReleaseForConsumption .no
      | some .art395ExemptBeneficiaryArt401_2a4, some true
      | some .directDeliveryPlaceArt401_3, some true =>
          mkRelRes .notReleaseOtherLawfulSection16Movement .no
      | some .otherDestination, _ | _, some false =>
          mkRelRes .outsideArt340_9ReferSection16OrArt412 .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
      | _, _ =>
          mkRelRes .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .pendingEvidence
  | .energyFuelingNonEuVesselOrAircraft =>
      match f.isEnergyProduct, f.destinationOutsideEu, f.vesselAircraftOperationKind with
      | some false, _, _ | _, some false, _ =>
          mkRelRes .outsideArt340_12ReferIndependentReleaseGround .pendingEvidence .notApplicable .no .notApplicable .pendingEvidence
      | some true, some true, some .warehouseMovementForFueling =>
          mkRelRes .notReleaseAssimilatedToExportArt340_12Sentence1 .no .notApplicable .yes
      | some true, some true, some .directFuelingOperation =>
          mkRelRes .fuelingAssimilatedToExportArt340_12Sentence2 .notApplicable .notApplicable .yes
      | _, _, _ =>
          mkRelRes .needsEvidence .pendingEvidence .notApplicable .pendingEvidence .notApplicable .pendingEvidence

def evalArt340ReleaseEvent (f : Art340ReleaseEventFacts) : Art340ReleaseEventResult :=
  let res := evalArt340ReleaseEventCore f
  if res.status == .needsEvidence then { res with missingFacts := art340ReleaseMissingFacts f } else res

/-!
## 4. Warehouse Revocation, Annulment, Rejected Trial Production & Expiry (`Art. 340(6), (6^1), (7), (8)`)
-/

inductive Art340WarehouseTerminationKind where
  | revocationArt340_6
  | annulmentArt340_6
  | rejectedTrialProductionArt340_6_1
  | authorizationExpiryArt340_7
deriving DecidableEq, Repr

inductive Art340ReauthorizationStatus where
  | noWrittenApplicationFiled
  | writtenApplicationFiledPendingResolution
  | writtenApplicationFiledAndResolved
deriving DecidableEq, Repr

inductive Art340WarehouseTerminationStatus where
  | releaseForConsumption
  | deemedReleaseNonMarketableChargeabilityUnresolvedArt340_6_8
  | deemedReleaseTrialStockNonReleasableChargeabilityUnresolvedArt340_6_1
  | noReleaseNoStockHeld
  | noReleasePreviouslyChargeable
  | noReleaseAuthorizationValidOrReplaced
  | noReleaseExtendedUnderArt365_8
  | noReleaseNotTrialProductionStock
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art340WarehouseTerminationFacts where
  terminationKind : Art340WarehouseTerminationKind
  excisableStockHeldAtWarehouseAtRelevantTime : Option Bool
  excisePreviouslyChargeable : Option Bool
  meetsLegalMarketingConditionsArt340_8 : Option Bool
  meetsTrialStockReleasabilityConditionsArt340_6_1 : Option Bool
  rejectionDecisionEffectsEstablishedArt366 : Option Bool
  decisionCommunicationDay : Option Day
  decisionEffectiveDay : Option Day
  isTrialProductionByProposedWarehousekeeper : Option Bool
  asOfDay : Option Day
  authorizationExpiryDay : Option Day
  newAuthorizationIssued : Option Bool
  reauthorizationStatus : Option Art340ReauthorizationStatus
  writtenReauthCompliantWithHg35 : Option Bool
  reauthorizationApplicationDay : Option Day
  reauthorizationResolvedDay : Option Day
deriving DecidableEq, Repr

structure Art340WarehouseTerminationResult where
  status : Art340WarehouseTerminationStatus
  isReleaseForConsumption : Art340BoolStatus
  statedChargeabilityDateApplies : Art340BoolStatus
  chargeabilityDay : Art340DateStatus
  art365_8ExtensionActive : Art340BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def mkWhRes
    (status : Art340WarehouseTerminationStatus)
    (isRel : Art340BoolStatus)
    (dateApplies : Art340BoolStatus := .notApplicable)
    (day : Art340DateStatus := .notApplicable)
    (ext : Art340BoolStatus := .notApplicable)
    (missing : List FactKey := []) : Art340WarehouseTerminationResult :=
  { status := status
  , isReleaseForConsumption := isRel
  , statedChargeabilityDateApplies := dateApplies
  , chargeabilityDay := day
  , art365_8ExtensionActive := ext
  , missingFacts := missing }

private def art340WarehouseTerminationMissingFacts (f : Art340WarehouseTerminationFacts) : List FactKey :=
  if f.excisableStockHeldAtWarehouseAtRelevantTime.isNone || f.excisePreviouslyChargeable.isNone then
    missingIfNone (.inputFact "f_excisable_stock_held_at_warehouse_at_relevant_time" [])
      f.excisableStockHeldAtWarehouseAtRelevantTime ++
    missingIfNone (.inputFact "f_excise_previously_chargeable" []) f.excisePreviouslyChargeable
  else
    match f.terminationKind with
    | .revocationArt340_6 =>
        if f.decisionCommunicationDay.isNone || f.decisionEffectiveDay.isNone then
          missingIfNone (.inputFact "f_decision_communication_date" []) f.decisionCommunicationDay ++
          missingIfNone (.inputFact "f_decision_effective_date" []) f.decisionEffectiveDay
        else
          missingIfNone (.inputFact "f_meets_legal_marketing_conditions_art340_8" [])
            f.meetsLegalMarketingConditionsArt340_8
    | .annulmentArt340_6 =>
        if f.decisionCommunicationDay.isNone then
          [.inputFact "f_decision_communication_date" []]
        else
          missingIfNone (.inputFact "f_meets_legal_marketing_conditions_art340_8" [])
            f.meetsLegalMarketingConditionsArt340_8
    | .rejectedTrialProductionArt340_6_1 =>
        if f.isTrialProductionByProposedWarehousekeeper.isNone then
          [.inputFact "f_is_trial_production_by_proposed_warehousekeeper" []]
        else if f.rejectionDecisionEffectsEstablishedArt366 != some true || f.decisionEffectiveDay.isNone then
          missingIfNone (.inputFact "f_rejection_decision_effects_established_art366" [])
            f.rejectionDecisionEffectsEstablishedArt366 ++
          missingIfNone (.inputFact "f_decision_effective_date" []) f.decisionEffectiveDay
        else
          missingIfNone (.inputFact "f_meets_trial_stock_releasability_conditions_art340_6_1" [])
            f.meetsTrialStockReleasabilityConditionsArt340_6_1
    | .authorizationExpiryArt340_7 =>
        if f.asOfDay.isNone || f.authorizationExpiryDay.isNone then
          missingIfNone (.inputFact "f_as_of_date" []) f.asOfDay ++
          missingIfNone (.inputFact "f_authorization_expiry_date" []) f.authorizationExpiryDay
        else if f.newAuthorizationIssued.isNone then
          [.inputFact "f_new_authorization_issued" []]
        else
          match f.reauthorizationStatus with
          | none => [.inputFact "f_reauthorization_status" []]
          | some .writtenApplicationFiledPendingResolution =>
              missingIfNone (.inputFact "f_reauthorization_application_date" []) f.reauthorizationApplicationDay ++
              missingIfNone (.inputFact "f_written_reauth_compliant_with_hg35" []) f.writtenReauthCompliantWithHg35
          | some .writtenApplicationFiledAndResolved =>
              missingIfNone (.inputFact "f_reauthorization_application_date" []) f.reauthorizationApplicationDay ++
              missingIfNone (.inputFact "f_reauthorization_resolved_date" []) f.reauthorizationResolvedDay ++
              missingIfNone (.inputFact "f_written_reauth_compliant_with_hg35" []) f.writtenReauthCompliantWithHg35
          | some .noWrittenApplicationFiled => []

/-- Evaluates `Art. 340(6), (6^1), (7), (8)` with `Art. 365(7)-(8)` and `Art. 369(6)`:
    - Requires actual excisable stock possession at the warehouse/site at the relevant time AND prior
      non-chargeability across all 4 termination events.
    - `(6)` revocation & annulment (two-step structure): validates decision dates & possession FIRST
      (rejecting `decisionEffectiveDay < decisionCommunicationDay` BEFORE checking marketability),
      reports the deemed release event (`isReleaseForConsumption = .yes` under sentence 1), and then
      evaluates `Art. 340(8)` marketability to decide whether the stated chargeability date applies
      (`statedChargeabilityDateApplies = .yes` with date vs `.no` with date withheld/referred).
    - `(6^1)` rejected trial production (same two-step structure): validates trial production by
      proposed warehousekeeper, decision dates (`eff ≥ comm`), and established `Art. 366` rejection
      effects FIRST, then reports the deemed event separately from whether the stated chargeability
      date applies under `Art. 340(6^1)` trial-stock releasability.
    - `(7)` expiry: never shortens an unexpired authorization (`asOfDay ≤ authorizationExpiryDay`);
      requires explicit `reauthorizationStatus`; keeps missing `reauthorizationApplicationDay` pending
      (never treating omitted filing date as `invalidInput`!) while retaining vetoes for known reversed
      dates, future filing dates, and incompatible status/date combinations; if a timely renewal was
      refused before original expiry, earliest chargeability day is `max resDay (exp + 1) = exp + 1`. -/
private def evalArt340WarehouseTerminationReleaseCore (f : Art340WarehouseTerminationFacts) : Art340WarehouseTerminationResult :=
  match f.excisableStockHeldAtWarehouseAtRelevantTime with
  | some false => mkWhRes .noReleaseNoStockHeld .no
  | none => mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
  | some true =>
      match f.excisePreviouslyChargeable with
      | some true => mkWhRes .noReleasePreviouslyChargeable .no
      | none => mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
      | some false =>
          match f.terminationKind with
          | .revocationArt340_6 =>
              match f.decisionCommunicationDay, f.decisionEffectiveDay with
              | some comm, some eff =>
                  if eff < comm then
                    mkWhRes .invalidInput .notApplicable
                  else match f.meetsLegalMarketingConditionsArt340_8 with
                  | some true =>
                      mkWhRes .releaseForConsumption .yes .yes (.determined eff)
                  | some false =>
                      mkWhRes .deemedReleaseNonMarketableChargeabilityUnresolvedArt340_6_8 .yes .no .notApplicable
                  | none =>
                      mkWhRes .needsEvidence .yes .pendingEvidence .pendingEvidence
              | _, _ =>
                  mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence
          | .annulmentArt340_6 =>
              match f.decisionCommunicationDay with
              | none =>
                  mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence
              | some comm =>
                  match f.meetsLegalMarketingConditionsArt340_8 with
                  | some true =>
                      mkWhRes .releaseForConsumption .yes .yes (.determined comm)
                  | some false =>
                      mkWhRes .deemedReleaseNonMarketableChargeabilityUnresolvedArt340_6_8 .yes .no .notApplicable
                  | none =>
                      mkWhRes .needsEvidence .yes .pendingEvidence .pendingEvidence
          | .rejectedTrialProductionArt340_6_1 =>
              match f.isTrialProductionByProposedWarehousekeeper with
              | some false => mkWhRes .noReleaseNotTrialProductionStock .no
              | none => mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence
              | some true =>
                  let badOrder : Bool :=
                    match f.decisionCommunicationDay, f.decisionEffectiveDay with
                    | some comm, some eff => decide (eff < comm)
                    | _, _ => false
                  if badOrder then
                    mkWhRes .invalidInput .notApplicable
                  else match f.rejectionDecisionEffectsEstablishedArt366, f.decisionEffectiveDay with
                  | some true, some eff =>
                      match f.meetsTrialStockReleasabilityConditionsArt340_6_1 with
                      | some true =>
                          mkWhRes .releaseForConsumption .yes .yes (.determined eff)
                      | some false =>
                          mkWhRes .deemedReleaseTrialStockNonReleasableChargeabilityUnresolvedArt340_6_1 .yes .no .notApplicable
                      | none =>
                          mkWhRes .needsEvidence .yes .pendingEvidence .pendingEvidence
                  | _, _ =>
                      mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence
          | .authorizationExpiryArt340_7 =>
              match f.asOfDay, f.authorizationExpiryDay with
              | some cur, some exp =>
                  let badChronology : Bool :=
                    match f.reauthorizationApplicationDay, f.reauthorizationResolvedDay with
                    | some appDay, some resDay => decide (resDay < appDay) || decide (appDay > cur)
                    | some appDay, none => decide (appDay > cur)
                    | none, some _ => false
                    | none, none => false
                  let badStatusDates : Bool :=
                    match f.reauthorizationStatus with
                    | some .noWrittenApplicationFiled =>
                        f.reauthorizationApplicationDay.isSome || f.reauthorizationResolvedDay.isSome
                    | some .writtenApplicationFiledPendingResolution =>
                        f.reauthorizationResolvedDay.isSome
                    | _ => false
                  if badChronology || badStatusDates then
                    mkWhRes .invalidInput .notApplicable
                  else if cur ≤ exp then
                    mkWhRes .noReleaseAuthorizationValidOrReplaced .no .notApplicable .notApplicable .no
                  else match f.newAuthorizationIssued with
                  | some true =>
                      mkWhRes .noReleaseAuthorizationValidOrReplaced .no .notApplicable .notApplicable .no
                  | none =>
                      mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
                  | some false =>
                      match f.reauthorizationStatus with
                      | none =>
                          mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
                      | some .noWrittenApplicationFiled =>
                          mkWhRes .releaseForConsumption .yes .yes (.determined (exp + 1)) .no
                      | some .writtenApplicationFiledPendingResolution =>
                          match f.reauthorizationApplicationDay, f.writtenReauthCompliantWithHg35 with
                          | some appDay, some hgOk =>
                              if hgOk && decide (appDay + 60 ≤ exp) then
                                mkWhRes .noReleaseExtendedUnderArt365_8 .no .notApplicable .notApplicable .yes
                              else
                                mkWhRes .releaseForConsumption .yes .yes (.determined (exp + 1)) .no
                          | _, _ =>
                              mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
                      | some .writtenApplicationFiledAndResolved =>
                          match f.reauthorizationApplicationDay, f.reauthorizationResolvedDay, f.writtenReauthCompliantWithHg35 with
                          | some appDay, some resDay, some hgOk =>
                              let timely : Bool := hgOk && decide (appDay + 60 ≤ exp)
                              if timely && decide (cur < resDay) then
                                mkWhRes .noReleaseExtendedUnderArt365_8 .no .notApplicable .notApplicable .yes
                              else if timely then
                                let dueDay : Day := if resDay > exp + 1 then resDay else exp + 1
                                mkWhRes .releaseForConsumption .yes .yes (.determined dueDay) .no
                              else
                                mkWhRes .releaseForConsumption .yes .yes (.determined (exp + 1)) .no
                          | _, _, _ =>
                              mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
              | _, _ =>
                  mkWhRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence

def evalArt340WarehouseTerminationRelease (f : Art340WarehouseTerminationFacts) : Art340WarehouseTerminationResult :=
  let res := evalArt340WarehouseTerminationReleaseCore f
  if res.status == .needsEvidence then { res with missingFacts := art340WarehouseTerminationMissingFacts f } else res

/-!
## 5. Destruction / Irrecoverable Loss Under Suspension & Art. 348 Guarantee Release (`Art. 340(10), (11^3)`)
-/

inductive Art340DestructionCause where
  | fortuitousEventOrForceMajeure
  | authorizedDestructionByAuthority
  | otherCause
deriving DecidableEq, Repr

inductive Art340LossExtent where
  | totalLoss
  | partialLoss
deriving DecidableEq, Repr

inductive Art340CompetentMsBasis where
  | occurrenceMsCompetentAuthority
  | discoveryMsWhenOccurrenceCannotBeEstablished
  | unverifiedOrWrongAuthority
deriving DecidableEq, Repr

inductive Art340DestructionStatus where
  | excludedFromReleaseGuaranteeReleased
  | excludedFromReleaseGuaranteeEligibleAmountPending
  | excludedFromReleaseGuaranteeEvidenceAbsent
  | excludedFromReleaseNoGuaranteePosted
  | excludedFromReleaseNeedGuaranteeEvidence
  | outsideSuspensionScopeNotArt340_10
  | art340_10ExclusionNotMetReferOtherRulesOrAssessment
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art340DestructionFacts where
  underExciseSuspension : Option Bool
  cause : Art340DestructionCause
  unusableAsExcisableProducts : Option Bool
  lossExtent : Art340LossExtent
  totalConsignmentQty : Rat
  lostQty : Rat
  competentMsDetermination : Option Art340CompetentMsBasis
  proofAcceptedByCompetentAuthority : Option Bool
  art348GuaranteePosted : Option Bool
  appropriateGuaranteeEvidencePresented : Option Bool
  allocatedGuaranteeForLostGoodsLei : Option Rat
deriving DecidableEq, Repr

structure Art340DestructionResult where
  status : Art340DestructionStatus
  isReleaseForConsumption : Art340BoolStatus
  exemptLostQty : Art340QtyStatus
  taxableQty : Art340QtyStatus
  guaranteeReleaseEligibleArt340_11_3 : Art340BoolStatus
  guaranteeReleasedLei : Art340AmountStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def mkDestRes
    (status : Art340DestructionStatus)
    (isRel : Art340BoolStatus)
    (exempt : Art340QtyStatus := .notApplicable)
    (taxable : Art340QtyStatus := .notApplicable)
    (guarElig : Art340BoolStatus := .notApplicable)
    (guarLei : Art340AmountStatus := .notApplicable)
    (missing : List FactKey := []) : Art340DestructionResult :=
  { status := status
  , isReleaseForConsumption := isRel
  , exemptLostQty := exempt
  , taxableQty := taxable
  , guaranteeReleaseEligibleArt340_11_3 := guarElig
  , guaranteeReleasedLei := guarLei
  , missingFacts := missing }

/-- Evaluates `Art. 340(10)` and `Art. 340(11^3)`:
    - Enforces strict extent bounds (`totalLoss` requires `lostQty = totalConsignmentQty`;
      `partialLoss` requires `0 < lostQty < totalConsignmentQty`).
    - Separates non-suspended goods (`outsideSuspensionScopeNotArt340_10`) and unmet `Art. 340(10)`
      conditions (`art340_10ExclusionNotMetReferOtherRulesOrAssessment`) from a positive tax charge.
    - Distinguishes competent occurrence Member State vs discovery Member State when occurrence cannot
      be established (`Art. 340(11)` / `HG pct. 2`).
    - Releases the evidenced `Art. 348` guarantee allocation (no fabricated physical-quantity ratio)
      and distinguishes no posted guarantee, absent evidence, eligible-amount-pending, and released. -/
private def isInvalidDestructionInput (f : Art340DestructionFacts) : Bool :=
  let badGuar : Bool :=
    match f.allocatedGuaranteeForLostGoodsLei with
    | some g => decide (g < 0)
    | none => false
  let badExtent : Bool :=
    match f.lossExtent with
    | .totalLoss => decide (f.lostQty != f.totalConsignmentQty)
    | .partialLoss => decide (f.lostQty ≤ 0) || decide (f.lostQty ≥ f.totalConsignmentQty)
  f.totalConsignmentQty ≤ 0 || f.lostQty < 0 || f.lostQty > f.totalConsignmentQty || badGuar || badExtent

def evalArt340DestructionAndGuarantee (f : Art340DestructionFacts) : Art340DestructionResult :=
  if isInvalidDestructionInput f then
    mkDestRes .invalidInput .notApplicable
  else match f.underExciseSuspension with
  | some false =>
      mkDestRes .outsideSuspensionScopeNotArt340_10 .notApplicable
  | none =>
      mkDestRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
        (missingIfNone (.inputFact "f_under_excise_suspension" []) f.underExciseSuspension ++
         missingIfNone (.inputFact "f_unusable_as_excisable_products" []) f.unusableAsExcisableProducts ++
         missingIfNone (.inputFact "f_competent_ms_determination" []) f.competentMsDetermination ++
         missingIfNone (.inputFact "f_proof_accepted_by_competent_authority" []) f.proofAcceptedByCompetentAuthority)
  | some true =>
      if f.cause == .otherCause then
        mkDestRes .art340_10ExclusionNotMetReferOtherRulesOrAssessment .pendingEvidence .notApplicable .pendingEvidence .no .notApplicable
      else match f.unusableAsExcisableProducts, f.competentMsDetermination, f.proofAcceptedByCompetentAuthority with
      | some false, _, _
      | _, some .unverifiedOrWrongAuthority, _
      | _, _, some false =>
          mkDestRes .art340_10ExclusionNotMetReferOtherRulesOrAssessment .pendingEvidence .notApplicable .pendingEvidence .no .notApplicable
      | some true, some .occurrenceMsCompetentAuthority, some true
      | some true, some .discoveryMsWhenOccurrenceCannotBeEstablished, some true =>
          match f.art348GuaranteePosted with
          | some false =>
              mkDestRes .excludedFromReleaseNoGuaranteePosted .no (.determined f.lostQty) (.determined 0) .notApplicable .notApplicable
          | none =>
              mkDestRes .excludedFromReleaseNeedGuaranteeEvidence .no (.determined f.lostQty) (.determined 0) .pendingEvidence .pendingEvidence
                [.inputFact "f_art348_guarantee_posted" []]
          | some true =>
              match f.appropriateGuaranteeEvidencePresented with
              | some false =>
                  mkDestRes .excludedFromReleaseGuaranteeEvidenceAbsent .no (.determined f.lostQty) (.determined 0) .no (.determined 0)
              | none =>
                  mkDestRes .excludedFromReleaseNeedGuaranteeEvidence .no (.determined f.lostQty) (.determined 0) .pendingEvidence .pendingEvidence
                    [.inputFact "f_appropriate_guarantee_evidence_presented" []]
              | some true =>
                  match f.allocatedGuaranteeForLostGoodsLei with
                  | some alloc =>
                      mkDestRes .excludedFromReleaseGuaranteeReleased .no (.determined f.lostQty) (.determined 0) .yes (.determined alloc)
                  | none =>
                      mkDestRes .excludedFromReleaseGuaranteeEligibleAmountPending .no (.determined f.lostQty) (.determined 0) .yes .pendingEvidence
                        [.inputFact "f_allocated_guarantee_for_lost_goods_lei" []]
      | _, _, _ =>
          mkDestRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
            (missingIfNone (.inputFact "f_under_excise_suspension" []) f.underExciseSuspension ++
             missingIfNone (.inputFact "f_unusable_as_excisable_products" []) f.unusableAsExcisableProducts ++
             missingIfNone (.inputFact "f_competent_ms_determination" []) f.competentMsDetermination ++
             missingIfNone (.inputFact "f_proof_accepted_by_competent_authority" []) f.proofAcceptedByCompetentAuthority)

/-!
## 6. Partial Natural Loss During Suspended Movements (`Art. 340(11^1), (11^2)`)
-/

inductive Art340SuspendedMovementScope where
  | intraEuMovementArt340_11_1
  | domesticMovementArt340_11_2
deriving DecidableEq, Repr

inductive Art340NaturalLossProductCategory where
  | manufacturedTobaccoZeroThresholdReg2022_1636
  | otherExcisableProductWithEvidencedThreshold
deriving DecidableEq, Repr

inductive Art340NaturalLossStatus where
  | fullyExcludedWithinThreshold
  | excessAboveThresholdReleased
  | thresholdProtectionRemovedReferFraudOrIrregularityAssessment
  | outsideSuspensionScopeNotArt340_11
  | notDueToNatureReferArt340_10OrOtherRules
  | thresholdEvidenceMissingReferTechnicalNorms
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art340PartialNaturalLossFacts where
  movementScope : Art340SuspendedMovementScope
  productCategory : Art340NaturalLossProductCategory
  underExciseSuspension : Option Bool
  dueToNatureOfProducts : Option Bool
  totalDispatchedQty : Rat
  partialLossQty : Rat
  commonPartialLossThresholdQty : Option Rat
  thresholdTechnicalEvidenceVerified : Option Bool
  fraudOrIrregularitySuspected : Option Bool
deriving DecidableEq, Repr

structure Art340PartialNaturalLossResult where
  status : Art340NaturalLossStatus
  effectiveThresholdQty : Art340QtyStatus
  exemptLossQty : Art340QtyStatus
  taxableReleasedQty : Art340QtyStatus
  knownExcessAboveThresholdQty : Art340QtyStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def mkNatRes
    (status : Art340NaturalLossStatus)
    (thresh : Art340QtyStatus := .notApplicable)
    (exempt : Art340QtyStatus := .notApplicable)
    (taxable : Art340QtyStatus := .notApplicable)
    (excess : Art340QtyStatus := .notApplicable)
    (missing : List FactKey := []) : Art340PartialNaturalLossResult :=
  { status := status
  , effectiveThresholdQty := thresh
  , exemptLossQty := exempt
  , taxableReleasedQty := taxable
  , knownExcessAboveThresholdQty := excess
  , missingFacts := missing }

private def art340PartialNaturalLossMissingFacts (f : Art340PartialNaturalLossFacts) : List FactKey :=
  missingIfNone (.inputFact "f_under_excise_suspension" []) f.underExciseSuspension ++
  missingIfNone (.inputFact "f_due_to_nature_of_products" []) f.dueToNatureOfProducts ++
  (if f.productCategory == .otherExcisableProductWithEvidencedThreshold then
    missingIfNone (.inputFact "f_threshold_technical_evidence_verified" []) f.thresholdTechnicalEvidenceVerified ++
    missingIfNone (.inputFact "f_common_partial_loss_threshold_qty" []) f.commonPartialLossThresholdQty
  else []) ++
  missingIfNone (.inputFact "f_fraud_or_irregularity_suspected" []) f.fraudOrIrregularitySuspected

/-- Evaluates `Art. 340(11^1)` (intra-EU suspended movement) and `Art. 340(11^2)` (domestic suspended movement):
    - Enforces genuinely partial loss (`0 < partialLossQty < totalDispatchedQty`).
    - Enforces mandatory ZERO threshold for manufactured tobacco (`HG pct. 2(3^1)` & Commission Delegated
      Regulation (EU) 2022/1636 Art. 1), rejecting positive caller-supplied tobacco thresholds as invalid.
    - Separates non-suspended goods (`outsideSuspensionScopeNotArt340_11`) and non-natural causes
      (`notDueToNatureReferArt340_10OrOtherRules`) from a positive tax charge so fortuitous/authorized
      losses under `Art. 340(10)` are never contradicted.
    - Equality at threshold (`partialLossQty ≤ thresh`) is treated as within threshold (excess `partialLossQty - thresh`
      released only when strictly above `thresh`).
    - Reasonable suspicion of fraud/irregularity removes threshold protection and refers to assessment
      while preserving `knownExcessAboveThresholdQty`; when suspicion is unknown, `knownExcessAboveThresholdQty`
      is still preserved while keeping final exemption/taxable liability pending. -/
def evalArt340PartialNaturalLoss (f : Art340PartialNaturalLossFacts) : Art340PartialNaturalLossResult :=
  let badThresh : Bool :=
    match f.productCategory, f.commonPartialLossThresholdQty with
    | .manufacturedTobaccoZeroThresholdReg2022_1636, some t => decide (t != 0)
    | .otherExcisableProductWithEvidencedThreshold, some t => decide (t < 0) || decide (t ≥ f.totalDispatchedQty)
    | _, none => false
  if f.totalDispatchedQty ≤ 0 || f.partialLossQty ≤ 0 || f.partialLossQty ≥ f.totalDispatchedQty || badThresh then
    mkNatRes .invalidInput
  else match f.underExciseSuspension with
  | some false =>
      mkNatRes .outsideSuspensionScopeNotArt340_11
  | none =>
      mkNatRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
        (art340PartialNaturalLossMissingFacts f)
  | some true =>
      match f.dueToNatureOfProducts with
      | some false =>
          mkNatRes .notDueToNatureReferArt340_10OrOtherRules .notApplicable .notApplicable .pendingEvidence .notApplicable
      | none =>
          mkNatRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
            (art340PartialNaturalLossMissingFacts f)
      | some true =>
          let effThreshOpt : Option Rat :=
            match f.productCategory with
            | .manufacturedTobaccoZeroThresholdReg2022_1636 => some 0
            | .otherExcisableProductWithEvidencedThreshold =>
                match f.thresholdTechnicalEvidenceVerified, f.commonPartialLossThresholdQty with
                | some true, some t => some t
                | _, _ => none
          let effThreshOut : Art340QtyStatus :=
            match effThreshOpt with
            | some thresh => .determined thresh
            | none => .pendingEvidence
          let knownExcessOut : Art340QtyStatus :=
            match effThreshOpt with
            | some thresh => .determined (RatUtil.clampNonneg (f.partialLossQty - thresh))
            | none => .pendingEvidence
          -- F7: Known fraud/irregularity suspicion ALWAYS removes threshold protection (exempt = 0)
          -- and refers to assessment even when thresholdTechnicalEvidenceVerified = false, while
          -- keeping liability pending and retaining any independently known excess.
          match f.fraudOrIrregularitySuspected with
          | some true =>
              mkNatRes .thresholdProtectionRemovedReferFraudOrIrregularityAssessment effThreshOut (.determined 0) .pendingEvidence knownExcessOut
          | _ =>
              match f.productCategory, f.thresholdTechnicalEvidenceVerified with
              | .otherExcisableProductWithEvidencedThreshold, some false =>
                  mkNatRes .thresholdEvidenceMissingReferTechnicalNorms .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
              | _, _ =>
                  match effThreshOpt with
                  | none =>
                      mkNatRes .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
                        (art340PartialNaturalLossMissingFacts f)
                  | some thresh =>
                      let excess : Rat := RatUtil.clampNonneg (f.partialLossQty - thresh)
                      match f.fraudOrIrregularitySuspected with
                      | none =>
                          mkNatRes .needsEvidence (.determined thresh) .pendingEvidence .pendingEvidence (.determined excess)
                            (art340PartialNaturalLossMissingFacts f)
                      | some false =>
                          if f.partialLossQty ≤ thresh then
                            mkNatRes .fullyExcludedWithinThreshold (.determined thresh) (.determined f.partialLossQty) (.determined 0) (.determined 0)
                          else
                            mkNatRes .excessAboveThresholdReleased (.determined thresh) (.determined thresh) (.determined excess) (.determined excess)
                      | some true =>
                          mkNatRes .thresholdProtectionRemovedReferFraudOrIrregularityAssessment (.determined thresh) (.determined 0) .pendingEvidence (.determined excess)

/-!
## 7. Cigarette Anti-Forestalling 110% Cap & 3-Calendar-Month Advance Notice (`Art. 340(13), (14)`)
-/

inductive Art340ForestallingOperator where
  | authorizedWarehousekeeper
  | registeredConsignee
  | authorizedImporter
  | certifiedConsignee
  | otherOperator
deriving DecidableEq, Repr

inductive Art340ForestallingStatus where
  | withinCap
  | exceedsCap
  | notApplicableBeforeCommencement2026_07_01
  | notApplicableOperatorOutsideArt340_13
  | notApplicableNoticeUnder3Months
  | notApplicableOutsideControlledPeriod
  | referAmbiguousCalendarOrPreEnactmentRelease
  | priorHistoryNotEvidencedReferAudit
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art340ForestallingFacts where
  operatorRole : Art340ForestallingOperator
  increaseEffectiveDay : Day
  increaseEnactedDay : Day
  releaseDay : Day
  prior12MonthsEvidencedForSameOperatorAndWindow : Option Bool
  prior12MonthsTotalCigarettes : Option Nat
  monthlyReleasedCigarettes : Option Nat
deriving DecidableEq, Repr

structure Art340ForestallingResult where
  status : Art340ForestallingStatus
  art340_14ThreeMonthNoticeMet : Art340BoolStatus
  controlledPeriodStartDay : Art340DateStatus
  controlledPeriodEndDay : Art340DateStatus
  reference12MonthStartDay : Art340DateStatus
  reference12MonthEndDay : Art340DateStatus
  inControlledPeriod : Art340BoolStatus
  prior12MonthMonthlyAverage : Art340QtyStatus
  monthlyCapCigarettes : Art340QtyStatus
  excessCigarettes : Art340QtyStatus
  capExceeded : Art340BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 340(13)` and `Art. 340(14)` with `OUG 68/2025 Art. I pct. 1 & Art. V(1)(b)`:
    - Gates evaluated releases to `releaseDay ≥ 2026-07-01` while preserving legitimate pre-July-2026
      reference 12-month history (e.g., June 2025–May 2026 for a 1 September 2026 increase).
    - Requires integer cigarette counts (`Option Nat`) while keeping exact rational cap arithmetic (`avg * 110/100`).
    - Requires `prior12MonthsEvidencedForSameOperatorAndWindow` so an unverified single total is not accepted blindly.
    - Refers mid-month effective dates (`dom ≠ 1`), forward/backward 3-month notice disagreements (e.g.
      31 Jan -> 30 Apr), and pre-enactment releases (`releaseDay < increaseEnactedDay`) as ambiguous calendar cases. -/
def evalArt340CigaretteForestalling (f : Art340ForestallingFacts) : Art340ForestallingResult :=
  let (iy, im, effDom) := Core.dayToYmd f.increaseEffectiveDay
  let (cy, cm) := shiftMonthStart iy im (-3)
  let ctrlStart : Day := ymd cy cm 1
  let (ey, em) := shiftMonthStart iy im 0
  let ctrlEnd : Day := ymd ey em 1 - 1
  let (ry, rm) := shiftMonthStart cy cm (-12)
  let refStart : Day := ymd ry rm 1
  let refEnd : Day := ctrlStart - 1
  let backwardNoticeMet : Bool := decide (f.increaseEnactedDay ≤ subtractCalendarMonths f.increaseEffectiveDay 3)
  let forwardNoticeMet : Bool := decide (addCalendarMonths f.increaseEnactedDay 3 ≤ f.increaseEffectiveDay)
  let noticeOutcome : Art340BoolStatus :=
    if backwardNoticeMet == forwardNoticeMet then
      if backwardNoticeMet then .yes else .no
    else
      .pendingEvidence
  if f.increaseEnactedDay > f.increaseEffectiveDay then
    { status := .invalidInput
    , art340_14ThreeMonthNoticeMet := .notApplicable
    , controlledPeriodStartDay := .notApplicable
    , controlledPeriodEndDay := .notApplicable
    , reference12MonthStartDay := .notApplicable
    , reference12MonthEndDay := .notApplicable
    , inControlledPeriod := .notApplicable
    , prior12MonthMonthlyAverage := .notApplicable
    , monthlyCapCigarettes := .notApplicable
    , excessCigarettes := .notApplicable
    , capExceeded := .notApplicable
    , missingFacts := [] }
  else if f.releaseDay < art340_13_14CommencementDay then
    { status := .notApplicableBeforeCommencement2026_07_01
    , art340_14ThreeMonthNoticeMet := .notApplicable
    , controlledPeriodStartDay := .notApplicable
    , controlledPeriodEndDay := .notApplicable
    , reference12MonthStartDay := .notApplicable
    , reference12MonthEndDay := .notApplicable
    , inControlledPeriod := .notApplicable
    , prior12MonthMonthlyAverage := .notApplicable
    , monthlyCapCigarettes := .notApplicable
    , excessCigarettes := .notApplicable
    , capExceeded := .notApplicable
    , missingFacts := [] }
  else if f.operatorRole == .otherOperator then
    { status := .notApplicableOperatorOutsideArt340_13
    , art340_14ThreeMonthNoticeMet := noticeOutcome
    , controlledPeriodStartDay := if effDom == 1 then .determined ctrlStart else .pendingEvidence
    , controlledPeriodEndDay := if effDom == 1 then .determined ctrlEnd else .pendingEvidence
    , reference12MonthStartDay := if effDom == 1 then .determined refStart else .pendingEvidence
    , reference12MonthEndDay := if effDom == 1 then .determined refEnd else .pendingEvidence
    , inControlledPeriod := .notApplicable
    , prior12MonthMonthlyAverage := .notApplicable
    , monthlyCapCigarettes := .notApplicable
    , excessCigarettes := .notApplicable
    , capExceeded := .notApplicable
    , missingFacts := [] }
  else if effDom != 1 || backwardNoticeMet != forwardNoticeMet || f.releaseDay < f.increaseEnactedDay then
    { status := .referAmbiguousCalendarOrPreEnactmentRelease
    , art340_14ThreeMonthNoticeMet := noticeOutcome
    , controlledPeriodStartDay := .pendingEvidence
    , controlledPeriodEndDay := .pendingEvidence
    , reference12MonthStartDay := .pendingEvidence
    , reference12MonthEndDay := .pendingEvidence
    , inControlledPeriod := .pendingEvidence
    , prior12MonthMonthlyAverage := .pendingEvidence
    , monthlyCapCigarettes := .pendingEvidence
    , excessCigarettes := .pendingEvidence
    , capExceeded := .pendingEvidence
    , missingFacts := [] }
  else if !backwardNoticeMet then
    let inCtrl : Bool := decide (ctrlStart ≤ f.releaseDay && f.releaseDay ≤ ctrlEnd)
    { status := .notApplicableNoticeUnder3Months
    , art340_14ThreeMonthNoticeMet := .no
    , controlledPeriodStartDay := .determined ctrlStart
    , controlledPeriodEndDay := .determined ctrlEnd
    , reference12MonthStartDay := .determined refStart
    , reference12MonthEndDay := .determined refEnd
    , inControlledPeriod := if inCtrl then .yes else .no
    , prior12MonthMonthlyAverage := .notApplicable
    , monthlyCapCigarettes := .notApplicable
    , excessCigarettes := .notApplicable
    , capExceeded := .notApplicable
    , missingFacts := [] }
  else
    let inCtrl : Bool := decide (ctrlStart ≤ f.releaseDay && f.releaseDay ≤ ctrlEnd)
    if !inCtrl then
      { status := .notApplicableOutsideControlledPeriod
      , art340_14ThreeMonthNoticeMet := .yes
      , controlledPeriodStartDay := .determined ctrlStart
      , controlledPeriodEndDay := .determined ctrlEnd
      , reference12MonthStartDay := .determined refStart
      , reference12MonthEndDay := .determined refEnd
      , inControlledPeriod := .no
      , prior12MonthMonthlyAverage := .notApplicable
      , monthlyCapCigarettes := .notApplicable
      , excessCigarettes := .notApplicable
      , capExceeded := .notApplicable
      , missingFacts := [] }
    else match f.prior12MonthsEvidencedForSameOperatorAndWindow with
    | some false =>
        { status := .priorHistoryNotEvidencedReferAudit
        , art340_14ThreeMonthNoticeMet := .yes
        , controlledPeriodStartDay := .determined ctrlStart
        , controlledPeriodEndDay := .determined ctrlEnd
        , reference12MonthStartDay := .determined refStart
        , reference12MonthEndDay := .determined refEnd
        , inControlledPeriod := .yes
        , prior12MonthMonthlyAverage := .pendingEvidence
        , monthlyCapCigarettes := .pendingEvidence
        , excessCigarettes := .pendingEvidence
        , capExceeded := .pendingEvidence
        , missingFacts := [] }
    | none =>
        { status := .needsEvidence
        , art340_14ThreeMonthNoticeMet := .yes
        , controlledPeriodStartDay := .determined ctrlStart
        , controlledPeriodEndDay := .determined ctrlEnd
        , reference12MonthStartDay := .determined refStart
        , reference12MonthEndDay := .determined refEnd
        , inControlledPeriod := .yes
        , prior12MonthMonthlyAverage := .pendingEvidence
        , monthlyCapCigarettes := .pendingEvidence
        , excessCigarettes := .pendingEvidence
        , capExceeded := .pendingEvidence
        , missingFacts :=
            [.inputFact "f_prior12_months_evidenced_for_same_operator_and_window" []] ++
            missingIfNone (.inputFact "f_prior12_months_total_cigarettes" []) f.prior12MonthsTotalCigarettes ++
            missingIfNone (.inputFact "f_monthly_released_cigarettes" []) f.monthlyReleasedCigarettes }
    | some true =>
        match f.prior12MonthsTotalCigarettes, f.monthlyReleasedCigarettes with
        | some tot12, some monthly =>
            let avg : Rat := (tot12 : Rat) / 12
            let cap : Rat := avg * ((110 : Rat) / 100)
            let exc : Rat := RatUtil.clampNonneg ((monthly : Rat) - cap)
            let over : Bool := decide (cap < (monthly : Rat))
            { status := if over then .exceedsCap else .withinCap
            , art340_14ThreeMonthNoticeMet := .yes
            , controlledPeriodStartDay := .determined ctrlStart
            , controlledPeriodEndDay := .determined ctrlEnd
            , reference12MonthStartDay := .determined refStart
            , reference12MonthEndDay := .determined refEnd
            , inControlledPeriod := .yes
            , prior12MonthMonthlyAverage := .determined avg
            , monthlyCapCigarettes := .determined cap
            , excessCigarettes := .determined exc
            , capExceeded := if over then .yes else .no
            , missingFacts := [] }
        | _, _ =>
            { status := .needsEvidence
            , art340_14ThreeMonthNoticeMet := .yes
            , controlledPeriodStartDay := .determined ctrlStart
            , controlledPeriodEndDay := .determined ctrlEnd
            , reference12MonthStartDay := .determined refStart
            , reference12MonthEndDay := .determined refEnd
            , inControlledPeriod := .yes
            , prior12MonthMonthlyAverage := .pendingEvidence
            , monthlyCapCigarettes := .pendingEvidence
            , excessCigarettes := .pendingEvidence
            , capExceeded := .pendingEvidence
            , missingFacts :=
                missingIfNone (.inputFact "f_prior12_months_total_cigarettes" []) f.prior12MonthsTotalCigarettes ++
                missingIfNone (.inputFact "f_monthly_released_cigarettes" []) f.monthlyReleasedCigarettes }

/-!
## 8. Universal Kernel-Checked Lean Proofs & Counterexample Regressions
-/

/-- F1 universal proof: any release strictly before OUG 68/2025 commencement (`2026-07-01`)
    is never subject to `Art. 340(13)-(14)` anti-forestalling cap (provided enactment ≤ effective day). -/
theorem art340_13_14_pre_commencement_never_applies
    (f : Art340ForestallingFacts)
    (hValid : f.increaseEnactedDay ≤ f.increaseEffectiveDay)
    (hPre : f.releaseDay < ymd 2026 7 1) :
    (evalArt340CigaretteForestalling f).status = .notApplicableBeforeCommencement2026_07_01 := by
  have hNotGt : ¬ (f.increaseEnactedDay > f.increaseEffectiveDay) := Int.not_lt.mpr hValid
  simp [evalArt340CigaretteForestalling, art340_13_14CommencementDay, hNotGt, hPre]

/-- F6 universal proof: destruction/loss outside excise duty suspension is never turned into an
    `Art. 340(10)` positive taxable release. -/
theorem art340_10_non_suspended_never_charges
    (f : Art340DestructionFacts)
    (hNotSusp : f.underExciseSuspension = some false) :
    (evalArt340DestructionAndGuarantee f).isReleaseForConsumption ≠ .yes := by
  cases hBad : isInvalidDestructionInput f <;>
    simp [evalArt340DestructionAndGuarantee, hBad, hNotSusp, mkDestRes]

/-- F7 universal proof: manufactured tobacco natural loss strictly inside `(0, totalDispatchedQty)`
    with statutory zero threshold never yields an excluded zero-taxable outcome when suspicion is false. -/
theorem art340_11_manufactured_tobacco_zero_threshold_no_exclusion
    (f : Art340PartialNaturalLossFacts)
    (hCat : f.productCategory = .manufacturedTobaccoZeroThresholdReg2022_1636)
    (hSusp : f.underExciseSuspension = some true)
    (hNat : f.dueToNatureOfProducts = some true)
    (hNoFraud : f.fraudOrIrregularitySuspected = some false)
    (hTotPos : ¬ (f.totalDispatchedQty ≤ 0))
    (hNotLe0 : ¬ (f.partialLossQty ≤ 0))
    (hNotGeTot : ¬ (f.partialLossQty ≥ f.totalDispatchedQty))
    (hThreshZero : f.commonPartialLossThresholdQty = none ∨ f.commonPartialLossThresholdQty = some 0) :
    (evalArt340PartialNaturalLoss f).status = .excessAboveThresholdReleased := by
  rcases hThreshZero with hT | hT <;>
    simp [evalArt340PartialNaturalLoss, hCat, hSusp, hNat, hNoFraud, hT, hTotPos, hNotLe0, hNotGeTot, mkNatRes]

/-- Concrete kernel-checked regressions closing F1, F2, F3, F4, F5, F6, F7 counterexamples. -/
theorem art340_review_counterexamples :
    -- F1: pre-commencement 2026-06-30 excluded; 2026-07-01 evaluated with pre-July 2026 reference history preserved
    let f1Pre := evalArt340CigaretteForestalling {
      operatorRole := .authorizedWarehousekeeper
      increaseEffectiveDay := ymd 2026 9 1
      increaseEnactedDay := ymd 2026 6 1
      releaseDay := ymd 2026 6 30
      prior12MonthsEvidencedForSameOperatorAndWindow := some true
      prior12MonthsTotalCigarettes := some 120000
      monthlyReleasedCigarettes := some 11500
    }
    let f1Post := evalArt340CigaretteForestalling {
      operatorRole := .authorizedWarehousekeeper
      increaseEffectiveDay := ymd 2026 9 1
      increaseEnactedDay := ymd 2026 6 1
      releaseDay := ymd 2026 7 1
      prior12MonthsEvidencedForSameOperatorAndWindow := some true
      prior12MonthsTotalCigarettes := some 120000
      monthlyReleasedCigarettes := some 11500
    }
    -- F1: Jan 31 -> Apr 30 ambiguous calendar window referred
    let f1Jan31 := evalArt340CigaretteForestalling {
      operatorRole := .authorizedWarehousekeeper
      increaseEffectiveDay := ymd 2027 4 30
      increaseEnactedDay := ymd 2027 1 31
      releaseDay := ymd 2027 2 15
      prior12MonthsEvidencedForSameOperatorAndWindow := some true
      prior12MonthsTotalCigarettes := some 120000
      monthlyReleasedCigarettes := some 11500
    }
    -- F2: expiry 2026-09-30, filing 2026-08-01, refusal 2026-09-15, assessed 2026-10-01 -> 2026-10-01 (NOT Sep 15!)
    let f2EarlyRefusal := evalArt340WarehouseTerminationRelease {
      terminationKind := .authorizationExpiryArt340_7
      excisableStockHeldAtWarehouseAtRelevantTime := some true
      excisePreviouslyChargeable := some false
      meetsLegalMarketingConditionsArt340_8 := none
      meetsTrialStockReleasabilityConditionsArt340_6_1 := none
      rejectionDecisionEffectsEstablishedArt366 := none
      decisionCommunicationDay := none
      decisionEffectiveDay := none
      isTrialProductionByProposedWarehousekeeper := none
      asOfDay := some (ymd 2026 10 1)
      authorizationExpiryDay := some (ymd 2026 9 30)
      newAuthorizationIssued := some false
      reauthorizationStatus := some .writtenApplicationFiledAndResolved
      writtenReauthCompliantWithHg35 := some true
      reauthorizationApplicationDay := some (ymd 2026 8 1)
      reauthorizationResolvedDay := some (ymd 2026 9 15)
    }
    -- F3: revocation communicated July 10, effective July 2 -> invalidInput (Art. 369(6))
    let f3BadRev := evalArt340WarehouseTerminationRelease {
      terminationKind := .revocationArt340_6
      excisableStockHeldAtWarehouseAtRelevantTime := some true
      excisePreviouslyChargeable := some false
      meetsLegalMarketingConditionsArt340_8 := some true
      meetsTrialStockReleasabilityConditionsArt340_6_1 := none
      rejectionDecisionEffectsEstablishedArt366 := none
      decisionCommunicationDay := some (ymd 2026 7 10)
      decisionEffectiveDay := some (ymd 2026 7 2)
      isTrialProductionByProposedWarehousekeeper := none
      asOfDay := none
      authorizationExpiryDay := none
      newAuthorizationIssued := none
      reauthorizationStatus := none
      writtenReauthCompliantWithHg35 := none
      reauthorizationApplicationDay := none
      reauthorizationResolvedDay := none
    }
    -- F4: Art. 395 exempt beneficiary dispatch is NOT release; Art. 340(12) two sentences distinct
    let f4Dispatch395 := evalArt340ReleaseEvent {
      eventKind := .suspendedMovementFromWarehouse
      eventDay := some (ymd 2026 9 10)
      exitTimingScenario := none
      receiptAndOriginConditionsMetArt340_3 := none
      exciseAlreadyCollectedUnderEuAndChapterI := none
      entryKind := none
      placedImmediatelyUnderSuspension := none
      ucc124ExtinguishmentGround := none
      usedAsRawMaterialInWarehouse := none
      releasedInOtherEuMs := none
      euHoldingPurpose := none
      exciseCollectedInRomania := none
      productHeldUnderExemptionOrExceptionArt340_4 := none
      usedContraryToExemptionOrException := none
      excisePreviouslyChargeable := none
      offeredOrUsedAsMotorOrHeatingFuel := none
      suspendedDestination := some .art395ExemptBeneficiaryArt401_2a4
      section16ConditionsMet := some true
      isEnergyProduct := none
      destinationOutsideEu := none
      vesselAircraftOperationKind := none
    }
    -- F5: Art. 340(5) non-energy contradiction rejected
    let f5NonEnergy := evalArt340ReleaseEvent {
      eventKind := .energyProductOfferOrFuelUse
      eventDay := some (ymd 2026 9 10)
      exitTimingScenario := none
      receiptAndOriginConditionsMetArt340_3 := none
      exciseAlreadyCollectedUnderEuAndChapterI := none
      entryKind := none
      placedImmediatelyUnderSuspension := none
      ucc124ExtinguishmentGround := none
      usedAsRawMaterialInWarehouse := none
      releasedInOtherEuMs := none
      euHoldingPurpose := none
      exciseCollectedInRomania := none
      productHeldUnderExemptionOrExceptionArt340_4 := none
      usedContraryToExemptionOrException := none
      excisePreviouslyChargeable := some false
      offeredOrUsedAsMotorOrHeatingFuel := some true
      suspendedDestination := none
      section16ConditionsMet := none
      isEnergyProduct := some false
      destinationOutsideEu := none
      vesselAircraftOperationKind := none
    }
    -- F6 & F7: natural loss nature=false refers instead of charging; 1000/1000 partial rejected
    let f6NatureFalse := evalArt340PartialNaturalLoss {
      movementScope := .intraEuMovementArt340_11_1
      productCategory := .otherExcisableProductWithEvidencedThreshold
      underExciseSuspension := some true
      dueToNatureOfProducts := some false
      totalDispatchedQty := 1000
      partialLossQty := 250
      commonPartialLossThresholdQty := some 10
      thresholdTechnicalEvidenceVerified := some true
      fraudOrIrregularitySuspected := some false
    }
    let f7TotalAsPartial := evalArt340PartialNaturalLoss {
      movementScope := .domesticMovementArt340_11_2
      productCategory := .otherExcisableProductWithEvidencedThreshold
      underExciseSuspension := some true
      dueToNatureOfProducts := some true
      totalDispatchedQty := 1000
      partialLossQty := 1000
      commonPartialLossThresholdQty := some 1000
      thresholdTechnicalEvidenceVerified := some true
      fraudOrIrregularitySuspected := some false
    }
    f1Pre.status = .notApplicableBeforeCommencement2026_07_01 ∧
    f1Post.status = .exceedsCap ∧
    f1Post.excessCigarettes = .determined 500 ∧
    f1Post.reference12MonthStartDay = .determined (ymd 2025 6 1) ∧
    f1Jan31.status = .referAmbiguousCalendarOrPreEnactmentRelease ∧
    f2EarlyRefusal.status = .releaseForConsumption ∧
    f2EarlyRefusal.chargeabilityDay = .determined (ymd 2026 10 1) ∧
    f3BadRev.status = .invalidInput ∧
    f4Dispatch395.status = .notReleaseOtherLawfulSection16Movement ∧
    f5NonEnergy.status = .invalidInput ∧
    f6NatureFalse.status = .notDueToNatureReferArt340_10OrOtherRules ∧
    f6NatureFalse.taxableReleasedQty = .pendingEvidence ∧
    f7TotalAsPartial.status = .invalidInput := by
  decide +kernel

/-- F7 universal proof: known fraud/irregularity suspicion ALWAYS removes threshold protection
    (`exemptLossQty = .determined 0`) and refers to assessment even when
    `thresholdTechnicalEvidenceVerified = some false`. -/
theorem art340_11_suspicion_not_masked_by_missing_tech_evidence
    (f : Art340PartialNaturalLossFacts)
    (hSusp : f.underExciseSuspension = some true)
    (hNat : f.dueToNatureOfProducts = some true)
    (hFraud : f.fraudOrIrregularitySuspected = some true)
    (hTechFalse : f.thresholdTechnicalEvidenceVerified = some false)
    (hTotPos : ¬ (f.totalDispatchedQty ≤ 0))
    (hNotLe0 : ¬ (f.partialLossQty ≤ 0))
    (hNotGeTot : ¬ (f.partialLossQty ≥ f.totalDispatchedQty))
    (hNoThresh : f.commonPartialLossThresholdQty = none) :
    (evalArt340PartialNaturalLoss f).status = .thresholdProtectionRemovedReferFraudOrIrregularityAssessment ∧
    (evalArt340PartialNaturalLoss f).exemptLossQty = .determined 0 ∧
    (evalArt340PartialNaturalLoss f).taxableReleasedQty = .pendingEvidence := by
  cases hCat : f.productCategory <;>
    simp [evalArt340PartialNaturalLoss, hCat, hSusp, hNat, hFraud, hTechFalse, hTotPos, hNotLe0, hNotGeTot, hNoThresh, mkNatRes]

/-- Concrete kernel-checked regressions for final approval items F2, F3, F5, and F7. -/
theorem art340_final_approval_checks :
    -- F3a: Revocation held stock, comm July 2, eff July 10, marketability=false -> deemed release yes, stated date applies no, date withheld
    let f3RevNonMkt := evalArt340WarehouseTerminationRelease {
      terminationKind := .revocationArt340_6
      excisableStockHeldAtWarehouseAtRelevantTime := some true
      excisePreviouslyChargeable := some false
      meetsLegalMarketingConditionsArt340_8 := some false
      meetsTrialStockReleasabilityConditionsArt340_6_1 := none
      rejectionDecisionEffectsEstablishedArt366 := none
      decisionCommunicationDay := some (ymd 2026 7 2)
      decisionEffectiveDay := some (ymd 2026 7 10)
      isTrialProductionByProposedWarehousekeeper := none
      asOfDay := none
      authorizationExpiryDay := none
      newAuthorizationIssued := none
      reauthorizationStatus := none
      writtenReauthCompliantWithHg35 := none
      reauthorizationApplicationDay := none
      reauthorizationResolvedDay := none
    }
    -- F3b: Reversed revocation dates (comm July 2, eff July 1) with marketability=false -> invalidInput (NOT hidden!)
    let f3RevReversed := evalArt340WarehouseTerminationRelease {
      terminationKind := .revocationArt340_6
      excisableStockHeldAtWarehouseAtRelevantTime := some true
      excisePreviouslyChargeable := some false
      meetsLegalMarketingConditionsArt340_8 := some false
      meetsTrialStockReleasabilityConditionsArt340_6_1 := none
      rejectionDecisionEffectsEstablishedArt366 := none
      decisionCommunicationDay := some (ymd 2026 7 2)
      decisionEffectiveDay := some (ymd 2026 7 1)
      isTrialProductionByProposedWarehousekeeper := none
      asOfDay := none
      authorizationExpiryDay := none
      newAuthorizationIssued := none
      reauthorizationStatus := none
      writtenReauthCompliantWithHg35 := none
      reauthorizationApplicationDay := none
      reauthorizationResolvedDay := none
    }
    -- F2: Expiry Sep 30, writtenApplicationFiledAndResolved, refusal Oct 5, assessed Oct 10, applicationDay omitted -> needsEvidence (NOT invalidInput!)
    let f2MissingApp := evalArt340WarehouseTerminationRelease {
      terminationKind := .authorizationExpiryArt340_7
      excisableStockHeldAtWarehouseAtRelevantTime := some true
      excisePreviouslyChargeable := some false
      meetsLegalMarketingConditionsArt340_8 := none
      meetsTrialStockReleasabilityConditionsArt340_6_1 := none
      rejectionDecisionEffectsEstablishedArt366 := none
      decisionCommunicationDay := none
      decisionEffectiveDay := none
      isTrialProductionByProposedWarehousekeeper := none
      asOfDay := some (ymd 2026 10 10)
      authorizationExpiryDay := some (ymd 2026 9 30)
      newAuthorizationIssued := some false
      reauthorizationStatus := some .writtenApplicationFiledAndResolved
      writtenReauthCompliantWithHg35 := some true
      reauthorizationApplicationDay := none
      reauthorizationResolvedDay := some (ymd 2026 10 5)
    }
    -- F5: UCC Art. 124(1)(h) alone DOES trigger release; (k) does NOT; Art. 340(4) sets contraryUseEventDayArt340_4
    let f5UccH := evalArt340ReleaseEvent {
      eventKind := .importOrIrregularEntry
      eventDay := some (ymd 2026 9 10)
      exitTimingScenario := none
      receiptAndOriginConditionsMetArt340_3 := none
      exciseAlreadyCollectedUnderEuAndChapterI := none
      entryKind := some .irregularEntry
      placedImmediatelyUnderSuspension := none
      ucc124ExtinguishmentGround := some .ucc124_1_hNonComplianceWithoutSignificantEffectNotArt340_1_d
      usedAsRawMaterialInWarehouse := none
      releasedInOtherEuMs := none
      euHoldingPurpose := none
      exciseCollectedInRomania := none
      productHeldUnderExemptionOrExceptionArt340_4 := none
      usedContraryToExemptionOrException := none
      excisePreviouslyChargeable := none
      offeredOrUsedAsMotorOrHeatingFuel := none
      suspendedDestination := none
      section16ConditionsMet := none
      isEnergyProduct := none
      destinationOutsideEu := none
      vesselAircraftOperationKind := none
    }
    let f5UccK := evalArt340ReleaseEvent {
      eventKind := .importOrIrregularEntry
      eventDay := some (ymd 2026 9 10)
      exitTimingScenario := none
      receiptAndOriginConditionsMetArt340_3 := none
      exciseAlreadyCollectedUnderEuAndChapterI := none
      entryKind := some .irregularEntry
      placedImmediatelyUnderSuspension := none
      ucc124ExtinguishmentGround := some .ucc124_1_kArt79GoodsLeftEuUnusedUnconsumedNoDeception
      usedAsRawMaterialInWarehouse := none
      releasedInOtherEuMs := none
      euHoldingPurpose := none
      exciseCollectedInRomania := none
      productHeldUnderExemptionOrExceptionArt340_4 := none
      usedContraryToExemptionOrException := none
      excisePreviouslyChargeable := none
      offeredOrUsedAsMotorOrHeatingFuel := none
      suspendedDestination := none
      section16ConditionsMet := none
      isEnergyProduct := none
      destinationOutsideEu := none
      vesselAircraftOperationKind := none
    }
    let f5Contrary := evalArt340ReleaseEvent {
      eventKind := .exemptOrExceptedProductUse
      eventDay := some (ymd 2026 9 10)
      exitTimingScenario := none
      receiptAndOriginConditionsMetArt340_3 := none
      exciseAlreadyCollectedUnderEuAndChapterI := none
      entryKind := none
      placedImmediatelyUnderSuspension := none
      ucc124ExtinguishmentGround := none
      usedAsRawMaterialInWarehouse := none
      releasedInOtherEuMs := none
      euHoldingPurpose := none
      exciseCollectedInRomania := none
      productHeldUnderExemptionOrExceptionArt340_4 := some true
      usedContraryToExemptionOrException := some true
      excisePreviouslyChargeable := none
      offeredOrUsedAsMotorOrHeatingFuel := none
      suspendedDestination := none
      section16ConditionsMet := none
      isEnergyProduct := none
      destinationOutsideEu := none
      vesselAircraftOperationKind := none
    }
    f3RevNonMkt.status = .deemedReleaseNonMarketableChargeabilityUnresolvedArt340_6_8 ∧
    f3RevNonMkt.isReleaseForConsumption = .yes ∧
    f3RevNonMkt.statedChargeabilityDateApplies = .no ∧
    f3RevNonMkt.chargeabilityDay = .notApplicable ∧
    f3RevReversed.status = .invalidInput ∧
    f2MissingApp.status = .needsEvidence ∧
    f5UccH.status = .releaseForConsumption ∧
    f5UccK.status = .notReleaseForConsumption ∧
    f5Contrary.status = .excisePaymentDueOnContraryUseArt340_4 ∧
    f5Contrary.releaseDay = .notApplicable ∧
    f5Contrary.contraryUseEventDayArt340_4 = .determined (ymd 2026 9 10) := by
  decide +kernel

theorem art340_missing_facts_branches :
    (evalArt340CigaretteForestalling {
      operatorRole := .authorizedWarehousekeeper
      increaseEffectiveDay := ymd 2026 11 1
      increaseEnactedDay := ymd 2026 7 1
      releaseDay := ymd 2026 9 10
      prior12MonthsEvidencedForSameOperatorAndWindow := none
      prior12MonthsTotalCigarettes := none
      monthlyReleasedCigarettes := some 100
    }).missingFacts = [
      .inputFact "f_prior12_months_evidenced_for_same_operator_and_window" [],
      .inputFact "f_prior12_months_total_cigarettes" []
    ] := by
  decide +kernel

end RoFiscal.Articles.Art340
