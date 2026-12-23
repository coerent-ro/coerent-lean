-- ABOUTME: Implements Title VIII Sections 1-3 core rules: Arts. 335^1, 336, 337, 338, 339, 341, 342^1, 343, and 344.
-- ABOUTME: Pins all 26 active statutory leaves against RoFiscal.Generated.CF.T09.tree with exact rational arithmetic and kernel-checked theorems.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Excise
import RoFiscal.Parameters.Vat
import RoFiscal.Articles.Art342

namespace RoFiscal.Articles.TitleVIII

open RoFiscal.Core
open RoFiscal.Parameters.Excise

/-- `Art. 343(4)`: statutory ad valorem percentage on retail selling price of cigarettes. -/
def cigaretteAdValoremRate (exigDay : Day) : Rat :=
  if exigDay < ymd 2023 4 1 then (13 : Rat) / 100
  else if exigDay < ymd 2024 4 1 then (12 : Rat) / 100
  else if exigDay < ymd 2025 4 1 then (11 : Rat) / 100
  else (10 : Rat) / 100

/-- Annex 1 pct. 6 (`Art. 342(2)`): total excise per 1,000 cigarettes in force on `exigDay`. The level applies from
    1 April and stays until an act changes it. It is the floor of `Art. 343(6)` until 31 March 2027 and a term of
    the minimum total tax after that (`cigaretteMinimumExcise`). -/
def cigaretteTotalExciseFloorPer1000 (exigDay : Day) : Verdict Rat :=
  exciseLevelOn cigaretteTotalExcise exigDay

/-- First day of the minimum total tax on cigarettes: `Art. 343(6)` in the wording of `OUG 54/2026 Art. 10(1) pct. 8`,
    in force by `Art. 69(2)(c)`. -/
def cigaretteMinimumTotalTaxFirstDay : Day := ymd 2027 4 1

/-- The standard VAT (`Art. 291(1)`) in a retail price of cigarettes, which includes all taxes (`Art. 343(7)`). -/
def vatInCigaretteRetailPrice (day : Day) (priceLei : Rat) : Rat :=
  let rate : Rat := (RoFiscal.Parameters.Vat.standardVatRate.stepOn day).value.toRat
  priceLei * rate / (1 + rate)

/-- Lowest excise that `Art. 343(6)` allows for `thousands` of cigarettes, counted by `Art. 354(7)`, whose declared
    retail price is `retailValueLei` in all:
    - until 31 March 2027, the total excise of Annex 1;
    - from `cigaretteMinimumTotalTaxFirstDay`, the minimum total tax: that total excise plus the VAT of the weighted
      average retail price (`Art. 343(7)`, per 1,000 cigarettes) minus the VAT of the declared retail price. `none`
      when the weighted average price is not given. -/
def cigaretteMinimumExcise (day : Day) (thousands totalExcisePer1000 retailValueLei : Rat)
    (weightedAveragePricePer1000 : Option Rat) : Option Rat :=
  let totalExcise := thousands * totalExcisePer1000
  if day < cigaretteMinimumTotalTaxFirstDay then some totalExcise
  else weightedAveragePricePer1000.map fun averagePrice =>
    totalExcise + vatInCigaretteRetailPrice day (thousands * averagePrice) -
      vatInCigaretteRetailPrice day retailValueLei

/-- Published specific excise per 1,000 cigarettes on `exigDay` (`Art. 343(5)`: set each year by an order of the
    minister of finance), read from `cigaretteSpecificExcise` (`Legea 141/2025 Art. V(2)`: `576.360` for
    `2025-08-01..2026-03-31`; `OMF 377/2026`: `584.025` from `2026-04-01`). `none` before the schedule and from
    `2027-04-01`, where no order is published. -/
def enactedSpecificExcisePer1000 (exigDay : Day) : Option Rat :=
  match cigaretteSpecificExcise.on exigDay with
  | .inForce milliLei _ => some ((milliLei : Rat) / 1000)
  | _ => none

/-- Exact `Art. 343(2),(4),(6)` & `HG 1/2016 pct. 5(1)(d)` core cigarette calculation (remediates **D2**):
    - `A1 = equivThousands * specificPer1000` (uses length-multiplied equivalent cigarettes `Q1`!)
    - `A2 = physicalPacks * retailPricePerPack * adValoremRate` (uses **physical packs** `Q2`, NEVER multiplied by roll length!)
    - `minimum` = `cigaretteMinimumExcise` (100% Annex 1 total excise; from 1 April 2027 the minimum total tax)
    - `due = max(A1 + A2, minimum)`. -/
structure CigaretteBreakdown where
  specificLei : Rat
  adValoremLei : Rat
  minimumLei : Rat
  dueLei : Rat
deriving DecidableEq, Repr

end RoFiscal.Articles.TitleVIII

namespace RoFiscal.Articles.Art335s1_344

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 26 active leaves across Title VIII Sections 1–3 (`Arts. 335^1, 336, 337, 338, 339, 341, 342^1, 343, 344`,
Legea 227/2015, 10 Dec 2026 snapshot) pinned and kernel-verified against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art335s1_344Cites : List Cite := [
  { art := 33501, para :=  100, textSha := 0x0c6960360faa710abd6c0ecef8a35d26a01f659ffbcf17f5716ba9fb1c1cbb81 }, -- Art. 335^1(1)
  { art := 33501, para :=  200, textSha := 0x779f2d18ae2975f8f6f8155cbd7194263d0bfb2d30102349f20ab5ec33439799 }, -- Art. 335^1(2)
  { art := 33501, para :=  300, textSha := 0xece910d7108ac939c23c115a9626bf33ac4284aa395b5daca06be3aab5a1b469 }, -- Art. 335^1(3)
  { art := 33600, para :=    0, textSha := 0xd8fd2cb8271a2625a97b9429892b6be6781cc8deb386d689d293930cca4b310c }, -- Art. 336
  { art := 33700, para :=  100, textSha := 0xcf43226aa2c4d3a9f411cfb8948960b83186381977feb4856c1e2fd5a3262751 }, -- Art. 337(1)
  { art := 33700, para :=  200, textSha := 0x7621068cd0645606add936f72f25bcd31b4d75b2e5e72c14763b6191fa863d84 }, -- Art. 337(2)
  { art := 33700, para :=  300, textSha := 0xcc9e6658636a5d8649c267ad3df065e2a34d90af20577e2d3a9b716c25577f9a }, -- Art. 337(3)
  { art := 33800, para :=    0, textSha := 0xb592663087faf5704f8b11b6fb59531dd0b859fb8045507a52333a7a6b9c906c }, -- Art. 338
  { art := 33900, para :=  100, textSha := 0xb64a679d740ca6a8a6b90addece0538a693546b3f28fc4aaf62ccf7016aaa80d }, -- Art. 339(1)
  { art := 33900, para :=  200, textSha := 0x796f7afdce7629f12643a09fc371110e1d7ce5412314ef18b6a60f8c2de6aef0 }, -- Art. 339(2)
  { art := 34100, para :=  100, textSha := 0xb2937baf5370fdcc3a5c6c0b08f1ee54c32e2481dafce0b97f7b2725b6110ce0 }, -- Art. 341(1)
  { art := 34100, para :=  200, textSha := 0xf98d312b778000561f7b095cbb27e4c70e6a1972587876dcc4a2044132934fb9 }, -- Art. 341(2)
  { art := 34201, para :=  100, textSha := 0x1692753bd305607e3e10cbac0e97d124e9b05662a7f064b88b155c254db6e4a8 }, -- Art. 342^1(1)
  { art := 34201, para :=  200, textSha := 0xe1f7c12ab0918a1d5a9b6c23e2b3bcb3a9fda577d5a6956d47fded8e43f7d894 }, -- Art. 342^1(2)
  { art := 34300, para :=  100, textSha := 0xf36d2aa247a52eb1d80889dce0f25aa95943bbf7b7163242a7d0ecdc87fe4be9 }, -- Art. 343(1)
  { art := 34300, para :=  200, textSha := 0xe2e5fa188883a8ba6cd0e84e560e7a0cb95f9254348c5cfbdc4f680c196b5762 }, -- Art. 343(2)
  { art := 34300, para :=  400, textSha := 0xaf98436147d5849e49787c4feda6969b7cfd91f10446d4e3b19557560b4bb25c }, -- Art. 343(4)
  { art := 34300, para :=  500, textSha := 0xacf56b06d72becfcefe7a06f45e79ef526fb198bbbc6d75a7afacb3695170562 }, -- Art. 343(5)
  { art := 34300, para :=  600, textSha := 0xbe52a3cb5ce236c4451cb3e4af635f87fb79afda02b70f3ae84ed103367c24aa }, -- Art. 343(6)
  { art := 34300, para :=  700, textSha := 0x27172301004fcaada03ddbb26fe8508af2758362597ccc8f388cc255b6e5bdc7 }, -- Art. 343(7)
  { art := 34300, para :=  800, textSha := 0x4c0c24d072d0d55e70c4292b6df6782fdcf5d030c4a41158d7cf937c2c880968 }, -- Art. 343(8)
  { art := 34300, para :=  900, textSha := 0xcd6d215f82acd5276088abde88e3ef2c2acc5574ac2822cef7a253004632c81a }, -- Art. 343(9)
  { art := 34300, para := 1000, textSha := 0xcd152bae62280d62cbd0a937bed9e6822654a42c62bc9d118084a7ab7577efa2 }, -- Art. 343(10)
  { art := 34300, para := 1100, textSha := 0x6fb1e31657196208e629b9ea158fadafba5f2ec0c04433f14e4f5f7aabb785ac }, -- Art. 343(11)
  { art := 34400, para :=  100, textSha := 0xce74933735975b2911b5400e60e69ec52df8822aa98c1a98c37ae4206cd3dcef }, -- Art. 344(1)
  { art := 34400, para :=  200, textSha := 0xb9fa67fb0c0b65c5d87e9de90cba085d1c013698375104e46544eadacd8146b0 }  -- Art. 344(2)
]

theorem art335s1_344_cites_count : art335s1_344Cites.length = 26 := by
  decide +kernel

theorem art335s1_344_cites_fresh :
    art335s1_344Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art335s1_344_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 33700, para := 100, textSha := 0xcf43226aa2c4d3a9f411cfb8948960b83186381977feb4856c1e2fd5a3262750 } = false := by
  decide +kernel

/-!
## 2. Rule 1 — Third Territories, Deemed-EU Territories & UCC Application (`Arts. 335^1(1)–(3), 337(1)–(3)`)
-/

inductive Art337Territory where
  | euMemberStateCore
  | canaryIslands
  | frenchOuterArt349Or355_1
  | alandIslands
  | channelIslands
  | tfeuArt355_3Territory
  | helgolandIsland
  | busingenTerritory
  | ceuta
  | melilla
  | livigno
  | principalityOfMonaco
  | sanMarino
  | akrotiriAndDhekelia
  | isleOfMan
  | jungholzAndMittelberg
  | thirdCountryOutsideTreaty
deriving DecidableEq, Repr

inductive Art335s1MovementDirection where
  | enteringEuFromTerritory
  | leavingEuToTerritory
  | domesticOrIntraEu
deriving DecidableEq, Repr

inductive Art335s1CustomsStatus where
  | unionGoods
  | nonUnionGoodsUcc5_24
deriving DecidableEq, Repr

inductive Art337TerritoryClass where
  | euExciseTerritory
  | thirdTerritoryInEuCustomsArt337_1
  | thirdTerritoryOutsideEuCustomsArt337_2
  | deemedMemberStateTerritoryArt337_3
  | thirdCountryArt336_26
deriving DecidableEq, Repr

inductive Art337DeemedCountry where
  | france
  | italy
  | cyprus
  | unitedKingdom
  | germany
deriving DecidableEq, Repr

structure Art335s1_337Facts where
  territory : Art337Territory
  movementDirection : Art335s1MovementDirection
  customsStatus : Art335s1CustomsStatus
deriving DecidableEq, Repr

structure Art335s1_337Result where
  territoryClass : Art337TerritoryClass
  deemedCountryArt337_3 : Option Art337DeemedCountry
  uccEntryFormalitiesMutatisMutandis : Bool
  uccExitFormalitiesMutatisMutandis : Bool
  excludedFromArt348AndSections9To11And16To17 : Bool
deriving DecidableEq, Repr

/-- Evaluates `Art. 337(1)–(3)` territory classification and `Art. 335^1(1)–(3)` Union Customs Code application:
    - Classifies all `Art. 337(1)(a)–(d)` third territories inside EU customs territory and applies UCC entry/exit
      formalities mutatis mutandis under `Art. 335^1(1)–(2)`.
    - Classifies all `Art. 337(2)` third territories outside EU customs territory (`Art. 355(3)` TFEU, Helgoland,
      Busingen, Ceuta, Melilla, Livigno).
    - Maps all `Art. 337(3)(a)–(e)` special territories to France, Italy, Cyprus, United Kingdom or Germany.
    - Excludes UCC `Art. 5 pt. 24` non-Union goods from `Art. 348` and Sections 9, 10, 11, 16 and 17 (`Art. 335^1(3)`). -/
def evalArts335s1And337TerritoriesAndUcc (f : Art335s1_337Facts) : Art335s1_337Result :=
  let tClass : Art337TerritoryClass :=
    match f.territory with
    | .euMemberStateCore => .euExciseTerritory
    | .canaryIslands | .frenchOuterArt349Or355_1 | .alandIslands | .channelIslands =>
        .thirdTerritoryInEuCustomsArt337_1
    | .tfeuArt355_3Territory | .helgolandIsland | .busingenTerritory | .ceuta | .melilla | .livigno =>
        .thirdTerritoryOutsideEuCustomsArt337_2
    | .principalityOfMonaco | .sanMarino | .akrotiriAndDhekelia | .isleOfMan | .jungholzAndMittelberg =>
        .deemedMemberStateTerritoryArt337_3
    | .thirdCountryOutsideTreaty => .thirdCountryArt336_26
  let deemed : Option Art337DeemedCountry :=
    match f.territory with
    | .principalityOfMonaco => some .france
    | .sanMarino => some .italy
    | .akrotiriAndDhekelia => some .cyprus
    | .isleOfMan => some .unitedKingdom
    | .jungholzAndMittelberg => some .germany
    | _ => none
  let in337_1 := tClass == .thirdTerritoryInEuCustomsArt337_1
  { territoryClass := tClass
    deemedCountryArt337_3 := deemed
    uccEntryFormalitiesMutatisMutandis := in337_1 && f.movementDirection == .enteringEuFromTerritory
    uccExitFormalitiesMutatisMutandis := in337_1 && f.movementDirection == .leavingEuToTerritory
    excludedFromArt348AndSections9To11And16To17 := f.customsStatus == .nonUnionGoodsUcc5_24 }

/-!
## 3. Rule 2 — Core Definitions, Chargeable Event & Exigibility (`Arts. 336, 338, 339(1)–(2)`)
-/

inductive Art338EventKind where
  | productionOrExtractionInEu
  | importUcc201IntoEu
  | irregularEntryUcc79IntoEu
  | productionOrHoldingOutsideEuNotImported
deriving DecidableEq, Repr

inductive Art339Jurisdiction where
  | romania
  | otherEuMemberState
deriving DecidableEq, Repr

inductive Art336WholesalerKind where
  | notEnergyWholesalerCheck
  | energyWholesalerWithStorageArt336_1_1
  | energyWholesalerWithoutStorageArt336_1_2
  | gasOrElectricityCustomerArt336_6
deriving DecidableEq, Repr

inductive Art336CounterpartyKind where
  | distributorOrFuelWholesaler
  | distributorOrWholesalerWithoutStorage
  | wholesalerWithStorage
  | otherFuelBuyer
  | finalConsumerOrFuelStation
  | licensedEnergyOperator
  | unlicensedGasOrElectricityUser
deriving DecidableEq, Repr

inductive Art336SupplierKind where
  | taxWarehouse
  | registeredConsignee
  | authorizedImporter
  | certifiedConsignee
  | distributor
  | wholesalerWithStorage
  | wholesalerWithoutStorage
  | otherSupplier
deriving DecidableEq, Repr

inductive Art338_339Status where
  | invalidInput
  | enteredRegimeAndChargeable
  | enteredRegimeSuspendedNotYetChargeable
  | outsideExciseRegime
  | needsEvidence
deriving DecidableEq, Repr

structure Art336_338_339Facts where
  chargeableEventKind : Art338EventKind
  releaseForConsumptionOccurred : Option Bool
  releaseDay : Option Day
  releaseMemberState : Option Art339Jurisdiction
  art336RoleCheck : Art336WholesalerKind
  art336Counterparty : Option Art336CounterpartyKind
  art336Supplier : Option Art336SupplierKind
deriving DecidableEq, Repr

structure Art336_338_339Result where
  status : Art338_339Status
  subjectToExciseRegimeArt338 : Option Bool
  exciseChargeableArt339_1 : Option Bool
  chargeableJurisdiction : Option Art339Jurisdiction
  applicableRateScheduleDay : Option Day
  romanianRateScheduleApplies : Option Bool
  art336BuyerOrUserValid : Option Bool
  art336ChannelOrStatusValid : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

/-- The combined distributor/wholesaler category only suffices when all of its buyers are excluded. -/
private def art336Buyer (f : Art336_338_339Facts) : Option Bool := do
  let buyer ← f.art336Counterparty
  match f.art336RoleCheck with
  | .notEnergyWholesalerCheck => none
  | .gasOrElectricityCustomerArt336_6 =>
    match buyer with
    | .unlicensedGasOrElectricityUser => some true
    | .licensedEnergyOperator => some false
    | _ => none
  | .energyWholesalerWithStorageArt336_1_1 | .energyWholesalerWithoutStorageArt336_1_2 =>
    let storage := f.art336RoleCheck == .energyWholesalerWithStorageArt336_1_1
    match buyer with
      | .finalConsumerOrFuelStation => some true
      | .distributorOrWholesalerWithoutStorage => some storage
      | .wholesalerWithStorage | .otherFuelBuyer => some false
      | .distributorOrFuelWholesaler => if storage then none else some false
      | _ => none

private def art336Channel (f : Art336_338_339Facts) (sale : Option Bool) : Option Bool := do
  let saleAllowed ← sale
  match f.art336RoleCheck with
  | .energyWholesalerWithStorageArt336_1_1 | .energyWholesalerWithoutStorageArt336_1_2 =>
    let storage := f.art336RoleCheck == .energyWholesalerWithStorageArt336_1_1
    let supplier ← f.art336Supplier
    let purchaseAllowed := match supplier with
      | .taxWarehouse | .registeredConsignee | .authorizedImporter
      | .certifiedConsignee | .distributor => true
      | .wholesalerWithStorage => !storage
      | .wholesalerWithoutStorage | .otherSupplier => false
    return purchaseAllowed && saleAllowed
  | _ => return saleAllowed

/-- Art. 338 regime entry precedes the Art. 339 release and selection of the applicable schedule. -/
def evalArts336_338_339ChargeableEventAndChargeability (f : Art336_338_339Facts) : Art336_338_339Result :=
  let entered := f.chargeableEventKind != .productionOrHoldingOutsideEuNotImported
  let details := f.releaseDay.isSome || f.releaseMemberState.isSome
  let released := f.releaseForConsumptionOccurred
  if (!entered && (released == some true || details)) || (released == some false && details) then
    ⟨.invalidInput, none, none, none, none, none, none, none, []⟩
  else
    let buyer := art336Buyer f
    let role := art336Channel f buyer
    let needRole := f.art336RoleCheck != .notEnergyWholesalerCheck && role.isNone
    let status :=
      if needRole then Art338_339Status.needsEvidence
      else if !entered then .outsideExciseRegime
      else if released == some false then .enteredRegimeSuspendedNotYetChargeable
      else if released == some true && f.releaseDay.isSome && f.releaseMemberState.isSome then
        .enteredRegimeAndChargeable
      else .needsEvidence
    let state := if released == some true then f.releaseMemberState else none
    let missingFacts : List FactKey :=
      if status != .needsEvidence then []
      else
        let relMissing :=
          if entered then
            missingIfNone (.inputFact "f_release_for_consumption_occurred" []) f.releaseForConsumptionOccurred ++
            (if f.releaseForConsumptionOccurred == some true then
              missingIfNone (.inputFact "f_release_date" []) f.releaseDay ++
              missingIfNone (.inputFact "f_release_member_state" []) f.releaseMemberState
            else [])
          else []
        let buyerMissing :=
          if f.art336RoleCheck != .notEnergyWholesalerCheck && buyer.isNone then
            [.inputFact "f_art336_counterparty" []]
          else []
        let supplierMissing :=
          match f.art336RoleCheck with
          | .energyWholesalerWithStorageArt336_1_1 | .energyWholesalerWithoutStorageArt336_1_2 =>
              missingIfNone (.inputFact "f_art336_supplier" []) f.art336Supplier
          | _ => []
        (relMissing ++ buyerMissing ++ supplierMissing).eraseDups
    { status := status
      subjectToExciseRegimeArt338 := some entered
      exciseChargeableArt339_1 := if entered then released else some false
      chargeableJurisdiction := state
      applicableRateScheduleDay := if released == some true then f.releaseDay else none
      romanianRateScheduleApplies := state.map (· == .romania)
      art336BuyerOrUserValid := buyer
      art336ChannelOrStatusValid := role
      missingFacts := missingFacts }

/-!
## 4. Rule 3 — Excise Payers, Joint & Several Liability & Taxpayer Obligations (`Arts. 341(1)–(2), 344(1)–(2)` + HG pct. 3)
-/

inductive Art341Scenario where
  | regularExitFromSuspensionArt341_1_a_1
  | irregularExitFromWarehouseArt341_1_a_1
  | irregularityDuringSuspendedMovementArt341_1_a_2
  | holdingOrStorageOutsideSuspensionArt341_1_b
  | productionOrTransformationArt341_1_c
  | irregularProductionArt341_1_c
  | regularImportArt341_1_d
  | irregularEntryArt341_1_d
  | otherReleaseArt340_4_to_7Art341_1_e
  | dutyPaidIntraEuCommercialArt341_1_f
  | smallIndependentStillWineProducerArt341_1_g
deriving DecidableEq, Repr

inductive Art341PrimaryPayer where
  | warehousekeeperRegisteredConsigneeOrReleaser
  | warehousekeeperConsignorOrGuarantorArt348
  | domesticReceivingConsigneeHgPct3
  | receivingWarehousekeeperHgPct3
  | dispatchingWarehousekeeperOrRegisteredConsignorHgPct3
  | holderOrStorer
  | producer
  | customsDeclarantOrUcc77_3Debtor
  | personCausingReleaseArt340_4_to_7
  | certifiedConsigneeArt414
  | smallIndependentStillWineProducerArt342_20
deriving DecidableEq, Repr

inductive Art341_344Status where
  | determined
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art341_344Facts where
  scenario : Art341Scenario
  liableDebtorsCount : Nat
  totalExciseDebtLei : Option Rat
  participantKnewOrShouldHaveKnownIrregularity : Option Bool
  movementWhollyInRomania : Option Bool
  irregularityDetectedAtDomesticReceiptHgPct3 : Option Bool
  dispatchAuthorityProofExcludesOrigin : Option Bool
  noEvidenceOfIrregularityInTransit : Option Bool
  registeredWithCompetentAuthority : Option Bool
  calculationCorrect : Option Bool
  paidByLegalDeadline : Option Bool
  returnFiledByLegalDeadline : Option Bool
deriving DecidableEq, Repr

structure Art341_344Result where
  status : Art341_344Status
  primaryPayer : Option Art341PrimaryPayer
  otherParticipantsAlsoLiable : Option Bool
  jointAndSeveralLiabilityArt341_2 : Option Bool
  maxRecoverableFromEachDebtorLei : Option Rat
  registrationCompliantArt344_1 : Option Bool
  coreResponsibilitiesCompliantArt344_2 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- HG pt. 3(1) concerns Art. 412(2),(4) losses received in Romania. For internal
    movements pt. 3(2) names the sender, subject to the pt. 3(3) receipt exception. -/
private def art341MovementPayer (f : Art341_344Facts) : Option Art341PrimaryPayer := do
  let domestic ← f.movementWhollyInRomania
  let receipt ← f.irregularityDetectedAtDomesticReceiptHgPct3
  let ordinary := if domestic then Art341PrimaryPayer.dispatchingWarehousekeeperOrRegisteredConsignorHgPct3
                  else .warehousekeeperConsignorOrGuarantorArt348
  if !receipt then return ordinary
  match f.dispatchAuthorityProofExcludesOrigin, f.noEvidenceOfIrregularityInTransit with
  | some false, _ | _, some false => some ordinary
  | some true, some true =>
      some (if domestic then .receivingWarehousekeeperHgPct3 else .domesticReceivingConsigneeHgPct3)
  | _, _ => none

/-- Count persons liable for the same debt once. A distinct knowing participant
    in an irregular removal cannot coexist with a sole debtor. -/
def evalArts341And344ExcisePayersAndObligations (f : Art341_344Facts) : Art341_344Result :=
  let joint := decide (f.liableDebtorsCount ≥ 2)
  let movement := f.scenario == .irregularityDuringSuspendedMovementArt341_1_a_2
  if f.liableDebtorsCount == 0 || f.totalExciseDebtLei.any (· < 0) ||
      (movement && !joint && f.participantKnewOrShouldHaveKnownIrregularity == some true) then
    ⟨.invalidInput, none, none, none, none, none, none, []⟩
  else
    let duties := match f.calculationCorrect, f.paidByLegalDeadline, f.returnFiledByLegalDeadline with
      | some false, _, _ | _, some false, _ | _, _, some false => some false
      | some true, some true, some true => some true
      | _, _, _ => none
    let (payer, others) : Option Art341PrimaryPayer × Option Bool :=
      match f.scenario with
      | .regularExitFromSuspensionArt341_1_a_1 => (some .warehousekeeperRegisteredConsigneeOrReleaser, some false)
      | .irregularExitFromWarehouseArt341_1_a_1 => (some .warehousekeeperRegisteredConsigneeOrReleaser, some joint)
      | .irregularityDuringSuspendedMovementArt341_1_a_2 =>
          (art341MovementPayer f, f.participantKnewOrShouldHaveKnownIrregularity)
      | .holdingOrStorageOutsideSuspensionArt341_1_b => (some .holderOrStorer, some joint)
      | .productionOrTransformationArt341_1_c => (some .producer, some false)
      | .irregularProductionArt341_1_c => (some .producer, some joint)
      | .regularImportArt341_1_d => (some .customsDeclarantOrUcc77_3Debtor, some false)
      | .irregularEntryArt341_1_d => (some .customsDeclarantOrUcc77_3Debtor, some joint)
      | .otherReleaseArt340_4_to_7Art341_1_e => (some .personCausingReleaseArt340_4_to_7, some false)
      | .dutyPaidIntraEuCommercialArt341_1_f => (some .certifiedConsigneeArt414, some false)
      | .smallIndependentStillWineProducerArt341_1_g => (some .smallIndependentStillWineProducerArt342_20, some false)
    let status := if payer.isNone || others.isNone then Art341_344Status.needsEvidence else .determined
    let missingFacts : List FactKey :=
      if status != .needsEvidence then []
      else
        let base :=
          missingIfNone (.inputFact "f_participant_knew_or_should_have_known_irregularity" [])
            f.participantKnewOrShouldHaveKnownIrregularity ++
          missingIfNone (.inputFact "f_movement_wholly_in_romania" []) f.movementWhollyInRomania ++
          missingIfNone (.inputFact "f_irregularity_detected_at_domestic_receipt_hg_pct3" [])
            f.irregularityDetectedAtDomesticReceiptHgPct3
        let receiptEv :=
          if f.irregularityDetectedAtDomesticReceiptHgPct3 == some true &&
              f.dispatchAuthorityProofExcludesOrigin != some false &&
              f.noEvidenceOfIrregularityInTransit != some false then
            missingIfNone (.inputFact "f_dispatch_authority_proof_excludes_origin" [])
              f.dispatchAuthorityProofExcludesOrigin ++
            missingIfNone (.inputFact "f_no_evidence_of_irregularity_in_transit" [])
              f.noEvidenceOfIrregularityInTransit
          else []
        (base ++ receiptEv).eraseDups
    { status := status
      primaryPayer := payer
      otherParticipantsAlsoLiable := others
      jointAndSeveralLiabilityArt341_2 := some joint
      maxRecoverableFromEachDebtorLei := f.totalExciseDebtLei
      registrationCompliantArt344_1 := f.registeredWithCompetentAuthority
      coreResponsibilitiesCompliantArt344_2 := duties
      missingFacts := missingFacts }

/-!
## 5. Rule 4 — Special 2024 Two-Stage Fuel CPI Indexation (`Art. 342^1(1)–(2)`)
-/

inductive Art342s1FuelItem where
  | item10LeadedPetrol
  | item11UnleadedPetrol
  | item12Diesel
  | otherAnnex1Item
deriving DecidableEq, Repr

inductive Art342s1Status where
  | appliedFirstTranche50PctH1_2024
  | appliedSecondTranche100PctH2_2024
  | notApplicableOutside2024OrItems10To12
  | invalidInput
deriving DecidableEq, Repr

structure Art342s1Facts where
  annex1Item : Art342s1FuelItem
  chargeabilityDay : Day
  column3BaseRateLei : Rat
  cpiIncreasePct : Rat
  mfPublishedByOct20_2023 : Option Bool
  mfPublishedByDec31_2023 : Option Bool
deriving DecidableEq, Repr

structure Art342s1Result where
  status : Art342s1Status
  appliedCpiSharePct : Option Rat
  updatedExciseRateLei : Option Rat
  art342_1PublicationRulesApply : Bool
  mfPublicationTimely : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def indexedFuelRate (base cpi share : Rat) : Rat :=
  base * (1 + cpi * (share / 10000))

/-- Evaluates `Art. 342^1(1)–(2)` special 2024 fuel indexation on Annex 1 items 10–12 (leaded petrol,
    unleaded petrol, diesel):
    - From `1 January 2024` (`2024-01-01..2024-06-30`): adds `50%` of the Sep 2023 vs Oct 2014–Sep 2015 CPI increase.
    - From `1 July 2024` (`2024-07-01..2024-12-31`): adds the second `50%` (cumulative `100%` of the CPI increase).
    - Applies remaining `Art. 342(1)` publication/INS rules (`Art. 342^1(2)`). -/
def evalArt342s1SpecialFuelIndexation (f : Art342s1Facts) : Art342s1Result :=
  let early := f.mfPublishedByOct20_2023 == some true
  if f.column3BaseRateLei < 0 || f.cpiIncreasePct < 0 ||
      (early && f.mfPublishedByDec31_2023 == some false) then
    ⟨.invalidInput, none, none, false, none, []⟩
  else if f.annex1Item == .otherAnnex1Item || f.chargeabilityDay < ymd 2024 1 1 ||
      f.chargeabilityDay ≥ ymd 2025 1 1 then
    ⟨.notApplicableOutside2024OrItems10To12, none, none, false, none, []⟩
  else
    let first := f.chargeabilityDay < ymd 2024 7 1
    let share : Rat := if first then 50 else 100
    let missingFacts : List FactKey :=
      if f.mfPublishedByOct20_2023 == some false then
        missingIfNone (.inputFact "f_mf_published_by_dec31_2023" []) f.mfPublishedByDec31_2023
      else []
    { status := if first then .appliedFirstTranche50PctH1_2024 else .appliedSecondTranche100PctH2_2024
      appliedCpiSharePct := some share
      updatedExciseRateLei := some (indexedFuelRate f.column3BaseRateLei f.cpiIncreasePct share)
      art342_1PublicationRulesApply := true
      mfPublicationTimely := if early then some true else f.mfPublishedByDec31_2023
      missingFacts := missingFacts }

/-!
## 6. Rule 5 — Cigarette WAP, Specific Calibration, Full Ad Valorem Schedule & Retail Price Controls (`Art. 343(1)–(11)` + HG pct. 5–6)
-/

inductive Art343BuyerKind where
  | individualNaturalPerson
  | businessReseller
deriving DecidableEq, Repr

inductive Art343PriceComplianceStatus where
  | salePermitted
  | prohibitedNoDeclaredRetailPriceArt343_9
  | prohibitedExceedsDeclaredPriceArt343_10
  | prohibitedBelowDeclaredPriceToIndividualArt343_11
  | declarationNoncompliantArt343_8
  | needsDeclaredPriceEvidence
  | needsBuyerKind
  | needsDeclarationCompliance
  | priceCheckNotRequested
deriving DecidableEq, Repr

inductive Art343EvalStatus where
  | evaluated
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art343Facts where
  chargeabilityDay : Day
  calendarYear : Nat
  priorYearTotalRetailValueInclTaxesLei : Option Rat
  priorYearTotalReleasedThousands : Option Rat
  wapEstablishedDay : Option Day
  annex1TotalExcisePer1000Lei : Option Rat
  specificExcisePer1000Lei : Option Rat
  physicalPacks : Option Rat
  rollsPerPack : Option Nat
  rollLengthMultiplier : Option Nat
  declaredRetailPricePerPackLei : Option Rat
  markingStampsCostLei : Option Rat
  retailPriceEstablishedAndDeclared : Option Bool
  retailPricePublicizedPerNorms : Option Bool
  declarationLeadBusinessDays : Option Nat
  actualSalePricePerPackLei : Option Rat
  buyerKind : Option Art343BuyerKind
deriving DecidableEq, Repr

structure Art343Result where
  status : Art343EvalStatus
  deadlineCalendarCovered : Option Bool := none
  adValoremPct : Option Rat := none
  wapPer1000Lei : Option Rat := none
  wapEstablishmentDeadline : Option Day := none
  wapPublicationDeadline : Option Day := none
  specificOrderPublicationDeadline : Option Day := none
  statutoryOrCalibratedSpecificPer1000Lei : Option Rat := none
  effectiveSpecificPer1000Lei : Option Rat := none
  effectiveFloorPer1000Lei : Option Rat := none
  specificExciseLei : Option Rat := none
  adValoremExciseLei : Option Rat := none
  minimumTotalExciseLei : Option Rat := none
  exciseDueLei : Option Rat := none
  netPayableAfterStampsLei : Option Rat := none
  declarationAndLeadTimeCompliantArt343_8 : Option Bool := none
  retailPriceCompliance : Art343PriceComplianceStatus := .priceCheckNotRequested
  salePermitted : Option Bool := none
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- CPF Art. 75 and CPC Art. 181(2). Never return an unchecked day beyond the holiday table. -/
private def workingDeadline (day : Day) : Option Day :=
  match evalNextWorkingDayVerdict day with
  | .value d => some d
  | _ => none

private def art343Declaration (f : Art343Facts) : Option Bool :=
  if f.retailPriceEstablishedAndDeclared == some false || f.retailPricePublicizedPerNorms == some false ||
      f.declarationLeadBusinessDays.any (· < 2) then some false
  else if f.retailPriceEstablishedAndDeclared == some true && f.retailPricePublicizedPerNorms == some true &&
      f.declarationLeadBusinessDays.isSome then some true
  else none

/-- The ceiling applies to all buyers. Only a discount turns on the buyer's legal status. -/
private def art343Sale (sale declared : Rat) (buyer : Option Art343BuyerKind)
    (compliant : Option Bool) : Art343PriceComplianceStatus :=
  if declared < sale then .prohibitedExceedsDeclaredPriceArt343_10
  else if sale < declared && buyer == some .individualNaturalPerson then
    .prohibitedBelowDeclaredPriceToIndividualArt343_11
  else if compliant == some false then .declarationNoncompliantArt343_8
  else if sale < declared && buyer.isNone then .needsBuyerKind
  else if compliant.isNone then .needsDeclarationCompliance
  else .salePermitted

private def art343Retail (f : Art343Facts) (compliant : Option Bool) : Art343PriceComplianceStatus :=
  match f.retailPriceEstablishedAndDeclared, f.actualSalePricePerPackLei, f.declaredRetailPricePerPackLei with
  | some false, _, _ => .prohibitedNoDeclaredRetailPriceArt343_9
  | some true, some sale, some declared => art343Sale sale declared f.buyerKind compliant
  | _, some _, _ => .needsDeclaredPriceEvidence
  | _, none, _ => .priceCheckNotRequested

/-- HG pt. 5(1)(d) uses equivalent thousands for specific duty and physical packs for ad valorem. -/
private def art343Lot (packs thousands specific rate price minimum : Rat) :
    RoFiscal.Articles.TitleVIII.CigaretteBreakdown :=
  let a1 := thousands * specific
  let a2 := packs * price * rate
  ⟨a1, a2, minimum, RatUtil.maxRat (a1 + a2) minimum⟩

private def art343InvalidAmounts (f : Art343Facts) : Bool :=
  f.priorYearTotalRetailValueInclTaxesLei.any (· < 0) || f.priorYearTotalReleasedThousands.any (· ≤ 0) ||
  f.annex1TotalExcisePer1000Lei.any (· ≤ 0) || f.specificExcisePer1000Lei.any (· < 0) ||
  f.physicalPacks.any (fun n => n ≤ 0 || n.den != 1) || f.rollLengthMultiplier == some 0 ||
  f.rollsPerPack == some 0 || f.declaredRetailPricePerPackLei.any (· ≤ 0) ||
  f.actualSalePricePerPackLei.any (· ≤ 0) || f.markingStampsCostLei.any (· < 0)

/-- Art. 343(5) calibration is distinct from the legally effective ministerial order.
    An attested order is used only outside the published periods. -/
private def art343Evaluate (f : Art343Facts) (enactedTotalExcise : Rat) : Art343Result := Id.run do
  let y : Int := f.calendarYear
  let day := f.chargeabilityDay
  let outsideYear := fun d => d < ymd y 1 1 || d ≥ ymd (y + 1) 1 1
  if outsideYear day || f.wapEstablishedDay.any outsideYear || art343InvalidAmounts f then
    return { status := .invalidInput, missingFacts := [] }
  let rate := RoFiscal.Articles.TitleVIII.cigaretteAdValoremRate day
  let wap := f.priorYearTotalRetailValueInclTaxesLei.bind fun value =>
    f.priorYearTotalReleasedThousands.map (value / ·)
  let statutory := RoFiscal.Articles.TitleVIII.enactedSpecificExcisePer1000 day
  if statutory.any (fun s => f.specificExcisePer1000Lei.any (· != s)) ||
      f.annex1TotalExcisePer1000Lei.any (· != enactedTotalExcise) then
    return { status := .invalidInput, missingFacts := [] }
  let effective := statutory <|> f.specificExcisePer1000Lei
  let calibrated := wap.map (enactedTotalExcise - rate * ·)
  if calibrated.any (· < 0) then return { status := .invalidInput, missingFacts := [] }
  let lotRequested := f.physicalPacks.isSome || f.rollsPerPack.isSome ||
    f.rollLengthMultiplier.isSome || f.markingStampsCostLei.isSome
  -- Art. 343(6) for 1,000 cigarettes. From 1 April 2027 it depends on the declared price and on the average price.
  let minimumPer1000 : Option Rat :=
    if day < RoFiscal.Articles.TitleVIII.cigaretteMinimumTotalTaxFirstDay then some enactedTotalExcise
    else do
      let countedPerPack : Rat := (((← f.rollsPerPack) * (← f.rollLengthMultiplier) : Nat) : Rat)
      RoFiscal.Articles.TitleVIII.cigaretteMinimumExcise day 1 enactedTotalExcise
        ((← f.declaredRetailPricePerPackLei) * 1000 / countedPerPack) wap
  let lot : Option RoFiscal.Articles.TitleVIII.CigaretteBreakdown := do
    let packs ← f.physicalPacks
    let thousands : Rat := packs * (((← f.rollsPerPack) * (← f.rollLengthMultiplier) : Nat) : Rat) / 1000
    return art343Lot packs thousands (← effective) rate (← f.declaredRetailPricePerPackLei)
      (thousands * (← minimumPer1000))
  if lot.any (fun l => f.markingStampsCostLei.any (· > l.dueLei)) ||
      (lotRequested && f.retailPriceEstablishedAndDeclared == some false) then
    return { status := .invalidInput, missingFacts := [] }
  let net := lot.bind fun l => f.markingStampsCostLei.map (l.dueLei - ·)
  let compliant := art343Declaration f
  let outcome := art343Retail f compliant
  let permission := match outcome with
    | .priceCheckNotRequested | .needsDeclaredPriceEvidence | .needsBuyerKind | .needsDeclarationCompliance => none
    | _ => some (outcome == .salePermitted)
  let missing := (lotRequested && net.isNone) ||
    (f.priorYearTotalRetailValueInclTaxesLei.isSome != f.priorYearTotalReleasedThousands.isSome) ||
    (f.actualSalePricePerPackLei.isSome && permission.isNone) ||
    (f.actualSalePricePerPackLei.isNone && compliant.isNone &&
      (f.retailPriceEstablishedAndDeclared.isSome || f.retailPricePublicizedPerNorms.isSome ||
       f.declarationLeadBusinessDays.isSome))
  let missingFacts : List FactKey :=
    if !missing then []
    else
      let wapMissing :=
        if f.priorYearTotalRetailValueInclTaxesLei.isSome || f.priorYearTotalReleasedThousands.isSome ||
            (lotRequested && RoFiscal.Articles.TitleVIII.cigaretteMinimumTotalTaxFirstDay ≤ day) then
          missingIfNone (.inputFact "f_prior_year_total_retail_value_incl_taxes_lei" [])
            f.priorYearTotalRetailValueInclTaxesLei ++
          missingIfNone (.inputFact "f_prior_year_total_released_thousands" [])
            f.priorYearTotalReleasedThousands
        else []
      let lotMissing :=
        if lotRequested then
          missingIfNone (.inputFact "f_physical_packs" []) f.physicalPacks ++
          missingIfNone (.inputFact "f_rolls_per_pack" []) f.rollsPerPack ++
          missingIfNone (.inputFact "f_roll_length_multiplier" []) f.rollLengthMultiplier ++
          missingIfNone (.inputFact "f_marking_stamps_cost_lei" []) f.markingStampsCostLei ++
          missingIfNone (.inputFact "f_declared_retail_price_per_pack_lei" []) f.declaredRetailPricePerPackLei ++
          (if effective.isNone then
            missingIfNone (.inputFact "f_specific_excise_per1000_lei" []) f.specificExcisePer1000Lei
          else [])
        else []
      let priceMissing :=
        match outcome with
        | .needsDeclaredPriceEvidence =>
            missingIfNone (.inputFact "f_retail_price_established_and_declared" [])
              f.retailPriceEstablishedAndDeclared ++
            missingIfNone (.inputFact "f_declared_retail_price_per_pack_lei" [])
              f.declaredRetailPricePerPackLei
        | .needsBuyerKind =>
            missingIfNone (.inputFact "f_buyer_kind" []) f.buyerKind
        | .needsDeclarationCompliance =>
            missingIfNone (.inputFact "f_retail_price_established_and_declared" [])
              f.retailPriceEstablishedAndDeclared ++
            missingIfNone (.inputFact "f_retail_price_publicized_per_norms" [])
              f.retailPricePublicizedPerNorms ++
            missingIfNone (.inputFact "f_declaration_lead_business_days" [])
              f.declarationLeadBusinessDays
        | .priceCheckNotRequested =>
            if (f.retailPriceEstablishedAndDeclared.isSome || f.retailPricePublicizedPerNorms.isSome ||
                f.declarationLeadBusinessDays.isSome) && compliant.isNone then
              missingIfNone (.inputFact "f_retail_price_established_and_declared" [])
                f.retailPriceEstablishedAndDeclared ++
              missingIfNone (.inputFact "f_retail_price_publicized_per_norms" [])
                f.retailPricePublicizedPerNorms ++
              missingIfNone (.inputFact "f_declaration_lead_business_days" [])
                f.declarationLeadBusinessDays
            else []
        | _ => []
      (wapMissing ++ lotMissing ++ priceMissing).eraseDups
  let establishment := workingDeadline (ymd y 2 15)
  -- CPC Art. 181(1) pt. 2 excludes both endpoints of the fifteen-day interval.
  let publication := f.wapEstablishedDay.bind fun d => workingDeadline (d + 16)
  let order := workingDeadline (ymd y 3 1)
  return {
    status := if missing then .needsEvidence else .evaluated
    deadlineCalendarCovered := some (establishment.isSome && order.isSome &&
      (f.wapEstablishedDay.isNone || publication.isSome))
    adValoremPct := some (rate * 100)
    wapPer1000Lei := wap
    wapEstablishmentDeadline := establishment
    wapPublicationDeadline := publication
    specificOrderPublicationDeadline := order
    statutoryOrCalibratedSpecificPer1000Lei := calibrated
    effectiveSpecificPer1000Lei := effective
    effectiveFloorPer1000Lei := minimumPer1000
    specificExciseLei := lot.map (·.specificLei)
    adValoremExciseLei := lot.map (·.adValoremLei)
    minimumTotalExciseLei := lot.map (·.minimumLei)
    exciseDueLei := lot.map (·.dueLei)
    netPayableAfterStampsLei := net
    declarationAndLeadTimeCompliantArt343_8 := compliant
    retailPriceCompliance := outcome
    salePermitted := permission
    missingFacts := missingFacts }

/-- Art. 343 on the exigibility day. A day before the stored Annex 1 total excise (`cigaretteTotalExciseFloorPer1000`)
    is before coverage, tested first: the level in force earlier is not stored, so no level the user attests stands
    in. From 1 April 2027 a lot needs the weighted average retail price for the minimum total tax (`Art. 343(6)`). -/
def evalArt343CigaretteWapAndRetailPricing (f : Art343Facts) : Verdict Art343Result :=
  Verdict.map (art343Evaluate f) (RoFiscal.Articles.TitleVIII.cigaretteTotalExciseFloorPer1000 f.chargeabilityDay)

/-!
## 7. Kernel-Verified Invariants and Boundary Theorems
-/

theorem art343_floor_lower_bound :
    ∀ (packs thousands specific rate price minimum : Rat),
      let lot := art343Lot packs thousands specific rate price minimum
      lot.minimumLei ≤ lot.dueLei := by
  intro packs thousands specific rate price minimum
  simp only [art343Lot, RatUtil.maxRat]
  split <;> grind

theorem art343_ceiling_for_all_buyers :
    ∀ (sale declared : Rat) (buyer : Option Art343BuyerKind) (compliant : Option Bool),
      declared < sale → art343Sale sale declared buyer compliant = .prohibitedExceedsDeclaredPriceArt343_10 := by
  intro sale declared buyer compliant h
  simp [art343Sale, h]

theorem art342s1_tranche_order :
    ∀ (base cpi : Rat), 0 ≤ base → 0 ≤ cpi →
      base ≤ indexedFuelRate base cpi 50 ∧ indexedFuelRate base cpi 50 ≤ indexedFuelRate base cpi 100 := by
  intro base cpi hb hc
  have h₁ := Rat.mul_nonneg hc (show (0 : Rat) ≤ 50 / 10000 by decide +kernel)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (show (50 : Rat) / 10000 ≤ 100 / 10000 by decide +kernel) hc
  unfold indexedFuelRate
  constructor
  · have h := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ 1 + cpi * (50 / 10000) by grind) hb
    simpa using h
  · exact Rat.mul_le_mul_of_nonneg_left (by grind) hb

theorem art335s1_and_337_monaco_and_canary_and_non_union :
    (evalArts335s1And337TerritoriesAndUcc {
      territory := .canaryIslands
      movementDirection := .enteringEuFromTerritory
      customsStatus := .unionGoods
    }).uccEntryFormalitiesMutatisMutandis = true ∧
    (evalArts335s1And337TerritoriesAndUcc {
      territory := .principalityOfMonaco
      movementDirection := .domesticOrIntraEu
      customsStatus := .nonUnionGoodsUcc5_24
    }).deemedCountryArt337_3 = some .france ∧
    (evalArts335s1And337TerritoriesAndUcc {
      territory := .principalityOfMonaco
      movementDirection := .domesticOrIntraEu
      customsStatus := .nonUnionGoodsUcc5_24
    }).excludedFromArt348AndSections9To11And16To17 = true := by
  decide

theorem art341_2_joint_debtors_full_recovery :
    (evalArts341And344ExcisePayersAndObligations {
      scenario := .irregularExitFromWarehouseArt341_1_a_1
      liableDebtorsCount := 3
      totalExciseDebtLei := some 50000
      participantKnewOrShouldHaveKnownIrregularity := none
      movementWhollyInRomania := none
      irregularityDetectedAtDomesticReceiptHgPct3 := none
      dispatchAuthorityProofExcludesOrigin := none
      noEvidenceOfIrregularityInTransit := none
      registeredWithCompetentAuthority := some true
      calculationCorrect := some true
      paidByLegalDeadline := some false
      returnFiledByLegalDeadline := some true
    }).jointAndSeveralLiabilityArt341_2 = some true := by
  decide

theorem art342s1_two_stage_2024_fuel_indexation :
    (evalArt342s1SpecialFuelIndexation {
      annex1Item := .item11UnleadedPetrol
      chargeabilityDay := ymd 2024 3 15
      column3BaseRateLei := 2000
      cpiIncreasePct := 20
      mfPublishedByOct20_2023 := some true
      mfPublishedByDec31_2023 := none
    }).updatedExciseRateLei = some 2200 ∧
    (evalArt342s1SpecialFuelIndexation {
      annex1Item := .item11UnleadedPetrol
      chargeabilityDay := ymd 2024 7 1
      column3BaseRateLei := 2000
      cpiIncreasePct := 20
      mfPublishedByOct20_2023 := some true
      mfPublishedByDec31_2023 := none
    }).updatedExciseRateLei = some 2400 := by
  decide +kernel

theorem art343_wap_and_retail_price_controls :
    Verdict.map (·.retailPriceCompliance) (evalArt343CigaretteWapAndRetailPricing {
      chargeabilityDay := ymd 2026 5 10
      calendarYear := 2026
      priorYearTotalRetailValueInclTaxesLei := some 1350000
      priorYearTotalReleasedThousands := some 1000
      wapEstablishedDay := some (ymd 2026 2 15)
      annex1TotalExcisePer1000Lei := some ((71897 : Rat) / 100)
      specificExcisePer1000Lei := none
      physicalPacks := none
      rollsPerPack := none
      rollLengthMultiplier := none
      declaredRetailPricePerPackLei := some 28
      markingStampsCostLei := none
      retailPriceEstablishedAndDeclared := some true
      retailPricePublicizedPerNorms := some true
      declarationLeadBusinessDays := some 2
      actualSalePricePerPackLei := some 27
      buyerKind := some .individualNaturalPerson
    }) = .value .prohibitedBelowDeclaredPriceToIndividualArt343_11 := by
  decide +kernel

/-- A floor the user attests does not stand in for the Annex 1 floor that is not stored: a lot on 15 January
    2024 or on 10 May 2025 is before coverage from 1 August 2025. -/
theorem art343_attested_floor_before_stored_annex_is_before_coverage :
    [(ymd 2024 1 15, 2024), (ymd 2025 5 10, 2025)].all (fun (day, year) =>
      evalArt343CigaretteWapAndRetailPricing {
        chargeabilityDay := day
        calendarYear := year
        priorYearTotalRetailValueInclTaxesLei := none
        priorYearTotalReleasedThousands := none
        wapEstablishedDay := none
        annex1TotalExcisePer1000Lei := some ((67292 : Rat) / 100)
        specificExcisePer1000Lei := some 560
        physicalPacks := some 10
        rollsPerPack := some 20
        rollLengthMultiplier := some 1
        declaredRetailPricePerPackLei := some 30
        markingStampsCostLei := some 0
        retailPriceEstablishedAndDeclared := some true
        retailPricePublicizedPerNorms := none
        declarationLeadBusinessDays := none
        actualSalePricePerPackLei := none
        buyerKind := none
      } == .blocked (.beforeCoverage (ymd 2025 8 1))) = true := by
  decide +kernel

/-- `Art. 343(6)` until 31 March 2027: the floor is the total excise of Annex 1, whatever the prices. -/
theorem cigarette_minimum_before_the_vat_difference (day : Day) (thousands totalExcise retailValue : Rat)
    (averagePrice : Option Rat) (h : day < RoFiscal.Articles.TitleVIII.cigaretteMinimumTotalTaxFirstDay) :
    RoFiscal.Articles.TitleVIII.cigaretteMinimumExcise day thousands totalExcise retailValue averagePrice =
      some (thousands * totalExcise) := by
  simp [RoFiscal.Articles.TitleVIII.cigaretteMinimumExcise, h]

/-- `Art. 343(6)` from 1 April 2027: whatever the declared price, the lowest excise plus the VAT of the declared
    price is the total excise plus the VAT of the weighted average price; without the average price there is no
    amount. -/
theorem cigarette_minimum_total_tax_is_constant (day : Day) (thousands totalExcise retailValue averagePrice : Rat)
    (h : ¬ day < RoFiscal.Articles.TitleVIII.cigaretteMinimumTotalTaxFirstDay) :
    let vat := RoFiscal.Articles.TitleVIII.vatInCigaretteRetailPrice day
    (RoFiscal.Articles.TitleVIII.cigaretteMinimumExcise day thousands totalExcise retailValue (some averagePrice)).map
        (· + vat retailValue) = some (thousands * totalExcise + vat (thousands * averagePrice)) ∧
    RoFiscal.Articles.TitleVIII.cigaretteMinimumExcise day thousands totalExcise retailValue none = none := by
  simp only [RoFiscal.Articles.TitleVIII.cigaretteMinimumExcise, h, ↓reduceIte, Option.map_some, Option.map_none,
    Option.some.injEq, and_true]
  grind

private def lotOfOneThousandCigarettes (day : Day) (calendarYear : Nat) : Art343Facts :=
  { chargeabilityDay := day
    calendarYear := calendarYear
    priorYearTotalRetailValueInclTaxesLei := some 1452000
    priorYearTotalReleasedThousands := some 1000
    wapEstablishedDay := none
    annex1TotalExcisePer1000Lei := none
    specificExcisePer1000Lei := if day < ymd 2027 4 1 then none else some 600
    physicalPacks := some 50
    rollsPerPack := some 20
    rollLengthMultiplier := some 1
    declaredRetailPricePerPackLei := some ((242 : Rat) / 10)
    markingStampsCostLei := some 0
    retailPriceEstablishedAndDeclared := some true
    retailPricePublicizedPerNorms := some true
    declarationLeadBusinessDays := some 2
    actualSalePricePerPackLei := none
    buyerKind := none }

/-- `Art. 343(5)-(6)` on both sides of 1 April 2027, with a weighted average price of 1,452 lei per 1,000 cigarettes
    (VAT 252) and packs of 20 declared at 24.20 lei (1,210 per 1,000, VAT 210): the floor per 1,000 is the total
    excise `718.97` on 31 March, and the minimum total tax `749.97 + 252 − 210 = 791.97` on 1 April. The specific
    excise computed by `Art. 343(5)` starts from the total excise on both days. Without the prior-year figures the
    lot has no floor from 1 April and both are asked for. -/
theorem art343_minimum_total_tax_adds_the_vat_difference :
    let result (day : Day) := evalArt343CigaretteWapAndRetailPricing (lotOfOneThousandCigarettes day 2027)
    let lastDay := result (ymd 2027 3 31)
    let firstDay := result (ymd 2027 4 1)
    let withoutAverage := evalArt343CigaretteWapAndRetailPricing
      { lotOfOneThousandCigarettes (ymd 2027 4 1) 2027 with
        priorYearTotalRetailValueInclTaxesLei := none, priorYearTotalReleasedThousands := none }
    lastDay.map (·.effectiveFloorPer1000Lei) = .value (some ((71897 : Rat) / 100)) ∧
    lastDay.map (·.minimumTotalExciseLei) = .value (some ((71897 : Rat) / 100)) ∧
    lastDay.map (·.statutoryOrCalibratedSpecificPer1000Lei) = .value (some ((57377 : Rat) / 100)) ∧
    firstDay.map (·.effectiveFloorPer1000Lei) = .value (some ((79197 : Rat) / 100)) ∧
    firstDay.map (·.minimumTotalExciseLei) = .value (some ((79197 : Rat) / 100)) ∧
    firstDay.map (·.statutoryOrCalibratedSpecificPer1000Lei) = .value (some ((60477 : Rat) / 100)) ∧
    withoutAverage.map (·.minimumTotalExciseLei) = .value none ∧
    withoutAverage.map (·.missingFacts) = .value [
      .inputFact "f_prior_year_total_retail_value_incl_taxes_lei" [],
      .inputFact "f_prior_year_total_released_thousands" []] := by
  decide +kernel

theorem art335s1_344_missing_facts_branches :
    (evalArt342s1SpecialFuelIndexation {
      annex1Item := .item11UnleadedPetrol
      chargeabilityDay := ymd 2024 3 15
      column3BaseRateLei := 2000
      cpiIncreasePct := 20
      mfPublishedByOct20_2023 := some false
      mfPublishedByDec31_2023 := none
    }).missingFacts = [.inputFact "f_mf_published_by_dec31_2023" []] ∧
    (evalArts336_338_339ChargeableEventAndChargeability {
      chargeableEventKind := .productionOrExtractionInEu
      releaseForConsumptionOccurred := some true
      releaseDay := none
      releaseMemberState := none
      art336RoleCheck := .notEnergyWholesalerCheck
      art336Counterparty := none
      art336Supplier := none
    }).missingFacts = [.inputFact "f_release_date" [], .inputFact "f_release_member_state" []] := by
  decide +kernel

end RoFiscal.Articles.Art335s1_344
